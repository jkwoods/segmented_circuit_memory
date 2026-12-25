use crate::bellpepper::{ark_to_nova_field, ark_to_u64, nova_to_ark_field, AllocIoVar};
use crate::memory::mem_type::*;
use crate::utils::*;
use ark_r1cs_std::{
    alloc::AllocVar,
    boolean::Boolean,
    eq::EqGadget,
    fields::{fp::FpVar, FieldVar},
    GR1CSVar,
};
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use itertools::multiunzip;
use nova_snark::{
    gadgets::utils::scalar_as_base,
    provider::{hyperkzg::Commitment, incremental::Incremental},
    traits::{Engine, ROConstants, ROTrait},
};
use rayon::prelude::*;
use std::collections::HashMap;
//use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Serialize};
use std::{cmp::max, path::Path};

#[derive(
    Clone, Debug, PartialEq, Eq, Serialize, Deserialize, CanonicalSerialize, CanonicalDeserialize,
)]
pub struct MemElem<F: ArkPrimeField> {
    time: F,
    addr: F,
    vals: Vec<F>,
    sr: F,
}

impl<F: ArkPrimeField> MemElem<F> {
    fn new(t: F, a: F, v: Vec<F>, sr: F) -> Self {
        MemElem {
            time: t,
            addr: a,
            vals: v,
            sr,
        }
    }

    pub fn vals(&self) -> &Vec<F> {
        &self.vals
    }

    pub fn addr(&self) -> &F {
        &self.addr
    }

    pub fn sr(&self) -> &F {
        &self.sr
    }

    fn padding(addr: usize, elem_len: usize) -> Self {
        MemElem {
            time: F::zero(),
            addr: F::from(addr as u64),
            vals: vec![F::zero(); elem_len],
            sr: F::zero(),
        }
    }

    fn get_vec(&self) -> Vec<F> {
        let mut v = vec![self.time, self.addr, self.sr];
        v.extend(self.vals.clone());

        v
    }
    fn hash(&self, perm_chal: &[F]) -> F {
        let mut hash = self.sr + F::from(1_u64 << 2) * self.time + F::from(1_u64 << 34) * self.addr;

        for i in 0..self.vals.len() {
            hash += perm_chal[i + 1] * self.vals[i];
        }

        perm_chal[0] - hash
    }
}

#[derive(Clone, Debug)]
pub struct MemElemWires<F: ArkPrimeField> {
    pub time: FpVar<F>,
    pub addr: FpVar<F>,
    pub vals: Vec<FpVar<F>>,
    pub sr: FpVar<F>,
}

impl<F: ArkPrimeField> MemElemWires<F> {
    pub fn print_vals(&self) {
        println!(
            "MemElem [{:#?} [time {:#?}] [addr {:#?}] [vals {:#?}]]",
            self.sr.value().unwrap(), //self.mem_spaces[ark_to_u64(&self.sr.value().unwrap())]
            self.time.value().unwrap(),
            self.addr.value().unwrap(),
            self.vals
                .iter()
                .map(|v| v.value().unwrap())
                .collect::<Vec<F>>()
        );
    }

    pub fn new(t: FpVar<F>, a: FpVar<F>, v: Vec<FpVar<F>>, sr: FpVar<F>) -> Self {
        MemElemWires {
            time: t,
            addr: a,
            vals: v,
            sr,
        }
    }

    fn hash(&self, perm_chal: &[FpVar<F>]) -> Result<FpVar<F>, SynthesisError> {
        let mut hash = &self.sr
            + FpVar::constant(F::from(1_u64 << 4)) * &self.time
            + FpVar::constant(F::from(1_u64 << 34)) * &self.addr;

        for i in 0..self.vals.len() {
            hash += &perm_chal[i + 1] * &self.vals[i];
        }

        Ok(&perm_chal[0] - hash)
    }

    fn ivcify(&self, cs: ConstraintSystemRef<F>) -> Result<(), SynthesisError> {
        let (_, time_out) =
            FpVar::new_input_output_pair(cs.clone(), || Ok(F::ZERO), || self.time.value())?;
        self.time.enforce_equal(&time_out)?;

        let (_, addr_out) =
            FpVar::new_input_output_pair(cs.clone(), || Ok(F::ZERO), || self.addr.value())?;
        self.addr.enforce_equal(&addr_out)?;

        let (_, sr_out) =
            FpVar::new_input_output_pair(cs.clone(), || Ok(F::ZERO), || self.sr.value())?;
        self.sr.enforce_equal(&sr_out)?;

        for v in &self.vals {
            let (_, val_out) =
                FpVar::new_input_output_pair(cs.clone(), || Ok(F::ZERO), || v.value())?;
            v.enforce_equal(&val_out)?;
        }
        Ok(())
    }
}

// builds the witness for RunningMem
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MemBuilder<F: ArkPrimeField> {
    // bookeeping
    mem: HashMap<(usize, usize), MemElem<F>>,
    pub stack_ptrs: Vec<usize>,
    // nebula traces
    pub_is: Vec<MemElem<F>>,
    priv_is: Vec<MemElem<F>>,
    rs: Vec<MemElem<F>>,
    ws: Vec<MemElem<F>>,
    pub_fs: HashMap<usize, MemElem<F>>,
    priv_fs: HashMap<usize, MemElem<F>>,
    // params
    pub mem_spaces: HashMap<usize, MemType>,
    ts: usize,
    max_addr: usize,
    max_elem_len: usize,
}

impl<F: ArkPrimeField> MemBuilder<F> {
    pub fn new(mut mem_tags_sizes: Vec<MemType>) -> Self {
        let max_elem_len = mem_tags_sizes
            .iter()
            .map(|m| {
                let ell = m.elem_len();
                assert!(ell > 0);
                ell
            })
            .max()
            .unwrap_or_default();

        mem_tags_sizes.sort();
        mem_tags_sizes.dedup();

        // no duplicate tags
        let mut tag_vec = mem_tags_sizes
            .iter()
            .map(|m| m.tag())
            .collect::<Vec<usize>>();
        tag_vec.dedup();
        assert_eq!(tag_vec.len(), mem_tags_sizes.len());

        let mut mem_spaces = new_hash_map();
        let mut num_stacks = 0;
        for (i, mut m) in mem_tags_sizes.into_iter().enumerate() {
            if m.is_stack() {
                num_stacks += 1;
            }

            let t = m.tag_replace(i);
            mem_spaces.insert(t, m);
        }

        //println!("MEM SPACES {:#?}", mem_spaces);

        Self {
            mem: new_hash_map(),
            stack_ptrs: vec![0; num_stacks],
            pub_is: Vec::new(),
            priv_is: Vec::new(),
            rs: Vec::new(),
            ws: Vec::new(),
            pub_fs: new_hash_map(),
            priv_fs: new_hash_map(),
            mem_spaces,
            ts: 0,
            max_addr: 0,
            max_elem_len,
        }
    }

    pub fn get_stack_ptr(&self, tag: usize) -> usize {
        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(ty.is_stack());
        self.stack_ptrs[ty.tag()]
    }

    pub fn push(&mut self, tag: usize, vals: Vec<F>) {
        self.cond_push(true, tag, vals)
    }

    pub fn cond_push(&mut self, cond: bool, tag: usize, vals: Vec<F>) {
        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(ty.is_stack());
        assert_eq!(vals.len(), ty.elem_len(), "Element not correct length");
        let sr = ty.tag();

        let ts = if cond {
            self.ts += 1;
            self.ts
            //assert!((self.ts as u64) < (1_u64 << 32));
        } else {
            0
        };

        let addr = self.stack_ptrs[sr];
        //let write_elem =
        //if !cond {
        //    MemElem::padding(addr, ty.elem_len())
        //} else {
        let write_elem = MemElem::new(
            F::from(ts as u64),
            F::from(addr as u64),
            vals,
            F::from(if cond { sr as u64 } else { 0 }),
        );
        // if !cond {
        //println!("[SG WIT] push {:#?}", write_elem);
        //}

        if cond {
            self.mem.insert((addr, sr), write_elem.clone());
        }
        // we
        // };

        self.ws.push(write_elem.clone());
        if cond {
            self.stack_ptrs[sr] += 1;
        }
    }

    pub fn pop(&mut self, tag: usize) -> Vec<F> {
        self.cond_pop(true, tag)
    }

    pub fn cond_pop(&mut self, cond: bool, tag: usize) -> Vec<F> {
        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(ty.is_stack());
        let sr = ty.tag();

        if cond {
            self.ts += 1;
            self.stack_ptrs[sr] -= 1;
            //assert!((self.ts as u64) < (1_u64 << 32));
        }

        let addr = self.stack_ptrs[sr];
        let read_elem = if !cond {
            let re = MemElem::padding(addr, ty.elem_len());
            // re.sr = F::from(sr as u64);
            re
        } else if self.mem.contains_key(&(addr, sr)) {
            let re = self.mem.get(&(addr, sr)).unwrap().clone();
            assert_eq!(re.addr, F::from(addr as u64));
            re
        } else {
            panic!("Uninitialized memory addr")
        };
        self.rs.push(read_elem.clone());

        //println!("[SG WIT] pop {:#?} @ {:#?}", read_elem.vals, addr);

        read_elem.vals
    }

    // don't record this operation
    pub fn cond_nondet_read(&self, cond: bool, addr: usize, tag: usize) -> Vec<F> {
        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(!ty.is_stack());
        let sr = ty.tag();

        let read_elem = if !cond {
            MemElem::padding(addr, ty.elem_len())
        } else if self.mem.contains_key(&(addr, sr)) {
            let re = self.mem.get(&(addr, sr)).unwrap().clone();
            assert_eq!(re.addr, F::from(addr as u64));
            re
        } else {
            panic!("Uninitialized memory addr")
        };
        read_elem.vals
    }

    pub fn read(&mut self, addr: usize, tag: usize) -> Vec<F> {
        self.cond_read(true, addr, tag)
    }

    pub fn cond_read(&mut self, cond: bool, addr: usize, tag: usize) -> Vec<F> {
        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(!ty.is_stack());
        let sr = ty.tag();

        let read_elem = if !cond {
            MemElem::padding(addr, ty.elem_len())
        } else if self.mem.contains_key(&(addr, sr)) {
            let re = self.mem.get(&(addr, sr)).unwrap().clone();
            assert_eq!(re.addr, F::from(addr as u64));
            re
        } else {
            panic!("Uninitialized memory addr")
        };
        self.rs.push(read_elem.clone());

        if cond {
            self.ts += 1;
            //assert!((self.ts as u64) < (1_u64 << 32));
        }

        let write_elem = if !cond {
            MemElem::padding(addr, ty.elem_len())
        } else {
            let we = MemElem::new(
                F::from(self.ts as u64),
                F::from(addr as u64),
                read_elem.vals.clone(),
                F::from(sr as u64),
            );

            self.mem.insert((addr, sr), we.clone());
            we
        };

        self.ws.push(write_elem.clone());

        if cond {
            let mut ext_write_elem = write_elem.clone();
            ext_write_elem
                .vals
                .extend(vec![F::ZERO; self.max_elem_len - ext_write_elem.vals.len()]);
            match ty {
                MemType::PubROM(_, _) | MemType::PubRAM(_, _) => {
                    self.pub_fs.insert(addr, ext_write_elem);
                }
                MemType::PrivROM(_, _) | MemType::PrivRAM(_, _) => {
                    self.priv_fs.insert(addr, ext_write_elem);
                }
                MemType::Stack(_, _) => panic!(),
            }
        }

        //  if cond {
        // println!("[SG WIT] read {:#?}", write_elem);
        // }

        read_elem.vals
    }

    // initialize memory
    // note: if you plan on writing to an addr (not stack), it must be initialized

    pub fn init(&mut self, addr: usize, vals: Vec<F>, tag: usize) {
        self.init_with_time(0, addr, vals, tag);
    }

    pub fn init_with_time(&mut self, time: usize, addr: usize, vals: Vec<F>, tag: usize) {
        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(!ty.is_stack());
        let sr = ty.tag();

        // assert_eq!(vals.len(), ty.elem_len(), "Element not correct length");
        let expected = ty.elem_len();
        assert!(
            vals.len() >= expected && vals[expected..].iter().all(|&v| v == F::ZERO),
            "Element not correct length {:#?}, len={}",
            vals,
            expected
        );

        if (time != 0) && (time > self.ts) {
            self.ts = time + 1;
        }

        assert_ne!(addr, 0);
        self.max_addr = max(self.max_addr, addr);

        assert!(!self.mem.contains_key(&(addr, sr)));
        //assert!((addr as u64) < (1_u64 << 32));

        let elem = MemElem::new(
            F::from(time as u64),
            F::from(addr as u64),
            vals.clone(),
            F::from(sr as u64),
        );
        self.mem.insert((addr, sr), elem.clone());

        let mut ext_elem = elem.clone();
        ext_elem
            .vals
            .extend(vec![F::ZERO; self.max_elem_len - ext_elem.vals.len()]);

        match ty {
            MemType::PrivRAM(_, _) | MemType::PrivROM(_, _) => {
                //println!("PRIV INIT {:#?} {:#?}: {:#?}", addr, ty, vals);
                self.priv_is.push(elem.clone());
                self.priv_fs.insert(addr, ext_elem.clone());
            }
            MemType::PubRAM(_, _) | MemType::PubROM(_, _) => {
                //println!("PUB INIT {:#?} {:#?}: {:#?}", addr, ty, vals);
                self.pub_is.push(elem.clone());
                self.pub_fs.insert(addr, ext_elem.clone());
            }
            MemType::Stack(_, _) => panic!("you don't need to initialize stacks"),
        }
    }

    pub fn cond_write(&mut self, cond: bool, addr: usize, vals: Vec<F>, tag: usize) {
        //   if cond {
        //        println!("[SG WIT] write {:#?}", vals);
        // }

        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(!ty.is_stack());
        assert_eq!(vals.len(), ty.elem_len(), "Element not correct length");
        let sr = match ty {
            MemType::PrivROM(_, _) | MemType::PubROM(_, _) => panic!("cannot write to ROM"),
            MemType::Stack(_, _) => panic!("cannot write to stack (try pushing)"),
            _ => ty.tag(),
        };

        let read_elem = if !cond {
            &MemElem::padding(addr, ty.elem_len())
        } else if self.mem.contains_key(&(addr, sr)) {
            let re = self.mem.get(&(addr, sr)).unwrap();
            assert_eq!(re.addr, F::from(addr as u64));
            re
        } else {
            panic!("Uninitialized memory addr")
        };

        self.rs.push(read_elem.clone());
        if cond {
            self.ts += 1;
            //assert!((self.ts as u64) < (1_u64 << 32));
        }

        let write_elem = if !cond {
            MemElem::new(F::from(0), read_elem.addr, vals, F::from(0))
        } else {
            let we = MemElem::new(
                F::from(self.ts as u64),
                read_elem.addr,
                vals,
                F::from(sr as u64),
            );

            self.mem.insert((addr, sr), we.clone());

            we
        };

        self.ws.push(write_elem.clone());

        if cond {
            let mut ext_write_elem = write_elem.clone();
            ext_write_elem
                .vals
                .extend(vec![F::ZERO; self.max_elem_len - ext_write_elem.vals.len()]);

            match ty {
                MemType::PrivRAM(_, _) => {
                    self.priv_fs.insert(addr, ext_write_elem);
                }
                MemType::PubRAM(_, _) => {
                    self.pub_fs.insert(addr, ext_write_elem);
                }
                MemType::PrivROM(_, _) | MemType::PubROM(_, _) | MemType::Stack(_, _) => {
                    panic!()
                }
            }
        }
    }

    pub fn write(&mut self, addr: usize, vals: Vec<F>, tag: usize) {
        self.cond_write(true, addr, vals, tag)
    }

    fn ic_to_ram(
        &self,
        ic_gen: &Incremental<E1, E2>,
        read_batch_size: usize,
        write_batch_size: usize,
        scan_priv_batch_size: usize,
        scan_pub_batch_size: usize,
        num_iters: usize,
        sep_final: bool, // true -> cmts/ivcify =  [is, rs, ws, stk], [fs]
        // false -> cmts/ivcify = [is, rs, ws, stk, fs]
        priv_fs: &[MemElem<F>],
        pub_fs: &[MemElem<F>],
        padding: &MemElem<F>,
    ) -> (Vec<N2>, Vec<Vec<N1>>, Vec<Vec<N1>>) {
        let num_cmts = if sep_final { 2 } else { 1 };

        let mut ci: Vec<Option<N2>> = vec![None; num_cmts];
        // let mut inner_commits: Vec<Vec<Option<Commitment<E1>>>> =
        //    vec![vec![None; num_iters]; num_cmts];
        //let mut blinds: Vec<Vec<N1>> = vec![vec![N1::zero(); num_cmts]; num_iters];
        //let mut ram_hints = vec![Vec::new(); num_iters];

        let zipped: Vec<(Vec<Commitment<E1>>, Vec<N1>, Vec<N1>)> = (0..num_iters)
            .into_par_iter()
            .map(|i| {
                let mut is_hint = Vec::new();
                let mut rs_hint = Vec::new();
                let mut ws_hint = Vec::new();
                let mut fs_hint = Vec::new();

                let is_slice = if (i * scan_priv_batch_size + scan_priv_batch_size)
                    <= self.priv_is.len()
                {
                    self.priv_is[(i * scan_priv_batch_size)
                        ..(i * scan_priv_batch_size + scan_priv_batch_size)]
                        .to_vec()
                } else if (i * scan_priv_batch_size) <= self.priv_is.len() {
                    let mut is_slice = self.priv_is[(i * scan_priv_batch_size)..].to_vec();
                    is_slice.extend(vec![padding.clone(); scan_priv_batch_size - is_slice.len()]);

                    is_slice
                } else {
                    vec![padding.clone(); scan_priv_batch_size]
                };
                for im in is_slice {
                    let nova_im: Vec<N1> = im
                        .get_vec()
                        .iter()
                        .map(|a| ark_to_nova_field::<F, N1>(a))
                        .collect();
                    is_hint.extend(nova_im);
                }

                for (scan_batch_size, fs_vec) in [
                    (scan_priv_batch_size, priv_fs),
                    (scan_pub_batch_size, pub_fs),
                ] {
                    let fs_slice = if (i * scan_batch_size + scan_batch_size) <= fs_vec.len() {
                        fs_vec[(i * scan_batch_size)..(i * scan_batch_size + scan_batch_size)]
                            .to_vec()
                    } else if (i * scan_batch_size) <= fs_vec.len() {
                        let mut fs_slice = fs_vec[(i * scan_batch_size)..].to_vec();
                        fs_slice.extend(vec![padding.clone(); scan_batch_size - fs_slice.len()]);

                        fs_slice
                    } else {
                        vec![padding.clone(); scan_batch_size]
                    };

                    for fm in fs_slice.iter() {
                        let nova_fm: Vec<N1> = fm
                            .get_vec()
                            .iter()
                            .map(|a| ark_to_nova_field::<F, N1>(a))
                            .collect();

                        fs_hint.extend(nova_fm);
                    }
                }

                for rm in &self.rs[(i * read_batch_size)..(i * read_batch_size + read_batch_size)] {
                    /* if i == 0 {
                        println!("RM {:#?}", rm);
                    }*/

                    let nova_rm: Vec<N1> = rm
                        .get_vec()
                        .iter()
                        .map(|a| ark_to_nova_field::<F, N1>(a))
                        .collect();

                    rs_hint.extend(nova_rm);
                }

                for wm in
                    &self.ws[(i * write_batch_size)..(i * write_batch_size + write_batch_size)]
                {
                    /*if i == 0 {
                        println!("WM {:#?}", wm);
                    }*/

                    let nova_wm: Vec<N1> = wm
                        .get_vec()
                        .iter()
                        .map(|a| ark_to_nova_field::<F, N1>(a))
                        .collect();
                    ws_hint.extend(nova_wm);
                }

                let isb = is_hint.len();
                let rsb = rs_hint.len();
                let wsb = ws_hint.len();
                let fsb = fs_hint.len();

                /* if i == 0 {
                    println!(
                        "IS {:#?}, RS {:#?}, WS {:#?}, FS {:#?}",
                        is_hint.len(),
                        rs_hint.len(),
                        ws_hint.len(),
                        fs_hint.len()
                    );
                }*/

                let mut ordered_hints: Vec<_> = is_hint;
                ordered_hints.extend(rs_hint);
                ordered_hints.extend(ws_hint);
                ordered_hints.extend(fs_hint);

                let hint_ranges = if sep_final {
                    vec![
                        0..(isb + rsb + wsb),
                        (isb + rsb + wsb)..(isb + fsb + rsb + wsb),
                    ]
                } else {
                    vec![0..(isb + fsb + rsb + wsb)]
                };
                //println!("HINT RANGES {:#?}", hint_ranges);

                let mut cmt_wits = vec![Vec::new(); num_cmts];

                for k in 0..num_cmts {
                    for (j, range) in hint_ranges.iter().enumerate() {
                        if j == k {
                            cmt_wits[k].extend(&ordered_hints[range.clone()]);
                        } else {
                            cmt_wits[k].extend(vec![N1::zero(); range.len()]);
                        }
                    }
                }

                let mut blinds_i = Vec::new();
                let mut inner_commits_i = Vec::new();
                for j in 0..num_cmts {
                    let (inner, blind) = ic_gen.inner_commit(&cmt_wits[j]);

                    //inner_commits[i][j] = Some(inner);
                    inner_commits_i.push(inner);
                    //blinds[i][j] = blind;
                    blinds_i.push(blind);
                }

                //ram_hints[i] = ordered_hints;
                (inner_commits_i, blinds_i, ordered_hints)
            })
            .collect();

        let (inner_commits, blinds, ram_hints): (
            Vec<Vec<Commitment<E1>>>,
            Vec<Vec<N1>>,
            Vec<Vec<N1>>,
        ) = multiunzip(zipped);

        // let mut inner_commits: Vec<Vec<Option<Commitment<E1>>>> =
        //    vec![vec![None; num_iters]; num_cmts];
        //let mut blinds: Vec<Vec<N1>> = vec![vec![N1::zero(); num_cmts]; num_iters];
        //let mut ram_hints = vec![Vec::new(); num_iters];

        for i in 0..num_iters {
            for j in 0..num_cmts {
                //println!("cmt wits {:#?}", cmt_wits[j]);
                let hash = ic_gen.hash(ci[j], &inner_commits[i][j]);
                ci[j] = Some(hash);
            }
        }

        let final_cmts = ci.iter().map(|c| c.unwrap()).collect();

        (final_cmts, blinds, ram_hints)
    }

    // should only be used for testing
    pub fn get_mem_wits(&self) -> &HashMap<(usize, usize), MemElem<F>> {
        &self.mem
    }

    pub fn get_tag_map(&self, tag: usize) -> usize {
        self.mem_spaces.get(&tag).unwrap().tag()
    }

    // consumes the mem builder object
    pub fn new_running_mem<P: AsRef<Path>>(
        mut self,
        ro_consts: ROConstants<E1>,
        heap_batch_sizes: Vec<(usize, usize)>, // (tag, batch size)
        stk_batch_sizes: Vec<(usize, usize, usize)>, // (tag, push batch size, pop batch size)
        sep_final: bool,                       // true -> cmts/ivcify =  [is], [rs, ws], [fs]
        // false -> cmts/ivcify = [is, rs, ws, fs]
        path: P,
    ) -> (Vec<Vec<N1>>, Vec<Vec<N1>>, Vec<usize>, RunningMem<F>) {
        let mut read_batch_size = 0;
        let mut write_batch_size = 0;
        let mut main_chunk_len = 0;
        let mut sep_chunk_len = 0;
        for (t, b) in &heap_batch_sizes {
            let m = self.mem_spaces.get(&t).unwrap();
            if m.is_stack() {
                panic!("tag relates to stack memory");
            } else {
                main_chunk_len += 2 * b * (3 + m.elem_len());
                read_batch_size += b;
                write_batch_size += b;
            }
        }

        for (t, push_b, pop_b) in &stk_batch_sizes {
            let m = self.mem_spaces.get(&t).unwrap();
            if !m.is_stack() {
                panic!("tag relates to heap memory");
            } else {
                read_batch_size += pop_b;
                write_batch_size += push_b;
                main_chunk_len += (push_b + pop_b) * (3 + m.elem_len());
            }
        }

        assert!(
            !self.rs.is_empty()
                && !self.ws.is_empty()
                && read_batch_size > 0
                && write_batch_size > 0
        );
        assert_eq!(self.rs.len() % read_batch_size, 0); // assumes exact padding
        assert_eq!(self.ws.len() % write_batch_size, 0); // assumes exact padding
        let num_iters = self.rs.len() / read_batch_size;
        assert_eq!(num_iters, self.ws.len() / write_batch_size);

        // by address
        let mut priv_fs: Vec<MemElem<F>> = self.priv_fs.clone().into_values().collect();
        let mut pub_fs: Vec<MemElem<F>> = self.pub_fs.clone().into_values().collect();
        self.priv_is
            .sort_by(|a, b| a.addr.partial_cmp(&b.addr).unwrap());
        //vec_fs.sort_by(|a, b| a.sr.partial_cmp(&b.sr).unwrap());

        priv_fs.sort_by(|a, b| a.addr.partial_cmp(&b.addr).unwrap());
        pub_fs.sort_by(|a, b| a.addr.partial_cmp(&b.addr).unwrap());

        let first_pub_addr = if !pub_fs.is_empty() {
            pub_fs[0].addr
        } else {
            F::ZERO
        };
        let first_priv_addr = if !priv_fs.is_empty() {
            priv_fs[0].addr
        } else {
            F::ZERO
        };

        assert_eq!(priv_fs.len(), self.priv_is.len());
        assert_eq!(pub_fs.len(), self.pub_is.len());

        let mut mem_wits = new_hash_map();
        for elem in &mut self.pub_is {
            mem_wits.insert((elem.addr, ark_to_u64(&elem.sr) as usize), elem.clone());
            elem.vals
                .extend(vec![F::ZERO; self.max_elem_len - elem.vals.len()]);
        }
        for elem in &mut self.priv_is {
            mem_wits.insert((elem.addr, ark_to_u64(&elem.sr) as usize), elem.clone());
            elem.vals
                .extend(vec![F::ZERO; self.max_elem_len - elem.vals.len()]);
        }

        let scan_priv_per_batch = if !self.priv_is.is_empty() && !priv_fs.is_empty() {
            ((self.priv_is.len() as f32) / (num_iters as f32)).ceil() as usize
        } else {
            0
        };

        let scan_pub_per_batch = if !self.pub_is.is_empty() && !pub_fs.is_empty() {
            ((self.pub_is.len() as f32) / (num_iters as f32)).ceil() as usize
        } else {
            0
        };

        let sr_bit_limit = logmn(self.mem_spaces.len());
        let time_bit_limit = logmn(self.ts);
        assert!(time_bit_limit <= 32);
        let addr_bit_limit = logmn(self.max_addr);
        assert!(addr_bit_limit <= 254 - 34);

        // cmt
        let max_elem_len = self
            .mem_spaces
            .values()
            .map(|m| m.elem_len())
            .max()
            .unwrap_or_default();
        main_chunk_len += (scan_priv_per_batch) * (3 + max_elem_len);
        sep_chunk_len += (scan_priv_per_batch + scan_pub_per_batch) * (3 + max_elem_len);
        assert_eq!(
            heap_batch_sizes.len() + stk_batch_sizes.len(),
            self.mem_spaces.len()
        );

        let key_len = main_chunk_len + sep_chunk_len;
        let ic_gens = Incremental::<E1, E2>::setup(key_len, path);

        // this is for scan
        let padding = MemElem::padding(0, max_elem_len);

        let (ic_cmt, blinds, ram_hints) = self.ic_to_ram(
            &ic_gens,
            read_batch_size,
            write_batch_size,
            scan_priv_per_batch,
            scan_pub_per_batch,
            num_iters,
            sep_final,
            &priv_fs,
            &pub_fs,
            &padding,
        );
        //println!("RAM HINTS {:#?}", ram_hints);
        let ram_batch_sizes = if sep_final {
            vec![main_chunk_len, sep_chunk_len]
        } else {
            vec![key_len]
        };

        let nova_perm_chal = sample_challenges(&ic_cmt, ro_consts);
        let mut perm_chal = vec![
            nova_to_ark_field::<N1, F>(&nova_perm_chal[0]),
            nova_to_ark_field::<N1, F>(&nova_perm_chal[1]),
        ];

        let mut chal_pow = perm_chal[1];
        for _ in 1..max_elem_len {
            chal_pow *= perm_chal[1];
            perm_chal.push(chal_pow);
        }

        let mut rm = RunningMem {
            priv_is: self.priv_is,
            pub_is: self.pub_is,
            mem_wits,
            priv_fs,
            pub_fs,
            pub_hash: F::one(),
            ts: F::zero(),
            perm_chal,
            scan_priv_per_batch,
            scan_pub_per_batch,
            priv_s: 0,
            pub_s: 0,
            mem_spaces: self.mem_spaces,
            padding,
            time_bit_limit,
            addr_bit_limit,
            sr_bit_limit,
            verifier_mode: false,
            ic_cmt: ICCmt::new(ic_cmt),
            running_priv_i: first_priv_addr,
            running_pub_i: first_pub_addr,
            running_is: F::ONE,
            running_rs: F::ONE,
            running_ws: F::ONE,
            running_fs: F::ONE,
            stack_ptrs: vec![F::ZERO; self.stack_ptrs.len()],
        };

        rm.pub_hash = rm.get_pub_is_hash();

        (blinds, ram_hints, ram_batch_sizes, rm)
    }
}

#[derive(
    Clone, Debug, PartialEq, Eq, Serialize, Deserialize, CanonicalSerialize, CanonicalDeserialize,
)]
pub struct RunningMem<F: ArkPrimeField> {
    priv_is: Vec<MemElem<F>>,
    pub_is: Vec<MemElem<F>>,
    mem_wits: HashMap<(F, usize), MemElem<F>>,
    priv_fs: Vec<MemElem<F>>,
    pub_fs: Vec<MemElem<F>>,
    pub_hash: F,
    ts: F,
    pub perm_chal: Vec<F>,
    pub scan_priv_per_batch: usize,
    pub scan_pub_per_batch: usize,
    priv_s: usize, // iter through scan
    pub_s: usize,  // iter through scan
    mem_spaces: HashMap<usize, MemType>,
    padding: MemElem<F>,
    time_bit_limit: usize,
    addr_bit_limit: usize,
    sr_bit_limit: usize,
    pub verifier_mode: bool,
    ic_cmt: ICCmt,
    // ivc storage
    running_priv_i: F,
    running_pub_i: F,
    running_is: F,
    running_rs: F,
    running_ws: F,
    running_fs: F,
    stack_ptrs: Vec<F>,
}

#[derive(Clone, Debug)]
pub struct RunningMemWires<F: ArkPrimeField> {
    // for multiple calls in one CS
    pub cs: ConstraintSystemRef<F>,
    pub running_priv_i: FpVar<F>,
    pub running_pub_i: FpVar<F>,
    pub running_is: FpVar<F>,
    pub running_rs: FpVar<F>,
    pub running_ws: FpVar<F>,
    pub running_fs: FpVar<F>,
    pub ts_m1: FpVar<F>,
    pub perm_chal: Vec<FpVar<F>>,
    pub stack_ptrs: Vec<FpVar<F>>,
    pub last_check: Option<Boolean<F>>,
    pub pub_is_hash: FpVar<F>,
    scan_called: bool,
    // ivc bookkeeping
    rs_ops: Vec<MemElemWires<F>>,
    ws_ops: Vec<MemElemWires<F>>,
    is_ops: Vec<MemElemWires<F>>,
    fs_ops: Vec<MemElemWires<F>>,
    prev_running_priv_i: FpVar<F>,
    prev_running_pub_i: FpVar<F>,
    prev_running_is: FpVar<F>,
    prev_running_rs: FpVar<F>,
    prev_running_ws: FpVar<F>,
    prev_running_fs: FpVar<F>,
    prev_stack_ptrs: Vec<FpVar<F>>,
    prev_ts_m1: FpVar<F>,
}

impl<F: ArkPrimeField> RunningMem<F> {
    pub fn get_dummy(&self) -> Self {
        Self {
            priv_is: vec![self.padding.clone(); self.priv_is.len()],
            pub_is: self.pub_is.clone(),
            mem_wits: new_hash_map(),
            priv_fs: vec![self.padding.clone(); self.priv_fs.len()],
            pub_fs: vec![self.padding.clone(); self.pub_fs.len()],
            pub_hash: self.pub_hash,
            ts: F::zero(),
            perm_chal: self.perm_chal.clone(),
            scan_priv_per_batch: self.scan_priv_per_batch,
            scan_pub_per_batch: self.scan_pub_per_batch,
            priv_s: self.priv_s,
            pub_s: self.pub_s,
            mem_spaces: self.mem_spaces.clone(),
            padding: self.padding.clone(),
            time_bit_limit: self.time_bit_limit,
            addr_bit_limit: self.addr_bit_limit,
            sr_bit_limit: self.sr_bit_limit,
            verifier_mode: true,
            ic_cmt: self.ic_cmt.clone(),
            running_priv_i: self.running_priv_i,
            running_pub_i: self.running_pub_i,
            running_is: F::ONE,
            running_rs: F::ONE,
            running_ws: F::ONE,
            running_fs: F::ONE,
            stack_ptrs: vec![F::ZERO; self.stack_ptrs.len()],
        }
    }

    pub fn get_tag_map(&self, tag: usize) -> usize {
        self.mem_spaces.get(&tag).unwrap().tag()
    }

    pub fn get_stack_ptr<'a>(&self, tag: usize, w: &'a RunningMemWires<F>) -> &'a FpVar<F> {
        let ty = self.mem_spaces.get(&tag).unwrap();
        assert!(ty.is_stack());
        &w.stack_ptrs[ty.tag()]
    }

    pub fn verifier_checks(&self, zn: &[N1], acc_cmt: &[N2], ro_consts: ROConstants<E1>) {
        assert!(self.verifier_mode);

        // pub hash
        assert_eq!(ark_to_nova_field::<F, N1>(&self.get_pub_is_hash()), zn[2]);

        // is * ws == rs * fs
        assert_eq!(zn[3], N1::from(1));

        // stacks
        let n_stacks = self.stack_ptrs.len();
        let stack_base = 11;
        for z in &zn[stack_base..stack_base + n_stacks] {
            assert_eq!(*z, N1::from(0));
        }

        // incr cmt = acc cmt
        for (cmt, acmt) in self.ic_cmt.inner().iter().zip(acc_cmt.iter()) {
            assert_eq!(cmt, acmt);
        }

        // randomness correct
        let nova_perm_chal = sample_challenges(acc_cmt, ro_consts);
        assert_eq!(nova_perm_chal[0], zn[0]);
        assert_eq!(nova_perm_chal[1], zn[1]);
    }

    // can be called by prove on real RunningMem or by Verifier on dummy to produce same result
    pub fn get_pub_is_hash(&self) -> F {
        self.pub_is
            .par_iter()
            .map(|e| e.hash(&self.perm_chal))
            .product::<F>()
    }

    pub fn padding(&self, cs: ConstraintSystemRef<F>) -> Result<MemElemWires<F>, SynthesisError> {
        Ok(MemElemWires::new(
            FpVar::new_witness(cs.clone(), || Ok(self.padding.time))?,
            FpVar::new_witness(cs.clone(), || Ok(self.padding.addr))?,
            self.padding
                .vals
                .iter()
                .map(|v| FpVar::new_witness(cs.clone(), || Ok(v)))
                .collect::<Result<Vec<FpVar<F>>, _>>()?,
            FpVar::new_witness(cs.clone(), || Ok(self.padding.sr))?,
        ))
    }

    // should only be used for testing
    pub fn get_mem_wits(&self) -> &HashMap<(F, usize), MemElem<F>> {
        &self.mem_wits
    }

    pub fn begin_new_circuit(
        &mut self,
        cs: ConstraintSystemRef<F>,
    ) -> Result<RunningMemWires<F>, SynthesisError> {
        let running_priv_i = FpVar::new_witness(cs.clone(), || Ok(self.running_priv_i))?;
        let running_pub_i = FpVar::new_witness(cs.clone(), || Ok(self.running_pub_i))?;
        let running_is = FpVar::new_witness(cs.clone(), || Ok(self.running_is))?;
        let running_rs = FpVar::new_witness(cs.clone(), || Ok(self.running_rs))?;
        let running_ws = FpVar::new_witness(cs.clone(), || Ok(self.running_ws))?;
        let running_fs = FpVar::new_witness(cs.clone(), || Ok(self.running_fs))?;
        let ts_m1 = FpVar::new_witness(cs.clone(), || Ok(self.ts))?;
        let mut perm_chal = vec![
            FpVar::new_witness(cs.clone(), || Ok(self.perm_chal[0]))?,
            FpVar::new_witness(cs.clone(), || Ok(self.perm_chal[1]))?,
        ];
        let max_elem_len = self
            .mem_spaces
            .values()
            .map(|m| m.elem_len())
            .max()
            .unwrap_or_default();

        let mut chal_pow = perm_chal[1].clone();
        for _ in 1..max_elem_len {
            chal_pow = &chal_pow * &perm_chal[1];
            perm_chal.push(chal_pow.clone());
        }

        let pub_is_hash = FpVar::new_witness(cs.clone(), || Ok(self.pub_hash))?;

        let stack_ptrs = self
            .stack_ptrs
            .iter()
            .map(|sp| FpVar::new_witness(cs.clone(), || Ok(sp)))
            .collect::<Result<Vec<FpVar<F>>, _>>()?;

        let prev_running_priv_i = running_priv_i.clone();
        let prev_running_pub_i = running_pub_i.clone();
        let prev_running_is = running_is.clone();
        let prev_running_rs = running_rs.clone();
        let prev_running_ws = running_ws.clone();
        let prev_running_fs = running_fs.clone();
        let prev_stack_ptrs = stack_ptrs.clone();
        let prev_ts_m1 = ts_m1.clone();

        Ok(RunningMemWires {
            cs: cs.clone(),
            running_priv_i,
            running_pub_i,
            running_is,
            running_rs,
            running_ws,
            running_fs,
            ts_m1,
            perm_chal,
            pub_is_hash,
            stack_ptrs,
            last_check: None,
            scan_called: false,
            rs_ops: vec![],
            ws_ops: vec![],
            is_ops: vec![],
            fs_ops: vec![],
            prev_running_priv_i,
            prev_running_pub_i,
            prev_running_is,
            prev_running_rs,
            prev_running_ws,
            prev_running_fs,
            prev_stack_ptrs,
            prev_ts_m1,
        })
    }

    pub fn conditional_push(
        &mut self,
        cond: &Boolean<F>,
        tag: usize, // which stack (0, 1, 2, etc)
        vals: Vec<FpVar<F>>,
        w: &mut RunningMemWires<F>,
    ) -> Result<(), SynthesisError> {
        let ty = self.mem_spaces.get(&tag).unwrap();
        match ty {
            MemType::Stack(_, _) => {}
            _ => panic!("cannot push to RAM/ROM"),
        };
        assert_eq!(ty.elem_len(), vals.len());

        // ts = ts + 1
        let ts = FpVar::new_witness(w.cs.clone(), || {
            Ok(if cond.value()? {
                w.ts_m1.value()? + F::one()
            } else {
                F::zero() //w.ts_m1.value()?
            })
        })?;
        ts.conditional_enforce_equal(&(&w.ts_m1 + &FpVar::one()), &cond)?;

        w.ts_m1 = cond.select(&ts, &w.ts_m1)?;
        if cond.value()? {
            self.ts = w.ts_m1.value()?;
        }

        // memory namespace (below)
        let addr = &w.stack_ptrs[ty.tag()];

        let sr = if cond.value()? { ty.tag() } else { 0 };
        if cond.value()? && !self.verifier_mode {
            self.mem_wits.insert(
                (addr.value()?, sr),
                MemElem::new(
                    ts.value()?,
                    addr.value()?,
                    vals.iter()
                        .map(|v| v.value())
                        .collect::<Result<Vec<F>, _>>()?,
                    F::from(sr as u64),
                ),
            );
        }

        // WS = WS * tup
        // write mem elem sr == read mem elem sr (important to perserve this wire)
        let write_mem_elem = MemElemWires::new(
            ts,
            addr.clone(),
            vals,
            FpVar::new_witness(w.cs.clone(), || Ok(F::from(sr as u64)))?,
        );
        //       if !cond.value()? {
        //println!("[SG CIRC] push",);
        //write_mem_elem.print_vals();
        //     }

        // memory namespace
        write_mem_elem.sr.conditional_enforce_equal(
            &FpVar::<F>::new_constant(w.cs.clone(), F::from(ty.tag() as u64))?,
            cond,
        )?;

        let next_running_ws = &w.running_ws * write_mem_elem.hash(&w.perm_chal)?;
        w.running_ws = cond.select(&next_running_ws, &w.running_ws)?;

        // sp ++
        let stk_ptr_tag = ty.tag();
        w.stack_ptrs[stk_ptr_tag] = cond.select(
            &(&w.stack_ptrs[stk_ptr_tag] + FpVar::one()),
            &w.stack_ptrs[stk_ptr_tag],
        )?;

        w.ws_ops.push(write_mem_elem);

        Ok(())
    }

    pub fn conditional_pop(
        &mut self,
        cond: &Boolean<F>,
        tag: usize, // which stack (0, 1, 2, etc)
        w: &mut RunningMemWires<F>,
    ) -> Result<MemElemWires<F>, SynthesisError> {
        let ty = self.mem_spaces.get(&tag).unwrap();
        match ty {
            MemType::Stack(_, _) => {}
            _ => panic!("cannot push to RAM/ROM"),
        };

        // ts = ts + 1
        let ts = FpVar::new_witness(w.cs.clone(), || {
            Ok(if cond.value()? {
                w.ts_m1.value()? + F::one()
            } else {
                F::zero() //w.ts_m1.value()?
            })
        })?;
        ts.conditional_enforce_equal(&(&w.ts_m1 + &FpVar::one()), &cond)?;
        //cee_pack_l.push(ts.clone());
        //cee_pack_r.push(&w.ts_m1 + &FpVar::one());

        w.ts_m1 = cond.select(&ts, &w.ts_m1)?;
        if cond.value()? {
            self.ts = w.ts_m1.value()?;
        }

        // sp --
        let stk_ptr_tag = ty.tag();
        w.stack_ptrs[stk_ptr_tag] = cond.select(
            &(&w.stack_ptrs[stk_ptr_tag] - FpVar::one()),
            &w.stack_ptrs[stk_ptr_tag],
        )?;
        let addr = &w.stack_ptrs[stk_ptr_tag];

        let sr = if cond.value()? { ty.tag() } else { 0 };
        let read_wit = if self.verifier_mode || !cond.value()? {
            &MemElem {
                time: F::zero(),
                addr: addr.value()?,
                vals: vec![F::zero(); ty.elem_len()],
                sr: F::zero(),
            }
        } else {
            let rw = self.mem_wits.get(&(addr.value()?, sr)).unwrap();
            assert_eq!(ty.elem_len(), rw.vals.len());
            assert_eq!(rw.addr, addr.value()?);
            assert_eq!(rw.sr, F::from(sr as u64));
            rw
        };

        let read_mem_elem = MemElemWires::new(
            FpVar::new_witness(w.cs.clone(), || Ok(read_wit.time))?,
            addr.clone(),
            read_wit
                .vals
                .iter()
                .map(|v| FpVar::new_witness(w.cs.clone(), || Ok(v)))
                .collect::<Result<Vec<FpVar<F>>, _>>()?,
            FpVar::new_witness(w.cs.clone(), || Ok(F::from(sr as u64)))?,
        );
        // memory namespace
        read_mem_elem.sr.conditional_enforce_equal(
            &FpVar::<F>::new_constant(w.cs.clone(), F::from(ty.tag() as u64))?,
            cond,
        )?;

        // t < ts
        let bit = custom_ge(&read_mem_elem.time, &ts, 32, w.cs.clone())?;
        bit.conditional_enforce_equal(&Boolean::constant(true), &cond)?;
        //cee_pack_l.push(bit.into());
        //cee_pack_r.push(FpVar::one());

        // RS = RS * tup
        let next_running_rs = &w.running_rs * read_mem_elem.hash(&w.perm_chal)?;
        w.running_rs = cond.select(&next_running_rs, &w.running_rs)?;

        w.rs_ops.push(read_mem_elem.clone());

        /*println!(
            "[SG CIRC] pop {:#?} @ {:#?}",
            read_mem_elem
                .vals
                .iter()
                .map(|w| w.value().unwrap())
                .collect::<Vec<F>>(),
            addr.value()?,
        );*/

        Ok(read_mem_elem)
    }

    pub fn pop(
        &mut self,
        tag: usize, // which stack (0, 1, 2, etc)
        w: &mut RunningMemWires<F>,
    ) -> Result<MemElemWires<F>, SynthesisError> {
        self.conditional_pop(&Boolean::TRUE, tag, w)
    }

    pub fn push(
        &mut self,
        tag: usize, // which stack (0, 1, 2, etc)
        vals: Vec<FpVar<F>>,
        w: &mut RunningMemWires<F>,
    ) -> Result<(), SynthesisError> {
        self.conditional_push(&Boolean::TRUE, tag, vals, w)
    }

    pub fn conditional_write(
        &mut self,
        cond: &Boolean<F>,
        addr: &FpVar<F>,
        vals: Vec<FpVar<F>>,
        tag: usize,
        w: &mut RunningMemWires<F>,
    ) -> Result<(), SynthesisError> {
        /*    if cond.value()? {
            println!(
                "[SG CIRC] write {:#?}",
                vals.iter().map(|w| w.value().unwrap()).collect::<Vec<F>>()
            );
        }*/

        let ty = self.mem_spaces.get(&tag).unwrap();
        match ty {
            MemType::PrivROM(_, _) | MemType::PubROM(_, _) => panic!("cannot write to ROM"),
            _ => {}
        };

        let mut cee_pack_l = Vec::new();
        let mut cee_pack_r = Vec::new();

        let ops = self.conditional_op(
            cond,
            addr,
            Some(vals),
            ty.clone(),
            &mut cee_pack_l,
            &mut cee_pack_r,
            w,
        )?;

        chunk_cee(
            cond,
            &cee_pack_l,
            &cee_pack_r,
            max(self.time_bit_limit, self.sr_bit_limit),
        )?;

        w.rs_ops.push(ops.0);
        w.ws_ops.push(ops.1);
        Ok(())
    }

    pub fn write(
        &mut self,
        addr: &FpVar<F>,
        vals: Vec<FpVar<F>>,
        tag: usize,
        w: &mut RunningMemWires<F>,
    ) -> Result<(), SynthesisError> {
        self.conditional_write(&Boolean::TRUE, addr, vals, tag, w)
    }

    pub fn conditional_read(
        &mut self,
        cond: &Boolean<F>,
        addr: &FpVar<F>,
        tag: usize,
        w: &mut RunningMemWires<F>,
    ) -> Result<MemElemWires<F>, SynthesisError> {
        let ty = self.mem_spaces.get(&tag).unwrap();
        let mut cee_pack_l = Vec::new();
        let mut cee_pack_r = Vec::new();

        let ops = self.conditional_op(
            cond,
            addr,
            None,
            ty.clone(),
            &mut cee_pack_l,
            &mut cee_pack_r,
            w,
        )?;

        chunk_cee(
            cond,
            &cee_pack_l,
            &cee_pack_r,
            max(self.time_bit_limit, self.sr_bit_limit),
        )?;

        let res = ops.1.clone();
        w.rs_ops.push(ops.0);
        w.ws_ops.push(ops.1);

        //  if cond.value()? {
        //        println!("[SG CIRC] read",);
        //        res.print_vals();
        // }

        Ok(res)
    }

    pub fn read(
        &mut self,
        addr: &FpVar<F>,
        tag: usize,
        w: &mut RunningMemWires<F>,
    ) -> Result<MemElemWires<F>, SynthesisError> {
        self.conditional_read(&Boolean::TRUE, addr, tag, w)
    }

    fn conditional_op(
        &mut self,
        cond: &Boolean<F>,
        addr: &FpVar<F>,
        write_vals: Option<Vec<FpVar<F>>>,
        ty: MemType,
        cee_pack_l: &mut Vec<FpVar<F>>,
        cee_pack_r: &mut Vec<FpVar<F>>,
        w: &mut RunningMemWires<F>,
    ) -> Result<(MemElemWires<F>, MemElemWires<F>), SynthesisError> {
        assert!(!matches!(ty, MemType::Stack(_, _)));
        if write_vals.is_some() {
            assert_eq!(ty.elem_len(), write_vals.as_ref().unwrap().len());
        }

        // ts = ts + 1
        let ts = FpVar::new_witness(w.cs.clone(), || {
            Ok(if cond.value()? {
                w.ts_m1.value()? + F::one()
            } else {
                F::zero() //w.ts_m1.value()?
            })
        })?;
        //ts.conditional_enforce_equal(&(&w.ts_m1 + &FpVar::one()), &cond)?;
        cee_pack_l.push(ts.clone());
        cee_pack_r.push(&w.ts_m1 + &FpVar::one());

        w.ts_m1 = cond.select(&ts, &w.ts_m1)?;
        if cond.value()? && !self.verifier_mode {
            self.ts = w.ts_m1.value()?;
        }

        let sr = ty.tag();
        let read_wit = if self.verifier_mode || !cond.value()? {
            &MemElem {
                time: F::zero(),
                addr: addr.value()?,
                vals: vec![F::zero(); ty.elem_len()],
                sr: F::zero(),
            }
        } else {
            let rw = self.mem_wits.get(&(addr.value()?, sr)).unwrap();
            assert_eq!(ty.elem_len(), rw.vals.len());
            assert_eq!(rw.addr, addr.value()?);
            rw
        };

        let read_mem_elem = MemElemWires::new(
            FpVar::new_witness(w.cs.clone(), || Ok(read_wit.time))?,
            addr.clone(),
            read_wit
                .vals
                .iter()
                .map(|v| FpVar::new_witness(w.cs.clone(), || Ok(v)))
                .collect::<Result<Vec<FpVar<F>>, _>>()?,
            FpVar::new_witness(w.cs.clone(), || Ok(read_wit.sr))?,
        );

        // t < ts (not for ROM)
        match ty {
            MemType::PrivRAM(_, _) | MemType::PubRAM(_, _) => {
                let bit = custom_ge(&read_mem_elem.time, &ts, 32, w.cs.clone())?;
                cee_pack_l.push(bit.into());
                cee_pack_r.push(FpVar::one());
            }
            MemType::Stack(_, _) => panic!(),
            _ => {}
        };

        // RS = RS * tup
        let next_running_rs = &w.running_rs * read_mem_elem.hash(&w.perm_chal)?;
        w.running_rs = cond.select(&next_running_rs, &w.running_rs)?;

        // memory namespace
        /*read_mem_elem.sr.conditional_enforce_equal(
            &FpVar::<F>::new_constant(w.cs.clone(), F::from(mem_type as u64))?,
            cond,
        )?;*/
        cee_pack_l.push(read_mem_elem.sr.clone());
        cee_pack_r.push(FpVar::constant(F::from(sr as u64)));

        let v_prime = if let Some(vals) = write_vals {
            assert_eq!(vals.len(), ty.elem_len());
            vals
        } else {
            read_mem_elem.vals.clone()
        };

        if cond.value()? && !self.verifier_mode {
            self.mem_wits.insert(
                (addr.value()?, ty.tag()),
                MemElem::new(
                    ts.value()?,
                    addr.value()?,
                    v_prime
                        .iter()
                        .map(|v| v.value())
                        .collect::<Result<Vec<F>, _>>()?,
                    read_mem_elem.sr.value()?,
                ),
            );
        }

        // WS = WS * tup
        // write mem elem sr == read mem elem sr (important to perserve this wire)
        let write_mem_elem = MemElemWires::new(ts, addr.clone(), v_prime, read_mem_elem.sr.clone());
        let next_running_ws = &w.running_ws * write_mem_elem.hash(&w.perm_chal)?;
        w.running_ws = cond.select(&next_running_ws, &w.running_ws)?;

        Ok((read_mem_elem, write_mem_elem))
    }

    // call once per step circuit
    pub fn scan(
        &mut self,
        on: &Boolean<F>,
        w: &mut RunningMemWires<F>,
        last_round: bool, // is this the last folding?
    ) -> Result<(), SynthesisError> {
        w.scan_called = true;

        if !self.priv_fs.is_empty() || !self.pub_fs.is_empty() {
            // otherwise, no need to scan

            let mut eez_pack = Vec::new();
            let mut ee_addr_pack_l = Vec::new();
            let mut ee_addr_pack_r = Vec::new();

            for (scan_per_batch, is_vec, fs_vec, mut s, priv_op) in [
                (
                    self.scan_priv_per_batch,
                    &self.priv_is,
                    &self.priv_fs,
                    self.priv_s,
                    true,
                ),
                (
                    self.scan_pub_per_batch,
                    &self.pub_is,
                    &self.pub_fs,
                    self.pub_s,
                    false,
                ),
            ] {
                for _ in 0..scan_per_batch {
                    let (final_mem_elem, cond) = if s < fs_vec.len() {
                        let fs_wit = fs_vec[s].clone();
                        (
                            MemElemWires::new(
                                FpVar::new_witness(w.cs.clone(), || Ok(fs_wit.time))?,
                                FpVar::new_witness(w.cs.clone(), || Ok(fs_wit.addr))?,
                                fs_wit
                                    .vals
                                    .iter()
                                    .map(|v| FpVar::new_witness(w.cs.clone(), || Ok(v)))
                                    .collect::<Result<Vec<FpVar<F>>, _>>()?,
                                FpVar::new_witness(w.cs.clone(), || Ok(fs_wit.sr))?,
                            ),
                            Boolean::new_witness(w.cs.clone(), || Ok(true))?,
                        )
                    } else {
                        (
                            self.padding(w.cs.clone())?,
                            Boolean::new_witness(w.cs.clone(), || Ok(false))?,
                        )
                    };

                    // FS check
                    let next_running_fs = &w.running_fs * final_mem_elem.hash(&w.perm_chal)?;
                    w.running_fs = (on & &cond).select(&next_running_fs, &w.running_fs)?;

                    if priv_op {
                        let (initial_mem_elem, cond) = if s < is_vec.len() {
                            let is_wit = is_vec[s].clone();
                            (
                                MemElemWires::new(
                                    FpVar::new_witness(w.cs.clone(), || Ok(is_wit.time))?,
                                    FpVar::new_witness(w.cs.clone(), || Ok(is_wit.addr))?,
                                    is_wit
                                        .vals
                                        .iter()
                                        .map(|v| FpVar::new_witness(w.cs.clone(), || Ok(v)))
                                        .collect::<Result<Vec<FpVar<F>>, _>>()?,
                                    FpVar::new_witness(w.cs.clone(), || Ok(is_wit.sr))?,
                                ),
                                Boolean::new_witness(w.cs.clone(), || Ok(true))?,
                            )
                        } else {
                            (
                                self.padding(w.cs.clone())?,
                                Boolean::new_witness(w.cs.clone(), || Ok(false))?,
                            )
                        };

                        // initial_mem_elem.time.enforce_equal(&FpVar::zero())?;
                        eez_pack.push(initial_mem_elem.time.clone());

                        // IS check
                        let next_running_is =
                            &w.running_is * initial_mem_elem.hash(&w.perm_chal)?;
                        w.running_is = (on & &cond).select(&next_running_is, &w.running_is)?;

                        // a = a' = i
                        // initial_mem_elem.addr.enforce_equal(&final_mem_elem.addr)?;
                        ee_addr_pack_l.push(initial_mem_elem.addr.clone());
                        ee_addr_pack_r.push(final_mem_elem.addr.clone());

                        let not_padding = final_mem_elem.addr.is_neq(&FpVar::zero())?;
                        final_mem_elem
                            .addr
                            .conditional_enforce_equal(&w.running_priv_i, &(&not_padding & on))?;

                        // i += 1
                        w.running_priv_i = (on & &not_padding)
                            .select(&(&w.running_priv_i + F::one()), &w.running_priv_i)?;

                        if on.value()? {
                            self.priv_s += 1;
                        }
                        w.is_ops.push(initial_mem_elem);
                    } else {
                        // a = a' = i
                        let not_padding = final_mem_elem.addr.is_neq(&FpVar::zero())?;
                        final_mem_elem
                            .addr
                            .conditional_enforce_equal(&w.running_pub_i, &(&not_padding & on))?;

                        // i += 1
                        w.running_pub_i = (on & &not_padding)
                            .select(&(&w.running_pub_i + F::one()), &w.running_pub_i)?;

                        if on.value()? {
                            self.pub_s += 1;
                        }
                    }

                    // TODO enforce domain

                    s += 1;
                    w.fs_ops.push(final_mem_elem);
                }
            }

            // packed
            chunk_ee_zero(&eez_pack, self.time_bit_limit)?;

            chunk_ee(&ee_addr_pack_l, &ee_addr_pack_r, self.addr_bit_limit)?;
        }

        // final check
        let last_check = Boolean::new_witness(w.cs.clone(), || Ok(last_round))? & on;
        let union = &(&w.running_is * &w.running_ws * &w.pub_is_hash)
            .is_eq(&(&w.running_fs * &w.running_rs))?;
        union.conditional_enforce_equal(&Boolean::TRUE, &last_check)?;

        w.running_is = last_check.select(&FpVar::zero(), &w.running_is)?;
        w.running_rs = last_check.select(&FpVar::zero(), &w.running_rs)?;
        w.running_ws = last_check.select(&FpVar::zero(), &w.running_ws)?;
        w.running_fs = last_check.select(&FpVar::zero(), &w.running_fs)?;
        w.last_check = Some(last_check);

        Ok(())
    }

    pub fn ivcify(&mut self, w: &RunningMemWires<F>) -> Result<(), SynthesisError> {
        assert!(w.scan_called);

        // [is, rs, ws, stk, fs]
        for o in &w.is_ops {
            o.ivcify(w.cs.clone())?;
        }
        for o in &w.rs_ops {
            o.ivcify(w.cs.clone())?;
        }
        for o in &w.ws_ops {
            o.ivcify(w.cs.clone())?;
        }
        for o in &w.fs_ops {
            o.ivcify(w.cs.clone())?;
        }

        /*println!("INIT");
        for mo in &w.is_ops {
            mo.print_vals();
        }
        println!("RS");
        for mo in &w.rs_ops {
            mo.print_vals();
        }
        println!("WS");
        for mo in &w.ws_ops {
            mo.print_vals();
        }
          println!("FINAL");
          for mo in &w.fs_ops {
              mo.print_vals();
          }*/

        // perm chal
        for c in &w.perm_chal[0..2] {
            let (pc_in, pc_out) = FpVar::new_input_output_pair(
                w.cs.clone(),
                || Ok(c.value().unwrap()),
                || Ok(c.value().unwrap()),
            )
            .unwrap();
            pc_in.enforce_equal(c).unwrap();
            pc_out.enforce_equal(c).unwrap();
        }

        let (pub_is_hash_in, pub_is_hash_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.pub_is_hash.value().unwrap()),
            || Ok(w.pub_is_hash.value().unwrap()),
        )
        .unwrap();
        pub_is_hash_in.enforce_equal(&w.pub_is_hash).unwrap();
        pub_is_hash_out.enforce_equal(&w.pub_is_hash).unwrap();

        if w.last_check.is_some() {
            // last
            let val = w.last_check.as_ref().unwrap().value().unwrap();
            let (_, last_out) =
                Boolean::new_input_output_pair(w.cs.clone(), || Ok(val), || Ok(val)).unwrap();
            // don't need in
            last_out
                .enforce_equal(w.last_check.as_ref().unwrap())
                .unwrap();
        }

        let (running_is_in, running_is_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.prev_running_is.value().unwrap()),
            || Ok(w.running_is.value().unwrap()),
        )
        .unwrap();
        running_is_in.enforce_equal(&w.prev_running_is).unwrap();
        running_is_out.enforce_equal(&w.running_is).unwrap();

        let (running_rs_in, running_rs_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.prev_running_rs.value().unwrap()),
            || Ok(w.running_rs.value().unwrap()),
        )
        .unwrap();
        running_rs_in.enforce_equal(&w.prev_running_rs).unwrap();
        running_rs_out.enforce_equal(&w.running_rs).unwrap();

        let (running_ws_in, running_ws_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.prev_running_ws.value().unwrap()),
            || Ok(w.running_ws.value().unwrap()),
        )
        .unwrap();
        running_ws_in.enforce_equal(&w.prev_running_ws).unwrap();
        running_ws_out.enforce_equal(&w.running_ws).unwrap();

        let (running_fs_in, running_fs_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.prev_running_fs.value().unwrap()),
            || Ok(w.running_fs.value().unwrap()),
        )
        .unwrap();
        running_fs_in.enforce_equal(&w.prev_running_fs).unwrap();
        running_fs_out.enforce_equal(&w.running_fs).unwrap();

        // i
        let (running_priv_i_in, running_priv_i_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.prev_running_priv_i.value().unwrap()),
            || Ok(w.running_priv_i.value().unwrap()),
        )
        .unwrap();
        running_priv_i_in
            .enforce_equal(&w.prev_running_priv_i)
            .unwrap();
        running_priv_i_out.enforce_equal(&w.running_priv_i).unwrap();

        let (running_pub_i_in, running_pub_i_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.prev_running_pub_i.value().unwrap()),
            || Ok(w.running_pub_i.value().unwrap()),
        )
        .unwrap();
        running_pub_i_in
            .enforce_equal(&w.prev_running_pub_i)
            .unwrap();
        running_pub_i_out.enforce_equal(&w.running_pub_i).unwrap();

        // ts m1
        let (ts_in, ts_out) = FpVar::new_input_output_pair(
            w.cs.clone(),
            || Ok(w.prev_ts_m1.value().unwrap()),
            || Ok(w.ts_m1.value().unwrap()),
        )
        .unwrap();
        ts_in.enforce_equal(&w.prev_ts_m1).unwrap();
        ts_out.enforce_equal(&w.ts_m1).unwrap();

        // stacks
        for (prev_sp, sp) in w.prev_stack_ptrs.iter().zip(w.stack_ptrs.iter()) {
            let (sp_in, sp_out) = FpVar::new_input_output_pair(
                w.cs.clone(),
                || Ok(prev_sp.value().unwrap()),
                || Ok(sp.value().unwrap()),
            )
            .unwrap();

            sp_in.enforce_equal(prev_sp).unwrap();
            sp_out.enforce_equal(sp).unwrap();
        }

        self.running_priv_i = w.running_priv_i.value().unwrap();
        self.running_pub_i = w.running_pub_i.value().unwrap();
        self.running_is = w.running_is.value().unwrap();
        self.running_rs = w.running_rs.value().unwrap();
        self.running_ws = w.running_ws.value().unwrap();
        self.running_fs = w.running_fs.value().unwrap();
        self.stack_ptrs = w.stack_ptrs.iter().map(|f| f.value().unwrap()).collect();
        Ok(())
    }
}

// deterministic
pub fn sample_challenges(ic_cmts: &[N2], ro_consts: ROConstants<E1>) -> [N1; 2] {
    let mut hasher = <E1 as Engine>::RO::new(ro_consts);
    for c in ic_cmts {
        hasher.absorb(*c);
    }

    [
        scalar_as_base::<E2>(hasher.squeeze(250)),
        scalar_as_base::<E2>(hasher.squeeze(250)),
    ] // num hash bits from nova
}

pub trait Extractable<F: ArkPrimeField> {
    fn extract(&mut self, extract_to: &mut MemBuilder<F>);
}

impl<F: ArkPrimeField> Extractable<F> for MemBuilder<F> {
    fn extract(&mut self, extract_to: &mut MemBuilder<F>) {
        let mut priv_fs: Vec<MemElem<F>> = self.priv_fs.clone().into_values().collect();
        let mut pub_fs: Vec<MemElem<F>> = self.pub_fs.clone().into_values().collect();

        priv_fs.sort_by(|a, b| a.addr.partial_cmp(&b.addr).unwrap());
        pub_fs.sort_by(|a, b| a.addr.partial_cmp(&b.addr).unwrap());

        for fs in vec![priv_fs, pub_fs] {
            for MemElem {
                time,
                addr,
                vals,
                sr,
            } in fs
            {
                let usr = ark_to_u64(&sr) as usize;
                let tag = self
                    .mem_spaces
                    .iter()
                    .find_map(|(&k, ty)| (ty.tag() == usr).then_some(k))
                    .unwrap();

                extract_to.init_with_time(
                    ark_to_u64(&time) as usize,
                    ark_to_u64(&addr) as usize,
                    vals,
                    tag,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::bellpepper::*;
    use crate::memory::nebula::*;
    use ark_relations::gr1cs::{ConstraintSystem, OptimizationGoal};
    use nova_snark::{
        nova::{CompressedSNARK, PublicParams, RandomLayer, RecursiveSNARK},
        traits::{snark::default_ck_hint, Engine},
    };

    type A = ark_bn254::Fr;

    fn make_full_mem_circ(
        i: usize,
        rm: &mut RunningMem<A>,
        do_rw_ops: fn(usize, &mut RunningMem<A>, &mut RunningMemWires<A>),
        last_fold: bool,
    ) -> FCircuit<N1> {
        let cs = ConstraintSystem::<A>::new_ref();
        cs.set_optimization_goal(OptimizationGoal::Constraints);

        let mut running_mem_wires = rm.begin_new_circuit(cs.clone()).unwrap();

        do_rw_ops(i, rm, &mut running_mem_wires);

        let res = rm.scan(&Boolean::TRUE, &mut running_mem_wires, last_fold);
        assert!(res.is_ok());

        let res = rm.ivcify(&running_mem_wires);
        assert!(res.is_ok());

        FCircuit::new(cs, None)
    }

    fn run_ram_nova(
        num_iters: usize,
        heap_batch_sizes: Vec<(usize, usize)>,
        stk_batch_sizes: Vec<(usize, usize, usize)>,
        mem_builder: MemBuilder<A>,
        do_rw_ops: fn(usize, &mut RunningMem<A>, &mut RunningMemWires<A>),
    ) {
        type EE1 = nova_snark::provider::hyperkzg::EvaluationEngine<E1>;
        type EE2 = nova_snark::provider::ipa_pc::EvaluationEngine<E2>;
        type S1 = nova_snark::spartan::snark::RelaxedR1CSSNARK<E1, EE1>;
        type S2 = nova_snark::spartan::snark::RelaxedR1CSSNARK<E2, EE2>;

        let ro_consts = ROConstants::<E1>::default();

        for sep_final in vec![true, false] {
            let (blinds, ram_hints, ram_batch_sizes, mut rm) = mem_builder.clone().new_running_mem(
                ro_consts.clone(),
                heap_batch_sizes.clone(),
                stk_batch_sizes.clone(),
                sep_final,
                "./ppot_0080_20.ptau",
            );

            let verifier_rm = rm.get_dummy();

            // nova
            let mut circuit_primary = make_full_mem_circ(0, &mut rm, do_rw_ops, num_iters == 1);

            let z0_primary_full = circuit_primary.get_zi();

            let z0_primary = z0_primary_full[ram_batch_sizes.iter().sum()..].to_vec();

            // produce public parameters
            let pp = PublicParams::<E1, E2, FCircuit<<E1 as Engine>::Scalar>>::setup(
                &mut circuit_primary,
                &*default_ck_hint(),
                &*default_ck_hint(),
                ram_batch_sizes.clone(),
                Some("./ppot_0080_20.ptau"),
            )
            .unwrap();

            // produce a recursive SNARK
            let mut recursive_snark =
                RecursiveSNARK::<E1, E2, FCircuit<<E1 as Engine>::Scalar>>::new(
                    &pp,
                    &mut circuit_primary,
                    &z0_primary,
                    Some(blinds[0].clone()),
                    ram_hints[0].clone(),
                    ram_batch_sizes.clone(),
                )
                .unwrap();

            for i in 0..num_iters {
                println!("==============================================");
                let res = recursive_snark.prove_step(
                    &pp,
                    &mut circuit_primary,
                    Some(blinds[i].clone()),
                    ram_hints[i].clone(),
                    ram_batch_sizes.clone(),
                );
                assert!(res.is_ok());
                res.unwrap();

                // verify the recursive SNARK
                let res = recursive_snark.verify(&pp, i + 1, &z0_primary);
                assert!(res.is_ok());

                if i < num_iters - 1 {
                    circuit_primary =
                        make_full_mem_circ(i + 1, &mut rm, do_rw_ops, i == num_iters - 2);
                }
            }

            // produce the prover and verifier keys for compressed snark
            let (pk, vk) = CompressedSNARK::<_, _, _, S1, S2>::setup(&pp).unwrap();

            // produce a compressed SNARK
            let random_layer: RandomLayer<E1, E2> =
                CompressedSNARK::<_, _, _, S1, S2>::sample_random_layer(&pp).unwrap();
            let res =
                CompressedSNARK::<_, _, _, S1, S2>::prove(&pp, &pk, &recursive_snark, random_layer);
            assert!(res.is_ok());
            let compressed_snark = res.unwrap();

            // verify the compressed SNARK
            let res = compressed_snark.verify(&vk, num_iters, &z0_primary);
            assert!(res.is_ok());

            // check final cmt outputs
            let (zn, ci) = res.unwrap();

            verifier_rm.verifier_checks(&zn, &ci, ro_consts.clone());
        }
    }

    #[test]
    fn two_stacks() {
        let mut mb = MemBuilder::new(vec![MemType::Stack(0, 2), MemType::Stack(1, 3)]);

        mb.push(1, vec![A::from(1), A::from(2), A::from(40)]);
        mb.push(0, vec![A::from(5), A::from(6)]);

        assert_eq!(mb.pop(1), vec![A::from(1), A::from(2), A::from(40)]);
        assert_eq!(mb.pop(0), vec![A::from(5), A::from(6)]);

        mb.push(1, vec![A::from(7), A::from(8), A::from(41)]);
        mb.push(0, vec![A::from(9), A::from(10)]);

        assert_eq!(mb.pop(1), vec![A::from(7), A::from(8), A::from(41)]);
        assert_eq!(mb.pop(0), vec![A::from(9), A::from(10)]);

        // 2 iters, [push push pop pop] each time // 2,3
        run_ram_nova(2, vec![], vec![(0, 1, 1), (1, 1, 1)], mb, two_stacks_circ);
    }

    fn two_stacks_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (push_vals_1, push_vals_2) = if i == 0 {
            (vec![1, 2, 40], vec![5, 6])
        } else if i == 1 {
            (vec![7, 8, 41], vec![9, 10])
        } else {
            panic!()
        };

        let res = rm.push(
            1,
            push_vals_1
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.push(
            0,
            push_vals_2
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.pop(1, rmw);
        assert!(res.is_ok());

        let res = rm.pop(0, rmw);
        assert!(res.is_ok());
    }

    #[test]
    fn stack_ends_empty() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2), MemType::Stack(0, 2)]);
        // ram
        mb.init(4, vec![A::from(16), A::from(17)], 9);

        mb.push(0, vec![A::from(1), A::from(2)]);
        mb.push(0, vec![A::from(3), A::from(4)]);
        assert_eq!(mb.pop(0), vec![A::from(3), A::from(4)]);
        assert_eq!(mb.pop(0), vec![A::from(1), A::from(2)]);

        mb.push(0, vec![A::from(5), A::from(6)]);
        mb.push(0, vec![A::from(7), A::from(8)]);
        assert_eq!(mb.pop(0), vec![A::from(7), A::from(8)]);
        assert_eq!(mb.pop(0), vec![A::from(5), A::from(6)]);

        run_ram_nova(2, vec![(9, 0)], vec![(0, 2, 2)], mb, stack_ends_empty_circ);
    }

    fn stack_ends_empty_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (push_vals_1, push_vals_2) = if i == 0 {
            (vec![1, 2], vec![3, 4])
        } else if i == 1 {
            (vec![5, 6], vec![7, 8])
        } else {
            panic!()
        };

        let res = rm.push(
            0,
            push_vals_1
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.push(
            0,
            push_vals_2
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.pop(0, rmw);
        assert!(res.is_ok());

        let res = rm.pop(0, rmw);
        assert!(res.is_ok());
    }

    #[test]
    fn stack_uneve_pop() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2), MemType::Stack(0, 2)]);
        // stack doesn't need to be init
        // ram
        mb.init(1, vec![A::from(16), A::from(17)], 9);

        mb.push(0, vec![A::from(1), A::from(2)]);
        assert_eq!(mb.cond_pop(true, 0), vec![A::from(1), A::from(2)]);
        assert_eq!(mb.cond_pop(false, 0), vec![A::from(0), A::from(0)]);

        mb.push(0, vec![A::from(7), A::from(8)]);
        assert_eq!(mb.cond_pop(false, 0), vec![A::from(0), A::from(0)]);
        assert_eq!(mb.cond_pop(true, 0), vec![A::from(7), A::from(8)]);

        run_ram_nova(2, vec![(9, 0)], vec![(0, 1, 2)], mb, stack_uneve_pop_circ);
    }

    fn stack_uneve_pop_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (push_vals, pop_cond_1, pop_cond_2) = if i == 0 {
            (vec![1, 2], true, false)
        } else if i == 1 {
            (vec![7, 8], false, true)
        } else {
            panic!()
        };

        let res = rm.push(
            0,
            push_vals
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.conditional_pop(
            &Boolean::new_witness(rmw.cs.clone(), || Ok(pop_cond_1)).unwrap(),
            0,
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.conditional_pop(
            &Boolean::new_witness(rmw.cs.clone(), || Ok(pop_cond_2)).unwrap(),
            0,
            rmw,
        );
        assert!(res.is_ok());
    }

    #[test]
    fn stack_uneven() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2), MemType::Stack(0, 2)]);
        // stack doesn't need to be init
        // ram
        mb.init(1, vec![A::from(16), A::from(17)], 9);

        mb.cond_push(true, 0, vec![A::from(1), A::from(2)]);
        mb.cond_push(false, 0, vec![A::from(3), A::from(4)]);
        assert_eq!(mb.pop(0), vec![A::from(1), A::from(2)]);

        mb.cond_push(false, 0, vec![A::from(5), A::from(6)]);
        mb.cond_push(true, 0, vec![A::from(7), A::from(8)]);
        assert_eq!(mb.pop(0), vec![A::from(7), A::from(8)]);

        run_ram_nova(2, vec![(9, 0)], vec![(0, 2, 1)], mb, stack_uneven_circ);
    }

    fn stack_uneven_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (push_vals_1, push_vals_2, push_cond_1, push_cond_2) = if i == 0 {
            (vec![1, 2], vec![3, 4], true, false)
        } else if i == 1 {
            (vec![5, 6], vec![7, 8], false, true)
        } else {
            panic!()
        };

        let res = rm.conditional_push(
            &Boolean::new_witness(rmw.cs.clone(), || Ok(push_cond_1)).unwrap(),
            0,
            push_vals_1
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.conditional_push(
            &Boolean::new_witness(rmw.cs.clone(), || Ok(push_cond_2)).unwrap(),
            0,
            push_vals_2
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.pop(0, rmw);
        assert!(res.is_ok());
    }

    #[test]
    fn stack_basic() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2), MemType::Stack(0, 2)]);
        // stack doesn't need to be init
        // ram
        mb.init(1, vec![A::from(16), A::from(17)], 9);

        mb.push(0, vec![A::from(1), A::from(2)]);
        mb.push(0, vec![A::from(3), A::from(4)]);
        assert_eq!(mb.pop(0), vec![A::from(3), A::from(4)]);
        assert_eq!(mb.pop(0), vec![A::from(1), A::from(2)]);

        mb.push(0, vec![A::from(5), A::from(6)]);
        mb.push(0, vec![A::from(7), A::from(8)]);
        assert_eq!(mb.pop(0), vec![A::from(7), A::from(8)]);
        assert_eq!(mb.pop(0), vec![A::from(5), A::from(6)]);

        run_ram_nova(2, vec![(9, 0)], vec![(0, 2, 2)], mb, stack_basic_circ);
    }

    fn stack_basic_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (push_vals_1, push_vals_2) = if i == 0 {
            (vec![1, 2], vec![3, 4])
        } else if i == 1 {
            (vec![5, 6], vec![7, 8])
        } else {
            panic!()
        };

        let res = rm.push(
            0,
            push_vals_1
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.push(
            0,
            push_vals_2
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.pop(0, rmw);
        assert!(res.is_ok());

        let res = rm.pop(0, rmw);
        assert!(res.is_ok());
    }

    #[test]
    fn mem_cond_simple() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2)]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(3, vec![A::from(14), A::from(15)], 9);
        mb.init(4, vec![A::from(16), A::from(17)], 9);

        assert_eq!(vec![A::from(10), A::from(11)], mb.cond_read(true, 1, 9)); // vec![A::from(2), A::from(9)], MemType::priv_ram(0));
        assert_eq!(vec![A::from(10), A::from(11)], mb.cond_read(true, 1, 9)); //vec![A::from(2), A::from(9)], MemType::priv_ram(0));

        run_ram_nova(2, vec![(9, 1)], vec![], mb, mem_cond_simple_circ);
    }

    fn mem_cond_simple_circ(_i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (cond_value, read_addr) = (true, 1);

        let cond = Boolean::new_witness(rmw.cs.clone(), || Ok(cond_value)).unwrap();

        let res = rm.conditional_read(
            &cond,
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr as u64))).unwrap(),
            9,
            rmw,
        );
        assert!(res.is_ok());
    }

    #[test]
    fn mem_conditional() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2)]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(3, vec![A::from(14), A::from(15)], 9);
        mb.init(4, vec![A::from(16), A::from(17)], 9);

        assert_eq!(mb.cond_read(true, 1, 9), vec![A::from(10), A::from(11)]);
        mb.cond_write(true, 2, vec![A::from(18), A::from(19)], 9);

        mb.cond_read(false, 0, 9);
        mb.cond_write(false, 0, vec![A::from(18), A::from(19)], 9);

        assert_eq!(mb.cond_read(true, 3, 9), vec![A::from(14), A::from(15)]);
        mb.cond_write(true, 4, vec![A::from(20), A::from(21)], 9);

        run_ram_nova(3, vec![(9, 2)], vec![], mb, mem_conditional_circ);
    }

    fn mem_conditional_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (cond_value, read_addr, write_addr, write_vals) = if i == 0 {
            (true, 1, 2, vec![18, 19])
        } else if i == 1 {
            (false, 0, 0, vec![18, 19]) //(false, 1, 2, vec![18, 19])
        } else if i == 2 {
            (true, 3, 4, vec![20, 21])
        } else {
            panic!()
        };

        let cond = Boolean::new_witness(rmw.cs.clone(), || Ok(cond_value)).unwrap();

        let res = rm.conditional_read(
            &cond,
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr as u64))).unwrap(),
            9,
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.conditional_write(
            &cond,
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(write_addr))).unwrap(),
            write_vals
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            9,
            rmw,
        );
        assert!(res.is_ok());
    }

    #[test]
    fn mem_extra_init() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2), MemType::pub_ram(13, 2)]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(3, vec![A::from(14), A::from(15)], 9);
        mb.init(4, vec![A::from(16), A::from(17)], 9);
        mb.init(500, vec![A::from(30), A::from(40)], 13);

        assert_eq!(mb.read(1, 9), vec![A::from(10), A::from(11)]);
        mb.write(2, vec![A::from(18), A::from(19)], 9);

        assert_eq!(mb.read(3, 9), vec![A::from(14), A::from(15)]);
        mb.write(4, vec![A::from(20), A::from(21)], 9);

        run_ram_nova(2, vec![(9, 2), (13, 0)], vec![], mb, mem_basic_circ);
    }

    #[test]
    fn mem_pub_rom() {
        let mut mb = MemBuilder::new(vec![MemType::priv_rom(9, 2), MemType::pub_rom(13, 1)]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(3, vec![A::from(14)], 13);
        mb.init(4, vec![A::from(16)], 13);

        assert_eq!(mb.read(3, 13), vec![A::from(14)]);
        assert_eq!(mb.read(1, 9), vec![A::from(10), A::from(11)]);

        assert_eq!(mb.read(4, 13), vec![A::from(16)]);
        assert_eq!(mb.read(2, 9), vec![A::from(12), A::from(13)]);

        run_ram_nova(2, vec![(9, 1), (13, 1)], vec![], mb, mem_pub_rom_circ);
    }

    fn mem_pub_rom_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (read_addr_1, read_addr_2) = if i == 0 {
            (3, 1)
        } else if i == 1 {
            (4, 2)
        } else {
            panic!()
        };

        let res = rm.read(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr_1 as u64))).unwrap(),
            13,
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.read(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr_2 as u64))).unwrap(),
            9,
            rmw,
        );
        assert!(res.is_ok());
    }

    #[test]
    fn mem_pub_priv_addrs() {
        let mut mb = MemBuilder::new(vec![
            MemType::priv_rom(9, 2),
            MemType::priv_ram(8, 1),
            MemType::pub_rom(13, 1),
        ]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(1, vec![A::from(14)], 13);
        mb.init(2, vec![A::from(16)], 13);
        mb.init(3, vec![A::from(4)], 8);

        assert_eq!(mb.read(1, 13), vec![A::from(14)]);
        assert_eq!(mb.read(1, 9), vec![A::from(10), A::from(11)]);

        mb.write(3, vec![A::from(44)], 8);

        assert_eq!(mb.read(2, 13), vec![A::from(16)]);
        assert_eq!(mb.read(2, 9), vec![A::from(12), A::from(13)]);

        mb.write(3, vec![A::from(44)], 8);

        run_ram_nova(2, vec![(9, 1), (13, 1), (8, 1)], vec![], mb, mem_addr_circ);
    }

    fn mem_addr_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (read_addr_1, read_addr_2) = if i == 0 {
            (1, 1)
        } else if i == 1 {
            (2, 2)
        } else {
            panic!()
        };

        let res = rm.read(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr_1 as u64))).unwrap(),
            13,
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.read(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr_2 as u64))).unwrap(),
            9,
            rmw,
        );

        assert!(res.is_ok());

        let write_vals = vec![44];
        let res = rm.write(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(3))).unwrap(),
            write_vals
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            8,
            rmw,
        );

        assert!(res.is_ok());
    }

    #[test]
    fn mem_basic() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2)]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(3, vec![A::from(14), A::from(15)], 9);
        mb.init(4, vec![A::from(16), A::from(17)], 9);

        assert_eq!(mb.read(1, 9), vec![A::from(10), A::from(11)]);
        mb.write(2, vec![A::from(18), A::from(19)], 9);

        assert_eq!(mb.read(3, 9), vec![A::from(14), A::from(15)]);
        mb.write(4, vec![A::from(20), A::from(21)], 9);

        run_ram_nova(2, vec![(9, 2)], vec![], mb, mem_basic_circ);
    }

    fn mem_basic_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (read_addr, write_addr, write_vals) = if i == 0 {
            (1, 2, vec![18, 19])
        } else if i == 1 {
            (3, 4, vec![20, 21])
        } else {
            panic!()
        };

        let res = rm.read(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr as u64))).unwrap(),
            9,
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.write(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(write_addr))).unwrap(),
            write_vals
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            9,
            rmw,
        );
        assert!(res.is_ok());
    }

    #[test]
    #[should_panic]
    fn mem_wrong_len() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2)]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(3, vec![A::from(14), A::from(15)], 9);
        mb.init(4, vec![A::from(16), A::from(17)], 9);

        assert_eq!(mb.read(1, 9), vec![A::from(10), A::from(11)]);
        mb.write(2, vec![A::from(18), A::from(19), A::from(4)], 9);

        assert_eq!(mb.read(3, 9), vec![A::from(14), A::from(15)]);
        mb.write(4, vec![A::from(20), A::from(21)], 9);

        run_ram_nova(2, vec![(9, 2)], vec![], mb, mem_wrong_len_circ);
    }

    fn mem_wrong_len_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (read_addr, write_addr, write_vals) = if i == 0 {
            (1, 2, vec![18, 19, 4])
        } else if i == 1 {
            (3, 4, vec![20, 21])
        } else {
            panic!()
        };

        let res = rm.read(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(read_addr as u64))).unwrap(),
            9,
            rmw,
        );
        assert!(res.is_ok());

        let res = rm.write(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(write_addr))).unwrap(),
            write_vals
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            9,
            rmw,
        );
        assert!(res.is_ok());
    }

    #[test]
    fn mem_bigger_init() {
        let mut mb = MemBuilder::new(vec![MemType::priv_ram(9, 2)]);
        mb.init(1, vec![A::from(10), A::from(11)], 9);
        mb.init(2, vec![A::from(12), A::from(13)], 9);
        mb.init(3, vec![A::from(14), A::from(15)], 9);
        mb.init(4, vec![A::from(16), A::from(17)], 9);

        mb.write(1, vec![A::from(18), A::from(19)], 9);
        mb.write(2, vec![A::from(20), A::from(21)], 9);

        run_ram_nova(2, vec![(9, 1)], vec![], mb, mem_bigger_init_circ);
    }

    fn mem_bigger_init_circ(i: usize, rm: &mut RunningMem<A>, rmw: &mut RunningMemWires<A>) {
        let (write_addr, write_vals) = if i == 0 {
            (1, vec![18, 19])
        } else if i == 1 {
            (2, vec![20, 21])
        } else {
            panic!()
        };

        let res = rm.write(
            &FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(write_addr))).unwrap(),
            write_vals
                .iter()
                .map(|v| FpVar::new_witness(rmw.cs.clone(), || Ok(A::from(*v as u64))).unwrap())
                .collect(),
            9,
            rmw,
        );
        assert!(res.is_ok());
    }
}
