use ark_ff::{BigInteger256, PrimeField};
#[cfg(feature = "circuit")]
use ark_r1cs_std::{
    alloc::AllocVar, boolean::Boolean, eq::EqGadget, fields::fp::FpVar, fields::FieldVar,
};
#[cfg(feature = "circuit")]
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize, Valid};

#[cfg(feature = "circuit")]
use nova_snark::traits::Engine;
use std::collections::HashMap;
//use rustc_hash::FxHashMap;

pub trait ArkPrimeField:
    PrimeField<BigInt = BigInteger256> + CanonicalSerialize + CanonicalDeserialize + Valid
{
}
impl<P: PrimeField<BigInt = BigInteger256> + CanonicalSerialize + CanonicalDeserialize + Valid>
    ArkPrimeField for P
{
}

#[inline]
pub fn ark_to_u64<A: ArkPrimeField<BigInt = BigInteger256>>(ark_ff: &A) -> u64 {
    // ark F -> ark BigInt
    let b = ark_ff.into_bigint();

    let limbs: [u64; 4] = b.0;

    assert_eq!(limbs[1], 0);
    assert_eq!(limbs[2], 0);
    assert_eq!(limbs[3], 0);

    limbs[0]
}

pub fn logmn(mn: usize) -> usize {
    match mn {
        1 | 0 => 1,
        _ => (mn as f32).log2().ceil() as usize,
    }
}

pub fn new_hash_map<K, V>() -> HashMap<K, V> {
    HashMap::new() //FxHashMap::with_hasher(Default::default())
}

#[cfg(feature = "circuit")]
type ShiftPowers<F> = Vec<FpVar<F>>;

#[cfg(feature = "circuit")]
fn get_shift_powers<F: PrimeField>(bits: usize) -> ShiftPowers<F> {
    let mut shift_powers = vec![FpVar::one(); 254 / bits];
    let mut power = FpVar::constant(F::from(1u64 << bits));
    for p in &mut shift_powers[1..] {
        *p = power.clone();
        power.square_in_place().unwrap();
    }
    shift_powers
}

// from eli
#[cfg(feature = "circuit")]
pub fn chunk_cee<F: ArkPrimeField>(
    cond: &Boolean<F>,
    l_vals: &[FpVar<F>],
    r_vals: &[FpVar<F>],
    bits: usize,
) -> Result<(), SynthesisError> {
    let shift_powers = get_shift_powers::<F>(bits);
    assert_eq!(l_vals.len(), r_vals.len());
    for (l_chunk, r_chunk) in l_vals.chunks(254 / bits).zip(r_vals.chunks(254 / bits)) {
        let shift_powers = &shift_powers[..l_chunk.len()];
        let l_pack = FpVar::inner_product(l_chunk, shift_powers)?;
        let r_pack = FpVar::inner_product(r_chunk, shift_powers)?;
        l_pack.conditional_enforce_equal(&r_pack, cond)?;
    }

    Ok(())
}

#[cfg(feature = "circuit")]
pub fn chunk_ee<F: ArkPrimeField>(
    l_vals: &[FpVar<F>],
    r_vals: &[FpVar<F>],
    bits: usize,
) -> Result<(), SynthesisError> {
    chunk_cee(&Boolean::TRUE, l_vals, r_vals, bits)?;
    Ok(())
}

#[cfg(feature = "circuit")]
pub fn chunk_cee_zero<F: ArkPrimeField>(
    cond: &Boolean<F>,
    l_vals: &[FpVar<F>],
    bits: usize,
) -> Result<(), SynthesisError> {
    let shift_powers = get_shift_powers::<F>(bits);
    for l_chunk in l_vals.chunks(254 / bits) {
        let shift_powers = &shift_powers[..l_chunk.len()];
        let l_pack = FpVar::inner_product(l_chunk, shift_powers)?;
        l_pack.conditional_enforce_equal(&FpVar::zero(), cond)?;
    }
    Ok(())
}

#[cfg(feature = "circuit")]
pub fn chunk_ee_zero<F: ArkPrimeField>(
    l_vals: &[FpVar<F>],
    bits: usize,
) -> Result<(), SynthesisError> {
    chunk_cee_zero(&Boolean::TRUE, l_vals, bits)?;
    Ok(())
}

pub fn mle_eval<F: PrimeField>(table: &[F], x: &[F]) -> F {
    let chis = evals(x);
    assert_eq!(chis.len(), table.len());

    (0..chis.len())
        .map(|i| chis[i] * table[i])
        .reduce(|x, y| x + y)
        .unwrap()
}

fn evals<F: PrimeField>(x: &[F]) -> Vec<F> {
    let ell = x.len();
    let mut evals: Vec<F> = vec![F::zero(); (2_usize).pow(ell as u32)];
    let mut size = 1;
    evals[0] = F::one();

    for r in x.iter().rev() {
        let (evals_left, evals_right) = evals.split_at_mut(size);
        let (evals_right, _) = evals_right.split_at_mut(size);

        evals_left
            .iter_mut()
            .zip(evals_right.iter_mut())
            .for_each(|(x, y)| {
                *y = *x * r;
                *x -= &*y;
            });

        size *= 2;
    }
    evals
}

#[cfg(feature = "circuit")]
pub fn horners<F: PrimeField>(coeffs: &[FpVar<F>], x: &FpVar<F>) -> FpVar<F> {
    let num_c = coeffs.len();

    let mut horners = x * &coeffs[num_c - 1];

    for i in (1..(num_c - 1)).rev() {
        horners = x * (&coeffs[i] + horners);
    }

    // constant
    horners += &coeffs[0];

    horners
}

#[cfg(feature = "circuit")]
pub fn custom_ge<F: ArkPrimeField>(
    l: &FpVar<F>,
    g: &FpVar<F>,
    max_bits: usize,
    cs: ConstraintSystemRef<F>,
) -> Result<Boolean<F>, SynthesisError> {
    let max_val_fpv = FpVar::new_constant(cs.clone(), F::from(1u64 << max_bits))?;
    let (bits, _) = (l - g + max_val_fpv).to_bits_le_with_top_bits_zero(max_bits + 1)?;
    Ok(!bits.last().unwrap())
}
