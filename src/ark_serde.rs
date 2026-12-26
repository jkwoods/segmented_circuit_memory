use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use serde::{de::Error as _, ser::Error as _, Deserialize, Deserializer, Serialize, Serializer};
use serde_with::{DeserializeAs, SerializeAs};

/// Adapter for serde_with: #[serde_as(as = "VecDeque<(Vec<ArkF>, _)>")] etc.
pub struct ArkF;

impl<F: CanonicalSerialize> SerializeAs<F> for ArkF {
    fn serialize_as<S: Serializer>(f: &F, s: S) -> Result<S::Ok, S::Error> {
        serialize(f, s)
    }
}

impl<'de, F: CanonicalDeserialize> DeserializeAs<'de, F> for ArkF {
    fn deserialize_as<D: Deserializer<'de>>(d: D) -> Result<F, D::Error> {
        deserialize(d)
    }
}
/// For a single field element: #[serde(with = "segmented_circuit_memory::ark_serde")]
pub fn serialize<F: CanonicalSerialize, S: Serializer>(f: &F, s: S) -> Result<S::Ok, S::Error> {
    let mut b = Vec::new();
    f.serialize_compressed(&mut b).map_err(S::Error::custom)?;
    b.serialize(s)
}

pub fn deserialize<'de, F: CanonicalDeserialize, D: Deserializer<'de>>(
    d: D,
) -> Result<F, D::Error> {
    let b = Vec::<u8>::deserialize(d)?;
    F::deserialize_compressed(&b[..]).map_err(D::Error::custom)
}

/// For Vec<F>: #[serde(with = "segmented_circuit_memory::ark_serde::vec")]
pub mod vec {
    use super::*;

    pub fn serialize<F: CanonicalSerialize, S: Serializer>(
        v: &Vec<F>,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        let bs: Result<Vec<Vec<u8>>, _> = v
            .iter()
            .map(|f| {
                let mut b = Vec::new();
                f.serialize_compressed(&mut b).map(|_| b)
            })
            .collect();
        bs.map_err(S::Error::custom)?.serialize(s)
    }

    pub fn deserialize<'de, F: CanonicalDeserialize, D: Deserializer<'de>>(
        d: D,
    ) -> Result<Vec<F>, D::Error> {
        Vec::<Vec<u8>>::deserialize(d)?
            .iter()
            .map(|b| F::deserialize_compressed(&b[..]).map_err(D::Error::custom))
            .collect()
    }
}
