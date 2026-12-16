//! The claims the layers pass along (Annex C, `keccak:claims`): with `bit(y, j, i)` bit `j` of instance `i` of pack
//! `y`, in the state each segment's claim is on, a claim says
//!
//! ```text
//!     value = sum over segments m, packs y, positions j, instances i of
//!                 eq(point, (y, m)) * weights[j] * mu[i] * bit(y, j, i)
//! ```
//!
//! The weights are the verifier's (`crates/verifier`'s `keccak.rs`), computed in its field.

use primitives::field::F192;
use primitives::multilinear::eq_table;
use verifier::E;
use verifier::keccak::{self, PACK};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    /// The weight of each instance of a pack.
    pub mu: [F192; PACK],
    /// A pack index, then a segment index.
    pub point: Vec<F192>,
    /// The weight of each bit position.
    pub weights: Vec<F192>,
}

/// The first claim: on the outputs at the caller's `instance` point, with the caller's position `weights`, at a random
/// segment.
pub fn first_claim(instance: &[F192], segment: &[F192], weights: Vec<F192>) -> Claim {
    Claim {
        mu: eq_table(&instance[..4]).try_into().expect("four low variables"),
        point: [&instance[4..], segment].concat(),
        weights,
    }
}

/// The instance weights of a claim made at the polynomial point `s`.
pub fn instance_weights(s: F192) -> [F192; PACK] {
    keccak::instance_weights(s.into()).map(F192::from)
}

/// The position weights of the claim a layer leaves, whose bit-position sumcheck ended at `local`.
pub fn next_weights(local: &[F192], beta: F192) -> Vec<F192> {
    let local: Vec<E> = local.iter().copied().map(E::from).collect();
    keccak::next_weights(&local, beta.into())
        .into_iter()
        .map(F192::from)
        .collect()
}
