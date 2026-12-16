//! The claims the layers pass along, and what forming the next one takes.
//!
//! A [`Claim`] is a weighted sum of the bits of one state per segment. With `bit(y, j, i)` the
//! bit at position `j` of instance `i` of pack `y`, the claimed value is
//!
//! ```text
//!     sum over segments, packs y, positions j, instances i of
//!         eq(point, (y, segment)) * weights[j] * mu[i] * bit(y, j, i)
//! ```
//!
//! One layer turns a claim on the states after a round into a claim on the states before it.
//! The instance weights are the verifier's (`crates/verifier`'s `keccak.rs`), computed in its field.

use primitives::field::F192;
use primitives::multilinear::eq_table;
use verifier::keccak::{self, BITS, PACK, along, linear_transpose};

use crate::witness::Shape;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub value: F192,
    /// The weight of each instance of a pack.
    pub mu: [F192; PACK],
    /// A pack index, then a segment index.
    pub point: Vec<F192>,
    /// The weight of each bit position.
    pub weights: Vec<F192>,
}

/// The instance weights of a claim made at the polynomial point `s`.
pub fn mu_at(s: F192) -> [F192; PACK] {
    keccak::instance_weights(s.into()).map(F192::from)
}

/// The position weights of the claim a layer leaves, whose bit-position sumcheck ended at
/// `local`: the verifier's `next_weights`, on this crate's products, which every layer runs.
///
/// The layer ends with `t[k] = sum_j eq[j] * T[j + k]` for `k` in `0..3`, which `beta` batches
/// into one weighted sum of `T`, then moved through the linear map.
pub fn next_weights(local: &[F192], beta: F192) -> Vec<F192> {
    let eq = eq_table(local);
    let mut out = vec![F192::ZERO; BITS];
    for j in 0..BITS {
        out[j] += eq[j];
        out[along(j, 1)] += beta * eq[j];
        out[along(j, 2)] += beta.square() * eq[j];
    }
    linear_transpose(&out)
}

/// The claim the layers start from, once its challenges are drawn, valued at zero: the caller's position `weights`.
pub fn first_claim(shape: Shape, r_low: &[F192], point: Vec<F192>, weights: Vec<F192>) -> Claim {
    assert_eq!(point.len(), shape.y_vars());
    assert_eq!(weights.len(), BITS);
    Claim {
        value: F192::ZERO,
        mu: eq_table(r_low).try_into().expect("four low variables"),
        point,
        weights,
    }
}

#[cfg(test)]
mod tests {
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use verifier::E;
    use verifier::keccak::LOCAL_BITS;

    use super::*;

    #[test]
    fn next_weights_are_the_verifiers() {
        // Fixture state: a random end point of the bit-position sumcheck and a random `beta`.
        // The expected weights are the verifier's, from the same coefficients.
        let mut rng = StdRng::seed_from_u64(3);
        for _ in 0..4 {
            let local: Vec<F192> = (0..LOCAL_BITS).map(|_| rng.random()).collect();
            let beta: F192 = rng.random();
            let verifier_local: Vec<E> = local.iter().copied().map(E::from).collect();
            let expected: Vec<F192> = keccak::next_weights(&verifier_local, beta.into())
                .into_iter()
                .map(F192::from)
                .collect();
            // Every one of the 1600 position weights agrees.
            assert_eq!(next_weights(&local, beta), expected);
        }
    }
}
