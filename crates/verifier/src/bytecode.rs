//! The program a proof is about, prepared once so that verifying many proofs of it hashes its bytecode once.

use crate::field::{E, K};
use crate::hash::{Digest, Keccak256};
use crate::layout::*;
use crate::multilinear::eq_kernel;
use crate::{VerifierError, require};

/// The stacked bytecode multilinear, prepared to be evaluated, and the Fiat-Shamir IV it gives every transcript.
///
/// The multilinear is fixed while the points vary, so its values on the hypercube are grouped once (`blocks`).
#[derive(Clone, Debug)]
pub struct Bytecode {
    len: usize,
    pub(crate) fiat_shamir_iv: Digest,
    /// The values cut into blocks of `2^BLOCK_LOG` consecutive ones: a block's index is the high coordinates, a
    /// position within it the low ones.
    blocks: Vec<Block>,
    /// Every block's listed values in turn: each distinct nonzero value but the block's complement, with where its
    /// positions end in `positions`. Zeros are left out, unless the block has a complement and zeros, which are then
    /// listed as the value 0.
    values: Vec<(K, usize)>,
    /// The positions of every listed value in turn.
    positions: Vec<u16>,
}

/// One block: where its values end in `values`, and its complement.
#[derive(Clone, Copy, Debug)]
struct Block {
    values_end: usize,
    /// The value whose positions are not listed, 0 if none. A block's eq weights sum to one, so its weight is one plus
    /// every listed value's: the field has characteristic two. A value takes it when it has more positions than the
    /// block has zeros.
    complement: K,
}

/// How many low coordinates one block of [`Bytecode::evaluate`] spans: their eq table stays in cache.
const BLOCK_LOG: usize = 14;
const _: () = assert!(BLOCK_LOG <= u16::BITS as usize, "a position within a block is a u16");

/// How many words of the bytecode one piece of the IV preimage holds: the preimage is hashed without being held whole.
const IV_CHUNK_WORDS: usize = 512;

impl Bytecode {
    /// The Fiat-Shamir IV every transcript of this program starts from.
    pub fn fiat_shamir_iv(&self) -> [u8; 32] {
        self.fiat_shamir_iv.0
    }

    /// From the multilinear's values on the hypercube, LSB-first: what `isa::Program::stacked_bytecode` returns.
    /// Rejects a bytecode that is not the encoding of a program (`is_valid_encoding_of_a_leanisa_program`).
    pub fn new(stacked_bytecode: &[u64]) -> Result<Self, VerifierError> {
        require(
            is_valid_encoding_of_a_leanisa_program(stacked_bytecode),
            VerifierError::BytecodeShape,
        )?;
        let fiat_shamir_iv = {
            let mut hasher = Keccak256::default();
            hasher.update(TAG);
            let mut bytes = [0u8; 8 * IV_CHUNK_WORDS];
            for words in stacked_bytecode.chunks(IV_CHUNK_WORDS) {
                for (bytes, word) in bytes.as_chunks_mut().0.iter_mut().zip(words) {
                    *bytes = word.to_le_bytes();
                }
                hasher.update(&bytes[..8 * words.len()]);
            }
            hasher.finalize()
        };
        let mut blocks = Vec::with_capacity(stacked_bytecode.len().div_ceil(1 << BLOCK_LOG));
        let (mut values, mut positions) = (Vec::new(), Vec::new());
        // Reused by every block: its nonzero values with their positions, and its zeros' positions as the value 0.
        let (mut members, mut zeros) = (Vec::with_capacity(1 << BLOCK_LOG), Vec::new());
        for block in stacked_bytecode.chunks(1 << BLOCK_LOG) {
            members.clear();
            let nonzero = block.iter().enumerate().filter(|&(_, &word)| word != 0);
            members.extend(nonzero.map(|(position, &word)| (word, position as u16)));
            // A run per distinct value, values and positions ascending. Fewest positions first: the sum over a value's
            // positions then runs one length many times over, so its loop exit is predicted.
            members.sort_unstable();
            let mut runs: Vec<&[(u64, u16)]> = members.chunk_by(|a, b| a.0 == b.0).collect();
            runs.sort_by_key(|run| run.len());
            let n_zeros = block.len() - members.len();
            let mut complement = K(0);
            if let Some(run) = runs.pop_if(|run| run.len() > n_zeros) {
                complement = K(run[0].0);
                if n_zeros > 0 {
                    zeros.clear();
                    let at = block.iter().enumerate().filter(|&(_, &word)| word == 0);
                    zeros.extend(at.map(|(position, _)| (0, position as u16)));
                    runs.insert(runs.partition_point(|run| run.len() < n_zeros), &zeros);
                }
            }
            for run in runs {
                positions.extend(run.iter().map(|&(_, position)| position));
                values.push((K(run[0].0), positions.len()));
            }
            blocks.push(Block {
                values_end: values.len(),
                complement,
            });
        }
        Ok(Self {
            len: stacked_bytecode.len(),
            fiat_shamir_iv,
            blocks,
            values,
            positions,
        })
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The multilinear at an LSB-first `point`, equal to `multilinear_eval` of its values.
    ///
    /// The low coordinates' eq table weighs the values of a block, and the high coordinates' weighs the blocks. Within
    /// a block, the weights of a value's positions are summed before it multiplies them, once per distinct value, and
    /// the complement's weight is one plus every listed sum.
    pub fn evaluate(&self, point: &[E]) -> Result<E, VerifierError> {
        require(
            point.len() < 64 && self.len == 1 << point.len(),
            VerifierError::MultilinearSize,
        )?;
        let (low, high) = point.split_at(point.len().min(BLOCK_LOG));
        let (low_weights, high_weights) = (eq_kernel(low), eq_kernel(high));
        let (mut values_start, mut positions_start) = (0, 0);
        let mut total = E::ZERO;
        for (block, &block_weight) in self.blocks.iter().zip(&high_weights) {
            let (mut listed, mut complement_weight) = (E::ZERO, E::ONE);
            for &(word, positions_end) in &self.values[values_start..block.values_end] {
                let at = &self.positions[positions_start..positions_end];
                let weight = at.iter().map(|&i| low_weights[i as usize]).sum::<E>();
                listed += weight * word;
                complement_weight += weight;
                positions_start = positions_end;
            }
            values_start = block.values_end;
            total += block_weight * (listed + complement_weight * block.complement);
        }
        Ok(total)
    }
}

fn is_valid_encoding_of_a_leanisa_program(stacked_bytecode: &[u64]) -> bool {
    let n = stacked_bytecode.len() >> BUS_BITS;
    let instruction = |pc: usize| {
        let slot = |s: usize| stacked_bytecode[s * n + pc];
        let zero_from = |first: usize| (first..1 << BUS_BITS).all(|s| slot(s) == 0);
        (0..3).all(|s| slot(s) == 0)
            && match (0..N_TABLES).find(|&op| slot(3) == 1 << op) {
                Some(OP_DEREF) => matches!((slot(7), slot(8)), (0, 0) | (1, 0) | (0, 1)) && zero_from(9),
                Some(OP_KECCAK) => {
                    keccak_flags_are_valid(slot(KECCAK_BYTECODE_FLAG_SLOT)) && zero_from(KECCAK_BYTECODE_FLAG_SLOT + 1)
                }
                Some(OP_SET) => zero_from(8),
                Some(_) => zero_from(7),
                None => false,
            }
    };
    n.is_power_of_two()
        && stacked_bytecode.len() == n << BUS_BITS
        && n <= 1 << MAX_LOG_BYTECODE
        && (0..n).all(instruction)
}

/// The bytecode slot of a `KECCAK`'s flag word: after the opcode and the ten offsets.
pub const KECCAK_BYTECODE_FLAG_SLOT: usize = 14;

/// A `KECCAK`'s flag operand, bit `k` its flag `k` (`g = x`): no bit from `KECCAK_FLAGS` on; exactly one write mode,
/// the state, its first two cells or a placed write; the odd output layout only for the state; the value slots read
/// on an even row.
pub fn keccak_flags_are_valid(word: u64) -> bool {
    let flag = |k: usize| word >> k & 1 == 1;
    let modes = (word >> KECCAK_FLAG_PLACE).count_ones()
        + u32::from(flag(KECCAK_FLAG_STATE))
        + u32::from(flag(KECCAK_FLAG_TWO));
    word >> KECCAK_FLAGS == 0
        && modes == 1
        && !(flag(KECCAK_FLAG_OUT_ODD) && !flag(KECCAK_FLAG_STATE))
        && !(flag(KECCAK_FLAG_VAL) && flag(KECCAK_FLAG_IN_ODD))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::xorshift;
    use crate::hash::keccak_hash;
    use crate::layout::OP_XOR;
    use crate::multilinear::multilinear_eval;

    #[test]
    fn evaluate_matches_the_fold() {
        // Programs of XORs, half their operands one word and the rest two others or random: distinct words, repeated
        // ones, zero slots, zero blocks (slots 7 to 15), blocks whose most frequent word is complemented with zeros
        // (slots 4 to 7 at `BLOCK_LOG + 2`) and without (one slot per block at `BLOCK_LOG + BUS_BITS`), and points on
        // both sides of the block split.
        let mut next = xorshift(0x9E37_79B9_7F4A_7C15);
        let frequent = [next(), next(), next()];
        for variables in [BUS_BITS, BUS_BITS + 3, BLOCK_LOG, BLOCK_LOG + 2, BLOCK_LOG + BUS_BITS] {
            let n = 1 << (variables - BUS_BITS);
            let mut stacked_bytecode = vec![0u64; 1 << variables];
            stacked_bytecode[3 * n..4 * n].fill(1 << OP_XOR);
            stacked_bytecode[4 * n..7 * n].fill_with(|| match next() % 8 {
                0..4 => frequent[0],
                4..6 => frequent[1],
                6 => frequent[2],
                _ => next(),
            });
            let point: Vec<E> = (0..variables).map(|_| E::new(next(), next(), next())).collect();
            let words: Vec<K> = stacked_bytecode.iter().map(|&word| K(word)).collect();
            let bytecode = Bytecode::new(&stacked_bytecode).expect("a program");
            assert_eq!(bytecode.evaluate(&point), multilinear_eval(&words, &point));
            // The IV hashed in pieces, over one piece and over many, is the hash of the whole preimage.
            let preimage: Vec<u8> = TAG
                .iter()
                .copied()
                .chain(stacked_bytecode.iter().flat_map(|w| w.to_le_bytes()))
                .collect();
            assert_eq!(bytecode.fiat_shamir_iv, keccak_hash(&preimage));
        }
    }
}
