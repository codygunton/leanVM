//! The entry point that proves one node of an aggregation tree. The witness streams it pushes, and their order, are
//! transcribed in Lean as `formal/Spec/Guest/Prover.lean`'s `honestPushes`, and its checks, their order and errors, and
//! the claims it publishes as `formal/Spec/Aggregate.lean`'s `assemble`: a change here lands there too.

use super::cells::{count, symbol};
use super::child::gen_verify;
use super::coverage::{Coverage, plan_coverage};
use super::deferred::{DeferredBytecodeClaim, aggregate_deferred_claims, bytecode_sums};
use super::error::AggregateError;
use super::guest::{fiat_shamir_iv_scalars, unified_guest};
#[cfg(test)]
use super::hints::{FORGE, REFUSAL};
use super::hints::{Hints, SubHints, lean_sphincs_hints, lean_xmss_hints};
use super::proof::{AggregateProof, is_sorted};
use super::statement::{CLAIM_CELLS, lean_sphincs_claim_cells, lean_xmss_claim_cells, list_split, statement_digest};
use super::{AggregateClaims, MAX_LOG_INV_RATE, MAX_RECURSIONS, MIN_LOG_INV_RATE, OutputClaims};
use fiat_shamir_prover::merkle::hash_to_scalars;
use isa::{Prover, Stats};
use lean_da::CELLS_PER_ROW;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::{from_scalar, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use std::mem::{replace, take};
use std::sync::{Mutex, PoisonError};

/// Aggregate leanXMSS and leanSPHINCS signatures, blobs and the claims of child proofs, on the prover `P`, also
/// returning the prover's statistics (what the CLI's benchmarks report).
///
/// - `children`: at most [`MAX_RECURSIONS`], each with its claims.
/// - `raw_lean_xmss`, `raw_lean_sphincs`: `(public_key, message, signature)`, in any order.
/// - `blobs`: the encoded blobs, if any ([`lean_da::BlobMatrix`]).
/// - `output`: which covered claims the proof attests.
/// - `log_inv_rate`: the code rate's log, in [`MIN_LOG_INV_RATE`]..=[`MAX_LOG_INV_RATE`];
///   higher gives smaller proof size but slower proving time.
///
/// Calls run one at a time: a second waits for the first, as does an [`aggregate_after`] once its child is proven. Of
/// several signatures on one claim, the first in the given
/// order is the one used, valid or not.
///
/// # WARNING
/// - Children must be valid, checked with [`AggregateProof::verify`]: an invalid one can make proving fail.
/// - Call [`P::init`](Prover::init) once before the first.
pub fn aggregate<P: Prover>(
    children: &[(AggregateClaims, AggregateProof)],
    mut raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    mut raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof, Stats), AggregateError> {
    let _proving = PROVING.lock().unwrap_or_else(PoisonError::into_inner);
    let claims: Vec<&AggregateClaims> = children.iter().map(|(claims, _)| claims).collect();
    let request = Request::check(
        &claims,
        &mut raw_lean_xmss,
        &mut raw_lean_sphincs,
        blobs,
        output,
        log_inv_rate,
    )?;
    let replayed = replay::<P>(children)?;
    let (hints, defer) = request.hints::<P>(&claims, &raw_lean_xmss, &raw_lean_sphincs, blobs, Some(replayed))?;
    let defer = defer.expect("a replay's deferred claim");
    #[cfg(test)]
    let hints = {
        let mut hints = hints;
        if let Some(forge) = FORGE.with(|forge| forge.borrow_mut().take()) {
            forge(&mut hints);
        }
        hints
    };
    let public_input = statement_digest(&request.claims, &defer).map(|x| to_scalar(&x));
    let (proof, stats) = P::prove(unified_guest(), &hints.witness(), public_input, log_inv_rate).map_err(refused)?;
    Ok((request.claims, AggregateProof { defer, proof }, stats))
}

/// [`aggregate`] of one child that may still be proving, on another thread: `claims` are the child's, and `previous`
/// returns it with its proof. The guest runs as far as `claims` take it (the raw signatures, the blobs, the child's
/// claim lists) before it calls `previous`, so the node's run overlaps the child's proving. The proof is the one
/// [`aggregate`] makes of the child. The checks are [`aggregate`]'s, a raw signature's before the child's; a child
/// whose claims are not `claims` is [`AggregateError::InvalidInput`], and an error from `previous` is returned as is.
///
/// The work before `previous` returns may run beside the call proving the child; the rest waits as [`aggregate`] does.
pub fn aggregate_after<P: Prover>(
    claims: &AggregateClaims,
    previous: impl FnOnce() -> Result<(AggregateClaims, AggregateProof), AggregateError>,
    mut raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    mut raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof, Stats), AggregateError> {
    let children = [claims];
    let request = Request::check(
        &children,
        &mut raw_lean_xmss,
        &mut raw_lean_sphincs,
        blobs,
        output,
        log_inv_rate,
    )?;
    let (hints, _) = request.hints::<P>(&children, &raw_lean_xmss, &raw_lean_sphincs, blobs, None)?;
    drop((raw_lean_xmss, raw_lean_sphincs));
    // Taken once `previous` returns, which the call proving the child has then released.
    let mut proving = None;
    // The node's deferred claim, or why there is none, once the run asks for the child.
    let mut defer = None;
    let late = || {
        let previous = previous();
        proving = Some(PROVING.lock().unwrap_or_else(PoisonError::into_inner));
        let replayed = previous.and_then(|previous| {
            if previous.0 != *claims {
                return Err(AggregateError::InvalidInput(
                    "the child's claims are not the announced ones",
                ));
            }
            replay::<P>(std::slice::from_ref(&previous))?.into_hints::<P>()
        });
        match replayed {
            Ok((child_hints, node_defer)) => {
                let public_input = statement_digest(&request.claims, &node_defer).map(|x| to_scalar(&x));
                defer = Some(Ok(node_defer));
                Some((child_hints.witness(), public_input))
            }
            Err(error) => {
                defer = Some(Err(error));
                None
            }
        }
    };
    let proved = P::prove_late(unified_guest(), hints.witness(), late, log_inv_rate);
    drop(proving);
    if let Some(Err(error)) = defer {
        return Err(error);
    }
    let (proof, stats) = proved.map_err(refused)?;
    let defer = defer.and_then(Result::ok).expect("a proved run took the late advice");
    Ok((request.claims, AggregateProof { defer, proof }, stats))
}

/// Two proofs at once would share the pool and hold both proofs' memory.
static PROVING: Mutex<()> = Mutex::new(());

/// [`AggregateError::ProvingFailed`], for the prover's refusal, which a test reads back.
fn refused(error: String) -> AggregateError {
    tracing::debug!(%error, "proving failed");
    #[cfg(test)]
    REFUSAL.with(|refusal| *refusal.borrow_mut() = Some(error));
    AggregateError::ProvingFailed
}

/// A node's request, checked on the claim lists alone: the claims it publishes, the slot each raw signature and child
/// claim writes, and the slot its DA root comes from.
struct Request {
    claims: AggregateClaims,
    /// Its regions' `signers` are in `claims`.
    cover: Coverage,
    /// A child's slot, or `children.len()` for the node's own, its blobs' or none.
    da_pick: usize,
}

impl Request {
    /// The request's checks, on the children's claim lists alone, before any costly work. Sorts the raw signatures on
    /// their claims and drops repeats.
    fn check(
        children: &[&AggregateClaims],
        raw_lean_xmss: &mut Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
        raw_lean_sphincs: &mut Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
        blobs: Option<&lean_da::BlobMatrix>,
        output: OutputClaims,
        log_inv_rate: usize,
    ) -> Result<Self, AggregateError> {
        let declare = match output {
            OutputClaims::All => None,
            OutputClaims::Only(claims) => Some(claims),
        };
        // Proving checks the rate too, but only after the witness is built.
        if !(MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&log_inv_rate) {
            return Err(AggregateError::InvalidInput("log_inv_rate out of range"));
        }
        if children.len() > MAX_RECURSIONS {
            return Err(AggregateError::InvalidInput("more than MAX_RECURSIONS children"));
        }
        // The published root and the guest's slot for it.
        let own = children.len();
        let (da_pick, da_root) = match (blobs, declare.map(|claims| claims.da_commitment)) {
            (Some(matrix), declared) => {
                let root = Some(matrix.commitment());
                if declared.is_some_and(|declared| declared != root) {
                    return Err(AggregateError::InvalidInput("a node with blobs publishes their root"));
                }
                (own, root)
            }
            (None, None) => children
                .iter()
                .position(|claims| claims.da_commitment.is_some())
                .map_or((own, None), |i| (i, children[i].da_commitment)),
            (None, Some(None)) => (own, None),
            (None, Some(root)) => children
                .iter()
                .position(|claims| claims.da_commitment == root)
                .map(|i| (i, root))
                .ok_or(AggregateError::InvalidInput("the requested DA root is not a child's"))?,
        };
        // A root whose digest is zero is published from the node's own slot, which holds zeros without blobs, as
        // `formal/`'s `daPick` does.
        let da_pick = if verifier::da::digest(da_root) == [0; 32] {
            own
        } else {
            da_pick
        };

        if !children.iter().all(|claims| is_sorted(claims)) {
            return Err(AggregateError::InvalidChild);
        }
        if declare.is_some_and(|claims| !is_sorted(claims)) {
            return Err(AggregateError::InvalidInput(
                "the requested claim lists are not strictly sorted",
            ));
        }
        let raw_lean_xmss_claims = sorted_claims(raw_lean_xmss);
        let raw_lean_sphincs_claims = sorted_claims(raw_lean_sphincs);
        let mut cover = plan_coverage(&raw_lean_xmss_claims, &raw_lean_sphincs_claims, children, declare)?;
        if cover.lean_xmss.signers.is_empty() && cover.lean_sphincs.signers.is_empty() && da_root.is_none() {
            return Err(AggregateError::InvalidInput("nothing to publish"));
        }
        let claims = AggregateClaims {
            lean_xmss: take(&mut cover.lean_xmss.signers),
            lean_sphincs: take(&mut cover.lean_sphincs.signers),
            da_commitment: da_root,
        };
        Ok(Self { claims, cover, da_pick })
    }

    /// The guest's streams, and the node's deferred claim, from the children's `replayed` proofs. Without them, the
    /// streams the guest reads before its children's proofs: all but those [`Replayed::into_hints`] gives.
    fn hints<P: Prover>(
        &self,
        children: &[&AggregateClaims],
        raw_lean_xmss: &[(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)],
        raw_lean_sphincs: &[(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)],
        blobs: Option<&lean_da::BlobMatrix>,
        mut replayed: Option<Replayed>,
    ) -> Result<(Hints, Option<DeferredBytecodeClaim>), AggregateError> {
        let Self { claims, cover, da_pick } = self;
        let _span = tracing::info_span!("Build witness").entered();
        let mut hints = Hints::default();
        hints.push(
            "meta",
            vec![
                count(claims.lean_xmss.len()),
                count(cover.lean_xmss.dups.len()),
                count(raw_lean_xmss.len()),
                count(claims.lean_sphincs.len()),
                count(cover.lean_sphincs.dups.len()),
                count(raw_lean_sphincs.len()),
                count(children.len()),
                count(usize::from(blobs.is_some())),
            ],
        );
        hints.push("fiat_shamir_iv", fiat_shamir_iv_scalars().to_vec());
        // Both lists in the guest's order, leanXMSS first: each one's split, its declared claims, then its duplicates.
        let lists: [Vec<[F192; CLAIM_CELLS]>; 2] = [
            claims.lean_xmss.iter().map(lean_xmss_claim_cells).collect(),
            claims.lean_sphincs.iter().map(lean_sphincs_claim_cells).collect(),
        ];
        for cells in lists {
            if !cells.is_empty() {
                hints.push("signers_split", list_split(cells.len()));
            }
            for claim in cells {
                hints.push("claims", claim.to_vec());
            }
        }
        let dups = cover.lean_xmss.dups.iter().map(lean_xmss_claim_cells);
        for claim in dups.chain(cover.lean_sphincs.dups.iter().map(lean_sphincs_claim_cells)) {
            hints.push("dup_claims", claim.to_vec());
        }
        // Each slot is hinted as an offset into its scheme's region, which is how one range check keeps a scheme's
        // writers off the other's claims.
        let raw = [
            (
                "raw_index",
                &cover.lean_xmss.raw,
                P::map_collect(raw_lean_xmss.len(), |i| {
                    let (pk, message, sig) = &raw_lean_xmss[i];
                    lean_xmss_hints(pk, sig, message)
                }),
            ),
            (
                "sp_raw_index",
                &cover.lean_sphincs.raw,
                P::map_collect(raw_lean_sphincs.len(), |i| {
                    let (pk, message, sig) = &raw_lean_sphincs[i];
                    lean_sphincs_hints(pk, sig, message)
                }),
            ),
        ];
        for (name, offsets, signatures) in raw {
            for (&offset, signature) in offsets.iter().zip(signatures) {
                hints.push(name, vec![count(offset)]);
                hints.extend(signature?);
            }
        }

        for (i, claims) in children.iter().enumerate() {
            hints.push(
                "child_meta",
                vec![count(claims.lean_xmss.len()), count(claims.lean_sphincs.len())],
            );
            for offsets in [&cover.lean_xmss.children[i], &cover.lean_sphincs.children[i]] {
                if offsets.is_empty() {
                    continue;
                }
                hints.push("signers_split", list_split(offsets.len()));
                // Strictly increasing slots go as gaps (`child_claim_list_mono`).
                if offsets.is_sorted_by(|a, b| a < b) {
                    hints.push("child_mono", vec![count(1)]);
                    let mut next = 0;
                    for &offset in offsets {
                        hints.push("child_claim_gap", vec![count(offset - next)]);
                        next = offset + 1;
                    }
                } else {
                    hints.push("child_mono", vec![count(0)]);
                    for &offset in offsets {
                        hints.push("child_claim_index", vec![count(offset)]);
                    }
                }
            }
            if let Some(replayed) = &replayed {
                hints.push("child_defer", replayed.carried[i].to_words());
            }
            let child_da = verifier::da::digest(claims.da_commitment);
            hints.push("child_da", hash_to_scalars(&child_da).to_vec());
            if let Some(replayed) = &mut replayed {
                hints.extend(replace(&mut replayed.verified[i], Ok(Vec::new()))?);
            }
        }
        drop(_span);
        let defer = replayed.map(|replayed| replayed.batch::<P>(&mut hints));

        if let Some(matrix) = blobs {
            let commitment = matrix.commitment();
            hints.push(
                "da_challenge",
                vec![from_scalar(verifier::da::membership_challenge(&commitment))],
            );
            hints.push("da_n_blobs", vec![count(matrix.n_blobs())]);
            // Padding rows are constants the guest bakes, so only the real rows' symbols ride the stream, blob by blob.
            for i in 0..matrix.n_blobs() {
                for j in 0..CELLS_PER_ROW {
                    let cell = matrix.cell(i, j).expect("a cell of a blob below n_blobs");
                    hints.push("da_symbols", cell.iter().copied().map(symbol).collect());
                }
            }
        }
        hints.push("da_pick", vec![count(*da_pick)]);
        Ok((hints, defer))
    }
}

/// What a node's witness takes from its children's proofs.
struct Replayed {
    public_inputs: Vec<[F192; 2]>,
    /// Each child's carried claim and its sums.
    carried: Vec<DeferredBytecodeClaim>,
    carried_sums: Vec<Vec<F192>>,
    /// Each child's fresh claim, the one its verification raises, and its sums.
    fresh_points: Vec<Vec<F192>>,
    fresh_sums: Vec<Vec<F192>>,
    /// The hints that verify each child.
    verified: Vec<Result<SubHints, AggregateError>>,
}

/// Replay the children's proofs. Nothing here verifies a child (see `AGENTS.md`): the replay reads out of its proof the
/// summary `gen_verify` builds the guest's witness from, and fails only on a proof it cannot walk.
fn replay<P: Prover>(children: &[(AggregateClaims, AggregateProof)]) -> Result<Replayed, AggregateError> {
    let _span = tracing::info_span!("Replay children").entered();
    let carried_points: Vec<Vec<F192>> = children
        .iter()
        .map(|(_, proof)| proof.defer.bytecode_point.clone())
        .collect();
    let carried_sums = bytecode_sums::<P>(&carried_points);
    let carried: Vec<DeferredBytecodeClaim> = carried_points
        .into_iter()
        .zip(&carried_sums)
        .map(|(point, sums)| DeferredBytecodeClaim::from_sums(point, sums))
        .collect();
    // A child's carried value is recomputed from its point: a proof whose value bytes differ is invalid.
    if children
        .iter()
        .zip(&carried)
        .any(|((_, proof), defer)| proof.defer.bytecode_value != defer.bytecode_value)
    {
        return Err(AggregateError::InvalidChild);
    }
    let public_inputs: Vec<[F192; 2]> = children
        .iter()
        .zip(&carried)
        .map(|((claims, _), defer)| statement_digest(claims, defer))
        .collect();
    // One single-threaded replay per worker: nothing inside dispatches.
    let summaries = P::map_collect(children.len(), |i| {
        let pi = public_input_bytes(&public_inputs[i]);
        verifier::replay_unchecked(unified_guest().bytecode(), &pi, &children[i].1.proof)
    });
    let summaries: Vec<verifier::Summary> = summaries
        .into_iter()
        .collect::<Result<_, _>>()
        .map_err(|_| AggregateError::InvalidChild)?;
    let fresh_points: Vec<Vec<F192>> = summaries
        .iter()
        .map(|summary| summary.bytecode_point.iter().copied().map(from_scalar).collect())
        .collect();
    let fresh_sums = bytecode_sums::<P>(&fresh_points);
    let kbc = unified_guest().prog.len().trailing_zeros() as usize;
    // Each child's witness is its own, one child per worker: nothing inside dispatches.
    let verified = P::map_collect(children.len(), |i| gen_verify(kbc, &summaries[i]));
    Ok(Replayed {
        public_inputs,
        carried,
        carried_sums,
        fresh_points,
        fresh_sums,
        verified,
    })
}

impl Replayed {
    /// The streams [`Request::hints`] leaves out without a replay: each child's carried claim and the hints that verify
    /// it, then the batching's. Returns them with the node's deferred claim.
    fn into_hints<P: Prover>(mut self) -> Result<(Hints, DeferredBytecodeClaim), AggregateError> {
        let mut hints = Hints::default();
        for (carried, verified) in self.carried.iter().zip(take(&mut self.verified)) {
            hints.push("child_defer", carried.to_words());
            hints.extend(verified?);
        }
        let defer = self.batch::<P>(&mut hints);
        Ok((hints, defer))
    }

    /// Push the batching's hints, or a leaf's deferred value, and return the node's deferred claim.
    fn batch<P: Prover>(self, hints: &mut Hints) -> DeferredBytecodeClaim {
        if self.carried.is_empty() {
            let leaf = DeferredBytecodeClaim::leaf();
            hints.push("leaf_defer", vec![leaf.bytecode_value]);
            return leaf;
        }
        let _span = tracing::info_span!("Batch deferred claims").entered();
        // Each child's fresh claim, then its carried one: the batch's order.
        let fresh = (self.fresh_points.into_iter().zip(&self.fresh_sums))
            .map(|(point, sums)| DeferredBytecodeClaim::from_sums(point, sums));
        let claims: Vec<_> = fresh
            .zip(self.carried)
            .flat_map(|(fresh, carried)| [fresh, carried])
            .collect();
        let sums = (self.fresh_sums.into_iter().zip(self.carried_sums)).flat_map(|(fresh, carried)| [fresh, carried]);
        let (batch_hints, reduced) = aggregate_deferred_claims::<P>(&self.public_inputs, &claims, sums.collect());
        hints.extend(batch_hints);
        reduced
    }
}

/// Sort raw signatures on their claims and drop repeats: on the whole (pubkey, message) pair, so a signer may appear
/// once per message, and one claim needs one signature, whatever leaf index a leanXMSS one carries. Returns the claims.
fn sorted_claims<K: Ord + Copy, S, const M: usize>(raw: &mut Vec<(K, [u8; M], S)>) -> Vec<(K, [u8; M])> {
    raw.sort_by_key(|(pk, message, _)| (*pk, *message));
    raw.dedup_by_key(|(pk, message, _)| (*pk, *message));
    raw.iter().map(|(pk, message, _)| (*pk, *message)).collect()
}
