module

public import ProverX64V3Clmul.KeccakGkr.Prove.CallAt
public import ProverX64V3Clmul.KeccakGkr.Prove.TailPre
import ProverAsm.Heavy

/-!
# The pool at the calls of `prove_layer` and `open`

`RunT.poolReady`: at a state of the run the pool is ready for the next dispatch, with one thread too. With two threads or more the run keeps it
(`RunT.there`). With one thread the entry's facts of addresses and the published words are enough.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (PoolReady)

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

/-- **The statics that a dispatch reads** (`TOPOLOGY`, `POOL`, the panic count) are as at the entry. -/
theorem RunT.static_eq (h : RunT c lines bl sp pf pv σ m) (he : Entry c) {q : BitVec 64} (hq : ProverX64V3Clmul.Runtime.Statics q) :
    m.dmem.get? q = c.m0.dmem.get? q ∧ (c.m0.dmem.get? q).isSome := by
  have hs : c.X.Shared c.lines c.m0.dmem q := ProverX64V3Clmul.Mle.FillTab.Disp.shared_iff.mpr (.inl (.inr (.inr (.inl (.inl hq)))))
  have hW : ¬c.X.W c.lines c.m0.dmem q := fun hw ↦ (he.disp.apart q hw).1 hq
  have hm := he.disp.mapped q hs
  refine ⟨h.get_eq (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ he.objX q (.inl hx) hs) hm, hm⟩
  · rcases hx with hx | hx | hx | hx
    · exact (he.disp.own q hs).1 hx
    · exact not_isNone_of_isSome hm hx
    · exact hW (.inr (.inr hx))
    · exact (proofB_ps hx).elim (fun h' ↦ he.objX q (.inr (.inr (.inl h'))) hs) fun h' ↦ he.objX q (.inr (.inr (.inr h'))) hs
  · rcases hx with hx | hx | hx
    · exact he.stackX q hx hs
    · exact he.objX q (.inr (.inr (.inl hx))) hs
    · exact hW hx

/-- **The pool is ready at a state of the run**, from the entry's. -/
theorem RunT.poolReady (h : RunT c lines bl sp pf pv σ m) (he : Entry c) (hR : PoolReady c.σ c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, c.lines⟩ c.m0.dmem) :
    PoolReady σ c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩ m.dmem := by
  by_cases hT : 2 ≤ c.X.T
  · exact (h.there he hT).ready
  obtain ⟨⟨-, -, -, -, hcell, hnw, -, hst, hnp⟩, hgot, -, -, -⟩ := hR
  have P := h.disp.pub
  have hst' : NativeRustcX64.Mapped m.dmem (addrOf poolLabel) poolStaticBytes := fun i hi ↦ by
    obtain ⟨e, hm⟩ := h.static_eq he (q := addrOf poolLabel + BitVec.ofNat 64 i) (.inr (.inl (ProverX64V3Clmul.BitFold.inRange_of_lt _ hi)))
    rw [e]; exact hm
  have hnp' : NoPanic m.dmem := WordAt.of_agree hnp fun i hi ↦
    (h.static_eq he (q := addrOf globalPanicCountLabel + BitVec.ofNat 64 i) (.inr (.inr (ProverX64V3Clmul.BitFold.inRange_of_lt _ hi)))).1
  exact ⟨⟨P.topo, fun h ↦ absurd h hT, h.disp.w0E ▸ P.cellW, h.disp.tls, hcell, hnw, fun h ↦ absurd h hT, hst', hnp'⟩, hgot, fun h ↦ absurd h hT,
    fun h ↦ absurd h hT, fun i h0 hi ↦ absurd (show 2 ≤ c.X.T by omega) hT⟩

end

#guard_axioms RunT.poolReady

end ProverX64V3Clmul.KeccakGkr.Prove
