import ProverX64V3Clmul.Runtime.Witness.Joint.States.LayerTwo
import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.JobBytes

/-!
# What the jobs of `prove_layer` need of the linked file holds with two threads

At the states of `LayerTwo.lean`, one lemma each: `img_free`, `idx_zero`, `vt_wrap`, `cell_wrap`. `layer_job_two`: all four at a call of `prove_layer` that meets its entry.
-/

namespace ProverAsm.Witness.LayerTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakValues ProverAsm.Witness.ImageWindows
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.KeccakGkr.Prove (Used)
open ProverX64V3Clmul.KeccakGkr.Rows
open ProverX64V3Clmul.KeccakGkr.ProveLayer (partK)

variable [Kraken.Labels] [End] {G C : Label → Nat}

omit [End] in
/-- **No byte that the linked file fixes is one that the pool or its threads use.** -/
theorem img_free (hF : HostFacts G C) (hT : ThreadFacts C) {σ : RtState} {d : DataMem} {h : Nat} (g : Good C σ d h) {q : BitVec 64} (hq : InRegions proveImageAll.fixed q) : ¬Used (XG C) (scW C).lines d q := fun hu ↦ by
  obtain ⟨r, hr, hin⟩ := hq
  have hlow := (fixed_off hF hr hin).1
  have hW : ¬(XG C).W (scW C).lines d q := fun h ↦ g.writes q h r hr hin
  have stat : ∀ s ∈ proveImageAll.statics, ¬InRange (addrOf s.1) s.2 q := (fixed_off hF hr hin).2
  have hst : ∀ (l : Label) (n m : Nat), (l, m) ∈ proveImageAll.statics → n ≤ m → ¬InRange (addrOf l) n q := fun l n m hm hn hx ↦ stat (l, m) hm (Nat.lt_of_lt_of_le hx hn)
  have block : ∀ {i : Nat}, i < 2 → ∀ {l : Label × Nat}, l ∈ warmLocals → ¬InRange (tbE i + addrOf l.1) l.2 q := fun hi _ hl h ↦ by
    have := local_block hT hi hl h
    omega
  have hc : ¬InRange (XG C).cell 8 q := fun h ↦ by
    have h : InRange (tbP + addrOf workerIdDtpoffLabel) 8 q := h
    rw [tb_eq] at h
    exact block (i := 0) (by decide) worker_mem h
  rcases hu with h | ((h | h | h) | h | h) | ⟨i, hi, h⟩ | ⟨i, hi, ⟨hT', h1, h2, h3⟩ | h⟩ | ⟨hT', h⟩
  · exact hW h
  · exact hst topologyLabel _ 24 (by decide +kernel) (by decide) h
  · exact hst poolLabel _ 16 (by decide +kernel) (by decide) h
  · exact hst globalPanicCountLabel _ 8 (by decide +kernel) (by decide) h
  · exact hW (.inr (.inl h))
  · exact hc h
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT] at h
    exact block hi scratch_mem h
  · have hr := (g.there.ready.1.2.2.2.2.2.2.1 hT').2.2.2 i h1 hi
    rw [hr.2.2.1 h2] at h3
    exact hW (.inl ⟨hT', .inr (.inl (.inl ⟨i, h1, hi, .inl (by rw [← g.disp.thr]; exact h3)⟩))⟩)
  · exact block hi worker_mem h
  · exact hW (.inl ⟨hT', .inr (.inl h)⟩)

/-- **The offset word of `WORKER_ID`'s `tls_index` is `0`.** -/
theorem idx_zero (hF : HostFacts G C) {d : DataMem} (hd : ∀ q : BitVec 64, q.toNat < 0x5000000 → d.get? q = (dT G C esM).get? q) : ProverAsm.Runtime.WordAt d (addrOf workerIdTlsIndexLabel + 8#64) 8 0 := by
  have hl : workerIdTlsIndexLabel ∈ proveImageAll.tls := by decide +kernel
  have h := (index_at hF data_mle hl).2.2
  have e := part_at hF (tls_label hl) (o := 8) (n := 8) (by decide)
  refine h.of_agree fun i hi ↦ hd _ ?_
  have h1 := e.1
  have h2 : (addrOf workerIdTlsIndexLabel + 8#64).toNat = idxAddr proveLabels workerIdTlsIndexLabel + 8 := h1
  have := e.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h2]
  omega

omit [End] in
/-- **A vtable does not wrap around.** -/
theorem vt_wrap (hF : HostFacts G C) : NoWrap (addrOf partK.vt) 48 := by
  have h := part_at hF (l := partK.vt) (by decide +kernel) (o := 0) (n := 48) (by decide)
  have e : (addrOf partK.vt).toNat = idxAddr proveLabels partK.vt + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  have := h.2
  unfold NoWrap
  omega

omit [End] in
/-- **`WORKER_ID`'s cell does not wrap around.** -/
theorem cell_wrap (hT : ThreadFacts C) : NoWrap cellW 8 := by
  have h := local_block hT (i := 0) (by decide) worker_mem (q := cellW) (by rw [← tb_eq]; unfold InRange; simp)
  unfold NoWrap
  omega

/-- **The entry of `prove_layer` with what its jobs need of the linked file**, with two threads. -/
theorem layer_job_two {S B : Nat} (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) {inputs : Array KeccakState} (h1 : 1 ≤ inputs.size) (h2 : inputs.size ≤ 512) {col : Array K}
    (hcol : ProverAsm.Model.KeccakGkr.Witness.WrittenBy 5 inputs col) {n : Nat} (hn : n < keccakDepth) {cl : KeccakClaim} (hp : cl.point.length = 6) (hw : cl.weights.length = 1600) (hmu : cl.mu.length = 16) :
    ∃ (a : LayerArgs) (m : MachineData), a.X.T = 2 ∧ LayerEntry (wrt B) S tbP cellW (C scratchDtpoffLabel) a n m ∧ (∀ q, InRegions proveImageAll.fixed q → ¬Used a.X a.lines m.dmem q) ∧
      ProverAsm.Runtime.WordAt m.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0 ∧ NoWrap (addrOf partK.vt) 48 ∧ NoWrap a.X.cell 8 := by
  obtain ⟨a, m, e1, -, -, -, h, ⟨e2, e3⟩, ⟨_, g⟩, hd⟩ := layer_entry_good (B := B) hF hT hS h1 h2 hcol hn hp hw hmu
  refine ⟨a, m, e1, h, fun q hq ↦ ?_, idx_zero hF hd, vt_wrap hF, ?_⟩
  · rw [e2, e3]
    exact img_free hF hT g hq
  · rw [e2]
    exact cell_wrap hT

#guard_axioms layer_job_two

end ProverAsm.Witness.LayerTwo
