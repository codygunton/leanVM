module

public import ProverAsm.Commit.X64.Keep.PubRun
public import ProverAsm.Commit.X64.Keep.PubFields
import ProverAsm.Heavy

/-!
# The sink's heap with the builder's blocks

A sink call needs the builder's blocks live in the runtime state of its segment. `SinkSees` says this only of the
blocks of the job's heap, and `merkleHeap` is the flags' block alone. `readHeap` is `merkleHeap` and, after it, the
builder's blocks: the nodes, the units' slices and each level's counters. They do not depend on memory, and their bytes
are the job's (`readJ`) already.

- `jobByte_append`, `composes_append`: constant blocks whose bytes are the job's change neither `JobByte` nor
  `SinkJob.Composes`.
- `readHeap_reads`, `readHeap_composes`: the heap reads only the job's bytes, and `readJobP` composes with it.
- `live_of_sees`: `SinkSees` with `readHeap` says that the builder's blocks are live.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The sink's heap**: the flags' block once allocated, and the builder's blocks. -/
abbrev readHeap (lanes : Nat) (m0 : MachineData) (pin : JPins) : DataMem → List (BitVec 64 × Nat) :=
  fun d ↦ merkleHeap (frameAt m0 1344) d ++ (pinRegions lanes m0 pin).tail

/-! ## Constant blocks of the job's bytes in a heap -/

section
variable {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {B : List (BitVec 64 × Nat)}

/-- Blocks whose bytes are the job's add no byte to `JobByte`. -/
theorem jobByte_append (hB : ∀ r ∈ B, ∀ q, InRange r.1 r.2 q → J q) :
    JobByte J (fun d ↦ H d ++ B) = JobByte J H := by
  funext d q
  refine propext ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rcases hq with hq | ⟨b, hb, hin⟩
    · exact Or.inl hq
    · rcases List.mem_append.mp hb with hb | hb
      · exact Or.inr ⟨b, hb, hin⟩
      · exact Or.inl (hB b hb q hin)
  · rcases hq with hq | ⟨b, hb, hin⟩
    · exact Or.inl hq
    · exact Or.inr ⟨b, List.mem_append_left _ hb, hin⟩

/-- **Constant blocks keep `SinkJob.Composes`**. A block that a call adds is not one of them, so the call's new heap is
the same. -/
theorem composes_append {j : SinkJob} (h : j.Composes J H) : j.Composes J (fun d ↦ H d ++ B) := by
  have hA : ∀ d q, HeapAt H d q → HeapAt (fun d ↦ H d ++ B) d q :=
    fun _ _ ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ hb, hin⟩
  have hG : ∀ d d', AgreeJH J (fun d ↦ H d ++ B) d d' → AgreeJH J H d d' :=
    fun d _ ha q hq ↦ ha q (hq.imp_right (hA d q))
  exact {
    refl := h.refl
    symm := h.symm
    writes := fun f xs d q hq ↦ h.writes f xs d q fun hq' ↦ hq (hq'.imp_right (hA _ q))
    heap := fun f xs d q hq ↦ by
      obtain ⟨b, hb, hin⟩ := hq
      rcases List.mem_append.mp hb with hb | hb
      · exact (h.heap f xs d q ⟨b, hb, hin⟩).imp_left (hA d q)
      · exact Or.inl ⟨b, List.mem_append_right _ hb, hin⟩
    mapped := h.mapped
    inv := fun d d' ha ↦ h.inv d d' (hG d d' ha)
    invSame := h.invSame
    notDone := fun d d' ha ↦ h.notDone d d' (hG d d' ha)
    notDoneSame := h.notDoneSame
    fits := fun d d' ha ↦ h.fits d d' (hG d d' ha)
    fitsSame := h.fitsSame
    pre := fun d d' ha ↦ h.pre d d' (hG d d' ha)
    preSame := h.preSame
    step := fun G F f xs m e m' hp hg hf h1 h2 ↦ by
      obtain ⟨d, hd, hs⟩ := h.step G F f xs m e m' hp
        (fun q hq ↦ ⟨(hg q hq).1, fun hb ↦ (hg q hq).2 (hA m q hb)⟩)
        (fun q hq ↦ ⟨(hf q hq).1, fun hb ↦ (hf q hq).2 (hA m' q hb)⟩) h1 h2
      refine ⟨d, hd, fun q hq ↦ hs q fun hq' ↦ hq ?_⟩
      rcases hq' with ⟨hGq, hn⟩ | hFq
      · refine Or.inl ⟨hGq, fun hN ↦ hn ?_⟩
        obtain ⟨b, hb, hb', hin⟩ := hN
        exact ⟨b, (List.mem_append.mp hb).resolve_right fun hc ↦ hb' (List.mem_append_right _ hc),
          fun hc ↦ hb' (List.mem_append_left _ hc), hin⟩
      · exact Or.inr hFq }

/-- **`SinkCallPre` for a heap gives it for a smaller one.** -/
theorem sinkCallPre_sub [Host] {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob}
    {H' : DataMem → List (BitVec 64 × Nat)} (hH : ∀ d, ∀ b ∈ H d, b ∈ H' d) {σ : RtState} {k first : Nat}
    {xs : List K} {m : MachineData} (hpre : Sink.SinkCallPre rt S sink j J H' σ k first xs m) :
    Sink.SinkCallPre rt S sink j J H σ k first xs m := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hfr,
    hHS⟩ := hpre
  exact ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, fun b hb ↦ hHl b (hH _ b hb), hoff, hrown,
    hrgot, hrJ, fun i hi b hb ↦ hrH i hi b (hH _ b hb), hfr, fun b hb ↦ hHS b (hH _ b hb)⟩

end

/-- The flags' block is one of `readHeap`'s. -/
theorem readHeap_sub {lanes : Nat} {m0 : MachineData} {pin : JPins} :
    ∀ d, ∀ b ∈ merkleHeap (frameAt m0 1344) d, b ∈ readHeap lanes m0 pin d :=
  fun _ _ hb ↦ List.mem_append_left _ hb

/-- **`SinkSees` with `readHeap` says that the builder's blocks are live** in the runtime state of the segment. -/
theorem live_of_sees [Kraken.Labels] {lanes : Nat} {m0 : MachineData} {pin : JPins} {rt : Runtime} {S : Nat}
    {j : SinkJob} {J : BitVec 64 → Prop} {xs : List K} {σ₀ : RtState} {m : MachineData} {d : DataMem}
    (hs : SinkSees rt S j J (readHeap lanes m0 pin) xs σ₀ m d) :
    ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live :=
  fun r hr ↦ hs.2.1 r (List.mem_append_right _ hr)

/-! ## The job with the read bytes -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- The bytes of the builder's blocks are the job's. -/
theorem readJ_region : ∀ r ∈ (pinRegions lanes m0 pin).tail, ∀ q, InRange r.1 r.2 q → readJ m0 lanes pin q :=
  fun _ hr _ hq ↦ readJ_of_keepJ (keepJ_region (List.mem_of_mem_tail hr) hq)

/-- **The job's bytes and heap are the same bytes for the two heaps.** -/
theorem jobByte_readHeap :
    JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) =
      JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) :=
  jobByte_append readJ_region

/-- **`readHeap` reads only the job's bytes and its own blocks.** -/
theorem readHeap_reads : HeapReads (readJ m0 lanes pin) (readHeap lanes m0 pin) := fun d d' hd ↦ by
  have h0 : HeapReads (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) := merkleHeap_reads fun _ h ↦ Or.inr h
  have e : merkleHeap (frameAt m0 1344) d = merkleHeap (frameAt m0 1344) d' := h0 d d' fun q hq ↦ hd q
    (hq.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ hb, hin⟩)
  exact congrArg (fun l ↦ l ++ (pinRegions lanes m0 pin).tail) e

/-- **`readJobP` composes with `readHeap`.** -/
theorem readHeap_composes (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    (readJobP cx σ0 T sc lanes m0 msg pin a).Composes (readJ m0 lanes pin) (readHeap lanes m0 pin) := by
  have hC : (readJobP cx σ0 T sc lanes m0 msg pin a).Composes (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) :=
    merkleP_composes (layout_of_pin h hS hps)
      (fun q hq => ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1) hfa _ _
  exact composes_append hC

end

end

#guard_axioms jobByte_append
#guard_axioms composes_append
#guard_axioms live_of_sees
#guard_axioms jobByte_readHeap
#guard_axioms readHeap_reads
#guard_axioms readHeap_composes

end ProverAsm.Commit.X64.Keep
