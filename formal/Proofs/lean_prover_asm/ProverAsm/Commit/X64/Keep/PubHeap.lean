module

public import ProverAsm.Commit.X64.Keep.FirstData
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
- `readHeap_wrIn`: the field `wrIn` of `SinkCodeSteps` for `merkleHeap` gives it for `readHeap`. A byte of the job's
  `Fresh` is in none of the builder's blocks.
- `readPRep_readHeap`, `pubDataFieldsH`: the representation is the same for the two heaps, and so are the fields `init`,
  `reads` and `final`.
- `first_dataP`: the sink's data clauses for `readJobP` and `readHeap` at `transform`'s first call. `HeapPre` is one of
  them: each block is live, off the stack and off the runtime's state.
- `live_of_sees`: `SinkSees` with `readHeap` says that the builder's blocks are live.
- `claim_swap_readH`: `claim_swap_readP` for `readHeap`, without its premise on the live blocks.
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

/-- **`SinkCallAt` for a heap gives it for a smaller one.** -/
theorem sinkCallAt_sub [Kraken.Labels] {rt : Runtime} {S : Nat} {sink : Sink}
    {H' : DataMem → List (BitVec 64 × Nat)} (hH : ∀ d, ∀ b ∈ H d, b ∈ H' d) {σ : RtState} {first : Nat} {xs : List K}
    {m : MachineData} (hc : SinkCallAt rt S sink J H' σ first xs m) : SinkCallAt rt S sink J H σ first xs m := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩ := hc
  exact ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, fun b hb ↦ hHl b (hH _ b hb), hoff, hrown, hrgot, hrJ,
    fun i hi b hb ↦ hrH i hi b (hH _ b hb), fun b hb ↦ hHS b (hH _ b hb)⟩

/-- **`SinkSees` for a heap gives it for a smaller one.** -/
theorem sinkSees_sub [Kraken.Labels] {rt : Runtime} {S : Nat} {j : SinkJob} {H' : DataMem → List (BitVec 64 × Nat)}
    (hH : ∀ d, ∀ b ∈ H d, b ∈ H' d) {xs : List K} {σ₀ : RtState} {m : MachineData} {d : DataMem}
    (hs : SinkSees rt S j J H' xs σ₀ m d) : SinkSees rt S j J H xs σ₀ m d := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨h1, fun b hb ↦ h2 b (hH _ b hb), h3, fun q hq ↦ h4 q ?_⟩
  rcases hq with hq | hq | hq | ⟨b, hb, hin⟩
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Or.inl hq))
  · exact Or.inr (Or.inr (Or.inr ⟨b, hH _ b hb, hin⟩))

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

/-- A byte of the flags' bytes `keepArena` that is not in the flags' block is in no block of `readHeap`. -/
theorem readHeap_arena (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {d : DataMem}
    {q : BitVec 64} (hq : keepArena σ0 T sc lanes m0 pin q) (hn : ¬ HeapAt (merkleHeap (frameAt m0 1344)) d q) :
    ¬ HeapAt (readHeap lanes m0 pin) d q := by
  rintro ⟨b, hb, hin⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact hn ⟨b, hb, hin⟩
  · rcases merkleRegions_own (List.mem_of_mem_tail hb) hin with hi | hi
    · rw [eq_add_of_inRange hi] at hq
      exact ((layout_of_pin h hS hps).hdr _ hi).2.1 hq
    · exact ((inv_of_pin h hS hps).1 q hi).1 hq

/-- **The conclusion of the field `wrIn`** for `merkleHeap` gives the one for `readHeap`. -/
theorem readHeap_wrIn (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {a : BitVec 64}
    {Ss : Nat} {m : MachineData} {d : DataMem} {q : BitVec 64}
    (hq : JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) d q ∨ scratchRet m Ss q ∨
      ((readJobP cx σ0 T sc lanes m0 msg pin a).Fresh q ∧ ¬ HeapAt (merkleHeap (frameAt m0 1344)) d q)) :
    JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) d q ∨ scratchRet m Ss q ∨
      ((readJobP cx σ0 T sc lanes m0 msg pin a).Fresh q ∧ ¬ HeapAt (readHeap lanes m0 pin) d q) := by
  rw [jobByte_readHeap]
  exact hq.imp_right fun hq ↦ hq.imp_right fun ⟨hf, hn⟩ ↦ ⟨hf, readHeap_arena h hS hps hf hn⟩

/-- **The representation is the same for the two heaps.** -/
theorem readPRep_readHeap (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc)) :
    samePRep cx (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) M s = readPRep cx σ0 T sc lanes m0 pin w M s := by
  unfold readPRep samePRep
  rw [jobByte_readHeap]

/-- **The fields `init`, `reads` and `final` of `SinkCodeSteps`** for the heap `readHeap`: `pubDataFields`. -/
theorem pubDataFieldsH (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) (a : BitVec 64) (w : Nat) :
    (∀ d, readPReady cx σ0 T sc lanes m0 msg pin a w d →
      readPRep cx σ0 T sc lanes m0 pin w d (d, MerkleInst.l0)) ∧
    (∀ M M' s, readPRep cx σ0 T sc lanes m0 pin w M s →
      (∀ q, JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) M q → M'.get? q = M.get? q) →
      readPRep cx σ0 T sc lanes m0 pin w M' s) ∧
    ∀ M s, readPRep cx σ0 T sc lanes m0 pin w M s →
      ∃ d, MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d s.1 ∧
        ∀ q, JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) M q → M.get? q = d.get? q := by
  rw [jobByte_readHeap]
  exact pubDataFields h hS hps hcx a w

/-! ## `transform`'s first call -/

/-- **The data clauses of `readJobP` with the heap `readHeap` at `transform`'s first call**: `first_data` for them. Each
block of the heap is live, off the callee's stack, off the runtime's state and the scratches, and off the window's
words: `J` says this of the builder's regions. The clauses on the job's bytes are `first_data`'s. -/
theorem first_dataP {k Sr : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hR : ReadStart S σ0 T pool wp sc m0) (hG : ReadGot T) (hX : ReadStatics cell) (hcx : KeepCtx cx T lanes m0 msg)
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) (a : BitVec 64) :
    ∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
      SinkData Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf)
        (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin) s.data ∧
      ∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh p := by
  have hS : 8 ≤ S := by omega
  obtain ⟨_, _, -, hD, -⟩ := first_data h hSr hR hG hX hcx hs a
  obtain ⟨⟨⟨hInv, hdone, hpre⟩, hstk, hwin, hfits, hdisp⟩, -, -, -, -⟩ := hD
  obtain ⟨σ, lines, ev, tb, hrt, hfb, hlb, hft, hJ⟩ := first_loop h hS hs
  obtain ⟨⟨σp, dp, hps⟩, -, hrsp, -⟩ := hs
  obtain ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, -, -, hO, ⟨x, hRep, hI, rfl, rfl, -, -, -⟩, -⟩ := hJ
  have hups := ups_of_pin hps
  have hL := layout_of_pin h hS hps
  have htb : tableBlocks m0 ev tb = tableBlocks m0 pin.ev pin.tb := (List.cons.inj hos).2
  -- a block of the builder's regions
  have hreg : ∀ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) s.data.dmem)
      x.1).tail, 0 < r.2 → r ∈ σ.live ∧ ∀ q, InRange r.1 r.2 q → ¬ scratchRet s.data Sr q ∧
        OffRt σ T sc.tbs sc.off lines q ∧ ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q := fun r hr h0 ↦ by
    obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r hr h0
    refine ⟨hrl, fun q hq ↦ ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := blk_byte (msg := msg) h hSr hrt hrsp hla hnwo hrl hrm hoff hap hq
    exact ⟨h1, h2, h3⟩
  -- the regions but the header are the pins' and the flags'
  have e : builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) s.data.dmem) x.1 =
      pinRegions lanes m0 pin ++ (flagsOf (frameAt m0 1344) s.data.dmem).toList :=
    builderRegions_eq hRep.1.numLeaves_eq hRep.1.cut_eq hups.1 hups.2
  have e' : pinRegions lanes m0 pin = (frameAt m0 1344, mbBytes) :: (pinRegions lanes m0 pin).tail := rfl
  -- so each block of the heap is one of them, of a byte or more
  have hH : ∀ b ∈ readHeap lanes m0 pin s.data.dmem, b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q →
      ¬ scratchRet s.data Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
      have hlen : flagsLen (frameAt m0 1344) s.data.dmem = cx.G0 :=
        (MerkleInst.len_word hL.hdr hRep ((MerkleInst.onceDone_iff hL.hdr hRep).mp ho)).2
      refine hreg _ ?_ (by show 0 < flagsLen _ _; rw [hlen]; exact Nat.two_pow_pos _)
      rw [regions_tail, flagsOf_done ho]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · refine hreg _ ?_ (merkleRegions_pos hI.2.1 (by simp) (List.mem_of_mem_tail hb))
      rw [e, e', List.cons_append, List.tail_cons]
      exact List.mem_append_left _ hb
  refine ⟨σ, lines, hrt, ⟨⟨⟨hInv, hdone, fun i hi ↦ merklePreP_iff.mpr (.inl (hpre i hi))⟩, hstk, hwin, hfits, hdisp⟩,
    readHeap_reads, ⟨fun b hb ↦ ⟨(hH b hb).1, fun q hq ↦ ((hH b hb).2 q hq).2.1⟩,
      fun b hb q hq ↦ ((hH b hb).2 q hq).1⟩, fun i hi b hb hin ↦ ?_, fun q hm ↦ ?_⟩,
    fun p hp => window_not_keepArena hp⟩
  · -- the window's words are off the heap
    exact ((hH b hb).2 _ hin).2.2 ⟨(pin.buf, 8 * winWords m0 pin.b),
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      Runtime.inRange_add hi⟩
  · -- what the runtime could hand out is of the flags' bytes `keepArena`
    refine ⟨rtMem_back hk0 hown hlines hm, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · have hr' : r ∈ commonRegions pin.np pin.up pin.ups (builder0 lanes m0) ++ [] := hr
        rw [List.append_nil, commonRegions_congr (st := x.1) (st' := builder0 lanes m0) hRep.1.numLeaves_eq.symm
          hRep.1.cut_eq.symm] at hr'
        obtain ⟨hrl, -, -, hoff, -⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr')
          (pos_of_inRange hin)
        exact live_not_rtMem hla hrl hoff hin hm
      · obtain ⟨hf, hoff⟩ := hft r (htb ▸ hr) (pos_of_inRange hin)
        exact live_not_rtMem hla hf.1 hoff hin hm
    · rw [List.mem_singleton.mp hr] at hin
      exact live_not_rtMem hla hfb.1 hlb hin hm

/-! ## The claim's run -/

/-- **One sink call from its entry through its claim's `xchgb`, the builder's blocks in the job's heap**:
`claim_swap_readP` for `readHeap`. `SinkSees` gives the live blocks (`live_of_sees`), so no premise speaks of them. -/
theorem claim_swap_readH {kc ka ki kf Sc Ss : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hb : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {w : Nat} {σ σ₀ : RtState} {k first : Nat}
    {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) σ k first xs m)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) xs σ₀ m m.dmem)
    {s0 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s0) (c : Claim)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, callRd Ss m q → Rd q) (hWr : ∀ q, callWr Ss m q → Wr q) :
    ∃ d0 x, RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      let p := frameAt m0 1344
      let t := first / 2 ^ cx.sh.b
      let s1 := liftStep c (pstep cx p (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) t) s0
      let s2 := liftStep c (cstep cx p pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) c t) s1
      let A := fun s : MachineState ↦ flagsPtr p s.data.dmem + BitVec.ofNat 64 t
      let AtX := fun s : MachineState ↦
        ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka m s ∧
          ClaimRep cx σ0 T sc lanes m0 pin w s1 t s ∧ s.data.dmem.get? (A s) = some 0 ∧
          step1In Host.exe (InRange (A s) 1) (InRange (A s) 1) s fun s' ↦
            AfterSwap rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka m (A s)
                s s' ∧
              (t ∈ Ctx.claimBlocks (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) c →
                c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) → readPRep cx σ0 T sc lanes m0 pin w s'.data.dmem s2)
      let Cut := fun s : MachineState ↦
        ClaimCut rt Ss Sc σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka ki m s ∧
          KeptCut p Ss σ₀ m s.data.dmem ∧ readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1
      (OnceDone p m.dmem → s1 = s0) ∧
        Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ (OnceDone p m.dmem ∧ AtX s) ∨
          (¬ OnceDone p m.dmem ∧ OnceCallIn Host.exe (rt.at σ₀) Rd Wr s fun s' ↦ AtStop s' ∨
            (Cut s' ∧ Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ AtX s) s')))
          ⟨m, (keepSink m0).entry⟩ :=
  claim_swap_readP hpc hpa hpi hpf h hS hR hps hcx hfa hb hSs
    (sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre)
    (sinkSees_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hsees) (live_of_sees hsees) hM c hRd hWr

end

end

#guard_axioms jobByte_append
#guard_axioms composes_append
#guard_axioms sinkCallAt_sub
#guard_axioms live_of_sees
#guard_axioms jobByte_readHeap
#guard_axioms readHeap_reads
#guard_axioms readHeap_composes
#guard_axioms readHeap_wrIn
#guard_axioms readPRep_readHeap
#guard_axioms pubDataFieldsH
#guard_axioms first_dataP
#guard_axioms claim_swap_readH

end ProverAsm.Commit.X64.Keep
