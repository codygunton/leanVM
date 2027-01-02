import ProverX64V3Clmul.Runtime.Witness.Joint.States.ColdExecution
import ProverAsm.Witness.FullHeap
import ProverAsm.Witness.StopConditions
import ProverAsm.Contract.Prove.PublishCaller
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst
import ProverAsm.Heavy

/-!
# A call of `cpu::prove` in a process with no pool (x86-64)

The call of `ColdExecution.lean` (`mK`: `TOPOLOGY` says two threads, no pool is set up, `TABLES` is built), with one change of its memory, and a second one for the full heap:

- the bytes that the image fixes are those of the file, the executor's read-only objects too, which `ColdCaller.lean`'s memory does not have;
- the rest of the model library's heap is given out, so each allocation fails.

**`ColdMem ws G C e σ d`**: a runtime's state `σ` and a memory `d` of that kind, the heap's end at `e`. `cold_state`: there is one with the heap as in `mK`; `cold_full_state`: and one with a full heap. From it: `cpu::prove`'s precondition (`ColdMem.pre`), the shared memory (`ColdMem.sharedCall`), the image that the
executor reads (`ColdMem.loaded`), and the start of the published run (`ColdMem.start`).

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverAsm.Witness.States

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.EntryLoaded (wInput nat_ofNat nat_add)
open ProverAsm.Witness.EntryProve (HostFacts tbP cell_at slotLabels)
open ProverAsm.Witness.FirstCall (stackX)
open ProverAsm.Witness.CallerProgram ProverAsm.Witness.ColdFill ProverAsm.Witness.ColdCaller
open ProverAsm.Witness.CallerCall (Shaped objects slice_nil got_objects block_at)
open ProverAsm.Witness.LaterCall (InWindows region_lt linkL fileX callImageL imageL dL_fixed)
open ProverX64V3Clmul.Execute.ExecOnce

attribute [-instance] ProverAsm.Model.End.Repr.shimShape

/-- A byte that the image of the C entry and of the executor fixes. -/
abbrev ImageByte [Kraken.Labels] (q : BitVec 64) : Prop := InRegions entryImage.fixed q

/-- **The state at the call**, where the heap ends at `e`: the file's bytes where the image fixes them, and else `dK`'s, but in the bump word and in the size of the last block. -/
structure ColdMem [Host] (ws : List Nat) (G C : Label → Nat) (e : Nat) (σ : RtState) (d : DataMem) : Prop where
  inv : HeapInv σ d e
  own : ∀ q, σ.own q → σK.own q
  live : σ.live = σK.live
  threads : SameThreads σK σ
  fixed : ∀ q, ImageByte q → d.get? q = (FirstCall.dX G C).get? q
  same : ∀ q, ¬ ImageByte q → ¬ (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008) → ¬ (0x101008C8 ≤ q.toNat ∧ q.toNat < 0x101008D0) → d.get? q = (dK ws 0x101008C0 G C).get? q
  below : ∀ q, (d.get? q).isSome ↔ q.toNat < 0x40001000

/-- **The machine at the call** in the memory `d`, with the registers of `mK`. -/
def mF (d : DataMem) : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x28000500, rsi := 0x28000400, rdx := 8, rcx := 0, r8 := 0x28000640, r9 := 1 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem stack_atF {d : DataMem} {q : BitVec 64} (h : scratchRet (mF d) stackX q) : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  unfold scratchRet at h
  rw [show rspOf (mF d) = 0x40000008#64 from rfl, show 0x40000008#64 - BitVec.ofNat 64 stackX = BitVec.ofNat 64 0x3FFE0008 by decide, show stackX + 8 = 0x20008 by decide] at h
  have := rgN h (by decide)
  omega

theorem object_atF {d : DataMem} {q : BitVec 64} {o : BitVec 64 × Nat} (ho : o ∈ objects (mF d)) (h : InRange o.1 o.2 q) : 0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670 := by
  simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · have := rgN (A := 0x28000500) (n := 296) h (by decide)
    omega
  · have := rgN (A := 0x28000400) (n := 216) h (by decide)
    omega
  · have := rgN (A := 0x28000640) (n := 48) h (by decide)
    omega

theorem mine_atF {d : DataMem} {q : BitVec 64} (h : callMine stackX (mF d) q) : (0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670) ∨ (0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010) :=
  h.elim (fun h ↦ .inr (stack_atF h)) fun ⟨_, ho, h⟩ ↦ .inl (object_atF ho h)

attribute [local instance high] instLabelsOfHost

section
variable [Host] {ws : List Nat} {G C : Label → Nat} {B : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {e : Nat} {L : CallShape} {bl : List HeapBlock}

theorem image_low (hF : HostFacts G C) (hX : InWindows) (h : ImageByte q) : q.toNat < 0x10000000 := by
  obtain ⟨r, hr, hq⟩ := h
  exact region_lt hF hX (List.mem_append_left _ hr) hq

/-- **There is such a state**, with the runtime's state of `mK`. -/
theorem cold_state (hF : HostFacts G C) (hX : InWindows) : ∃ d, ColdMem ws G C 0x101008C0 σK d := by
  classical
  let dE : DataMem := writeBytes ∅ 0#64 (fun i ↦ ((if ImageByte (BitVec.ofNat 64 i) then FirstCall.dX G C else dK ws 0x101008C0 G C).get? (BitVec.ofNat 64 i)).getD 0) 0x40001000
  have get : ∀ q, dE.get? q = (if ImageByte q then FirstCall.dX G C else dK ws 0x101008C0 G C).get? q := fun q ↦ by
    have e : (∅ : DataMem).get? q = none := by rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
    rw [get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases h : ImageByte q
    · rw [ite_eq_left h, FirstCall.dX_get]
      split <;> rfl
    · rw [ite_eq_right h, dK_get]
      split <;> rfl
  have some_iff : ∀ q, (dE.get? q).isSome ↔ q.toNat < 0x40001000 := fun q ↦ by
    rw [get]
    by_cases h : ImageByte q
    · rw [ite_eq_left h, FirstCall.dX_get]
      split <;> simp [*]
    · rw [ite_eq_right h, dK_get]
      split <;> simp [*]
  have hi : HeapInv σK dE 0x101008C0 := (heapK hF).1.frame fun q hq ↦ by
    rw [get, ite_eq_right fun h ↦ by have := image_low hF hX h; have := ownK hq; omega]
  exact ⟨dE, {
    inv := hi
    own := fun _ h ↦ h
    live := rfl
    threads := ⟨rfl, rfl⟩
    fixed := fun q hq ↦ by rw [get, ite_eq_left hq]
    same := fun q h1 _ _ ↦ by rw [get, ite_eq_right h1]
    below := some_iff }⟩

/-- **There is one whose heap is full.** -/
theorem cold_full_state (hF : HostFacts G C) (hX : InWindows) : ∃ σ d, ColdMem ws G C 536870912 σ d := by
  obtain ⟨dE, E⟩ := cold_state (ws := ws) hF hX
  obtain ⟨own', d', a1, -, a3, -, a5, a6⟩ := ProverAsm.Witness.StopRun.heap_full_out E.inv rfl (by decide)
  refine ⟨_, d', {
    inv := a1
    own := a3
    live := rfl
    threads := ⟨rfl, rfl⟩
    fixed := fun q hq ↦ by
      have := image_low hF hX hq
      rw [a6 q (by omega) (by omega), E.fixed q hq]
    same := fun q h1 h2 h3 ↦ by rw [a6 q h2 (by omega), E.same q h1 h2 h3]
    below := fun q ↦ ⟨fun h ↦ ?_, fun h ↦ a5 q ((E.below q).2 h)⟩ }⟩
  by_contra hc
  rw [a6 q (by omega) (by omega)] at h
  exact hc ((E.below q).1 h)

namespace ColdMem

theorem high (hF : HostFacts G C) (hX : InWindows) (H : ColdMem ws G C e σ d) (h : 0x10000008 ≤ q.toNat) (h' : q.toNat < 0x101008C8 ∨ 0x101008D0 ≤ q.toNat) : d.get? q = (dK ws 0x101008C0 G C).get? q :=
  H.same q (fun hi ↦ by have := image_low hF hX hi; omega) (by omega) (by omega)

theorem mapped (H : ColdMem ws G C e σ d) {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped d (BitVec.ofNat 64 A) n := fun i hi ↦ (H.below _).2 (by rw [nat_add (by omega)]; omega)

theorem hole (H : ColdMem ws G C e σ d) : HoleUnmapped d := fun p hp ↦ by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  cases hv : d.get? p with
  | none => rfl
  | some _ => have := (H.below p).1 (by rw [hv]; rfl); omega

/-- A GOT slot holds its label's address. -/
theorem slot (hF : HostFacts G C) (H : ColdMem ws G C e σ d) {l : Label} (hl : l ∈ runtimeSyms) : ProverAsm.Runtime.WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  have h1 := FirstCall.slotX hF (List.mem_append_right _ hl)
  have h2 := ((heapK (ws := ws) hF).2.2.1 l hl).1
  refine h2.of_agree fun i hi ↦ ?_
  have hlow := slot_low hF hl hi
  by_cases h : ImageByte (gotAddr l + BitVec.ofNat 64 i)
  · exact (H.fixed _ h).trans ((h1.get? hi).trans (h2.get? hi).symm)
  · exact H.same _ h (by omega) (by omega)

theorem apart (H : ColdMem ws G C e σ d) (hF : HostFacts G C) : LiveApart σ d := by
  obtain ⟨h1, h2, h3⟩ := (heapK (ws := ws) hF).2.1
  refine ⟨fun b hb i hi ho ↦ h1 b (H.live ▸ hb) i hi (H.own _ ho), ?_, fun b hb ↦ ⟨fun i hi ↦ ?_, (h3 b (H.live ▸ hb)).2⟩⟩
  · unfold LiveDisjoint
    rw [H.live]
    exact h2
  · exact (H.below _).2 (((after_call (ws := ws) hF).below _).1 ((h3 b (H.live ▸ hb)).1 i hi))

theorem got (H : ColdMem ws G C e σ d) (hF : HostFacts G C) : GotSlots σ d := by
  obtain ⟨h1, h2, h3⟩ := (heapK (ws := ws) hF).2.2
  exact ⟨fun l hl ↦ ⟨slot hF H hl, (h1 l hl).2.1, fun i hi ho ↦ (h1 l hl).2.2 i hi (H.own _ ho)⟩, fun b hb ↦ h2 b (H.live ▸ hb), h3⟩

theorem rt (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (B : Nat) : RtPre (wrt B) stackX σ (mF d) := by
  refine ⟨⟨by show 0x20000 ≤ (0x40000008#64).toNat; decide, by show (0x40000008#64).toNat + 8 ≤ 2 ^ 64; decide, fun i hi ↦ (H.below _).2 ?_⟩, ⟨_, H.inv⟩, H.apart hF, fun p hp ho ↦ ?_, H.got hF, fun l hl i hi hq ↦ ?_⟩
  · have := (stack_atF (d := d) (ProverAsm.Runtime.inRange_add hi)).2
    omega
  · have := stack_atF hp
    have := ownK (H.own p ho)
    omega
  · have := stack_atF hq
    have := slot_low hF hl hi
    omega

theorem program (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) : HasProgram ws d where
  heap i hi := by
    have e : (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 i).toNat = newHeap + i := nat_add (by unfold newHeap; omega)
    exact (H.high hF hX (by rw [e]; unfold newHeap; omega) (by rw [e]; unfold newHeap; omega)).trans (has_program.heap i hi)
  prog i hi := by
    have e : (BitVec.ofNat 64 progAt + BitVec.ofNat 64 i).toNat = progAt + i := nat_add (by unfold progAt; omega)
    exact (H.high hF hX (by rw [e]; unfold progAt; omega) (by rw [e]; unfold progAt; omega)).trans (has_program.prog i hi)

/-- **`cpu::prove`'s precondition.** -/
theorem pre (H : ColdMem ws G C e σ d) (hP : Shaped L ws bl) (hF : HostFacts G C) (hX : InWindows) (B : Nat) :
    ProverX64V3Clmul.Shim.CpuProvePreGot (@callRepr L) (wrt B) stackX σ wInput wProgram bl wInput.rho (mF d) := by
  refine ⟨H.rt hF B, ⟨show (0x40000008#64).toNat % 16 = 8 by decide, rfl⟩, hP.prog _ (H.program hF hX), fun b hb ↦ H.live ▸ live_blocksK (hP.sub b hb), fun b hb i hi hs ↦ ?_, slice_nil,
    ⟨[], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, fun j hj ↦ ?_, rfl, fun o ho ↦ ?_,
    ⟨got_objects hF (A := 0x28000500) (by decide) (by decide), got_objects hF (A := 0x28000400) (by decide) (by decide)⟩, show (0x40000008#64).toNat % 16 = 8 by decide⟩
  · have h1 := stack_atF hs
    have h2 := block_at (hP.sub b hb) (ProverAsm.Runtime.inRange_add (a := b.1) hi)
    omega
  · have h : wordOf (dK ws 0x101008C0 G C) (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j)) 8 = _ := (preK (ws := ws) hP hF B).2.2.2.2.2.2.2.2.1 j hj
    refine (wordOf_congr fun i hi ↦ ?_).trans h
    have e : (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = 0x28000640 + (8 * j + i) := by
      rw [ProverAsm.Runtime.add_ofNat_add, nat_add (by omega)]
    exact H.high hF hX (q := BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) (by omega) (by omega)
  · have key : ∃ A, o.1 = BitVec.ofNat 64 A ∧ 0x28000400 ≤ A ∧ A + o.2 ≤ 0x28000670 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact ⟨0x28000500, rfl, by decide, (by decide : 0x28000500 + 296 ≤ 0x28000670)⟩
      · exact ⟨0x28000400, rfl, by decide, (by decide : 0x28000400 + 216 ≤ 0x28000670)⟩
      · exact ⟨0x28000640, rfl, by decide, (by decide : 0x28000640 + 48 ≤ 0x28000670)⟩
    obtain ⟨A, e, h1, h2⟩ := key
    rw [e]
    refine ⟨H.mapped (by omega), by unfold NoWrap; rw [nat_ofNat (by omega)]; omega, fun i hi ↦ ⟨fun ho ↦ ?_, fun hs ↦ ?_⟩⟩
    · have := ownK (H.own _ ho)
      rw [nat_add (by omega)] at this
      omega
    · have := stack_atF hs
      rw [nat_add (by omega)] at this
      omega

theorem heldMem (H : ColdMem ws G C e σ d) {M : BitVec 64 → Prop} (h : HeldMem σ M q) : HeldMem σK M q := by
  unfold HeldMem at h ⊢
  rwa [H.live] at h

end ColdMem

/-- **No byte that the image fixes is the call's own or held.** -/
theorem image_offF (hF : HostFacts G C) (hX : InWindows) (h : ImageByte q) : ¬ callMine stackX (mF d) q ∧ ¬ HeldMem σK (sharedK C) q := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have L := callImageL hF hX
  have hlt := image_low hF hX h
  obtain ⟨r, hr, hq⟩ := h
  have wr : ¬ InRegions (proveImageAll.writable ++ proveImageAll.cells tbP) q := fun ⟨w, hw, h⟩ ↦ (List.mem_append.1 hw).elim
    (fun hw ↦ L.link.off r hr w (proveAll_sub_entry.writable hw) q hq h) fun hw ↦ L.held.cellsOff r (List.mem_append_left _ hr) w (proveAll_sub_entry.cells tbP hw) q hq h
  refine ⟨fun h ↦ by have := mine_atF h; omega, fun h ↦ ?_⟩
  rcases ((after_call (ws := []) hF).held hF h).1 with ((h | h) | h) | ⟨b, hb, -, h⟩
  · have := ColdCaller.mem_at hF h
    omega
  · exact wr (stat_image h)
  · rcases table_facts (tb := tbP) (m := mS G C) (dlog hF) h with h | ⟨b, hb, h⟩
    · exact wr h
    · have := ColdFill.live_at hb h
      omega
  · have := ColdFill.live_at hb h
    omega

/-- A static object's bytes are as in `dK`. -/
theorem ColdMem.static (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (hq : InRange (addrOf s.1) s.2 q) :
    d.get? q = (dK ws 0x101008C0 G C).get? q := by
  have := static_low hF hs hq
  exact H.same q (fun ⟨r, hr, hx⟩ ↦ (linkL hF hX).off r hr (addrOf s.1, s.2) (List.mem_map.2 ⟨s, List.mem_append_left _ hs, rfl⟩) q hx hq) (by omega) (by omega)

namespace ColdMem

theorem topology (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) : TopologyAt 2 d :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree ((after_call (ws := ws) hF).topology hF) fun _ hi ↦ H.static hF hX two_statics.1 (Nat.lt_of_lt_of_le (ProverAsm.Runtime.inRange_add hi) (by decide))

theorem counter (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) : ProverAsm.Runtime.WordAt d (addrOf ProverAsm.Runtime.X64.PoolInit.threadIdCounterLabel) 8 0 :=
  (ProverAsm.Witness.StopRun.counter_built hF).of_agree fun i hi ↦ by
    have hq := ProverAsm.Runtime.inRange_add (a := addrOf ProverAsm.Runtime.X64.PoolInit.threadIdCounterLabel) hi
    have := static_low hF ProverAsm.Witness.StopRun.counter_static hq
    exact (H.static hF hX ProverAsm.Witness.StopRun.counter_static hq).trans ((after_call (ws := ws) hF).same _ (free_ownC (by omega)) (by unfold Args; omega))

theorem uninit (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) : PoolUninit d := ((after_call (ws := ws) hF).uninit hF).of_agree fun i hi ↦ by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact H.static hF hX dispatch_statics.1 (ProverAsm.Runtime.inRange_add (by show 8 + i < 16; omega))

theorem tables (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) : TablesBuilt d := by
  refine (wordOf_congr fun i hi ↦ ?_).trans ((after_call (ws := ws) hF).tables hF)
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact H.static hF hX two_statics.2.1 (ProverAsm.Runtime.inRange_add (by show 48 + i < 56; omega))

/-- **The shared state at the call**, that of `mK`. -/
theorem shared (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) :
    (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σ (mF d)).Sh.At σ (mF d).dmem (sharedK C) := by
  have h0 : (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σK (mK ws G C)).Sh.At σK (mK ws G C).dmem (sharedK C) := (after_call hF).shared hF rfl
  have off := (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σK (mK ws G C)).Sh.off h0
  refine vocab_restart ((readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σK (mK ws G C)).Sh.step h0 H.threads (H.apart hF) (fun p hp ↦ ?_) (fun p hp ho ↦ (off p hp).2.1 (H.own p ho))
    (fun b hb _ ↦ H.live ▸ hb) fun b hb ↦ .inl (H.live ▸ hb))
  have h1 := shared_atK hF hp
  refine H.same p (fun hi ↦ (image_offF (d := d) hF hX hi).2 (.inl hp)) (fun hb ↦ (off p hp).2.1 ?_) (by omega)
  have e : p = bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) := BitVec.eq_of_toNat_eq (by
    rw [show bumpW = BitVec.ofNat 64 0x10000000 from rfl, nat_add (by omega)]
    omega)
  rw [e]
  exact (heapK (ws := ws) hF).1.ownBump _ (by omega)

/-- **The image at the call**, with the executor's objects. -/
theorem image (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) :
    CallImage entryImage σ tbP (C scratchDtpoffLabel) stackX 0 (fun _ ↦ False) 0 0 (mF d) := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have L := callImageL hF hX
  have fx : ∀ {r q}, r ∈ entryImage.fixed → InRange r.1 r.2 q → d.get? q = (LaterCall.dL G C).get? q := fun hr hq ↦ (H.fixed _ ⟨_, hr, hq⟩).trans (dL_fixed hF hX hr hq).symm
  have slots : ∀ {l}, (gotAddr l, 8) ∈ entryImage.fixed → l ∈ slotLabels → ProverAsm.Runtime.WordAt d (gotAddr l) 8 (addrOf l).toNat := fun hr hl ↦
    (FirstCall.slotX hF hl).of_agree fun i hi ↦ H.fixed _ ⟨_, hr, ProverAsm.Runtime.inRange_add hi⟩
  have off : ∀ r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP, Mapped d r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → OffRun σ stackX 0 (fun _ ↦ False) 0 0 (mF d) q := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := imageL hF hX r hr
    refine ⟨fun i hi ↦ (H.below _).2 (by have := (h2 _ (ProverAsm.Runtime.inRange_add hi)).1; omega), fun q hq ↦ ?_⟩
    have k1 := (h2 q hq).1
    refine ⟨fun ho ↦ by have := ownK (H.own q ho); omega, fun b hb hx ↦ by have := (after_call (ws := ws) hF).live_at (H.live ▸ hb) hx; omega, ?_⟩
    rintro (hc | hc | hc | hc)
    · exact hc
    · have := object_atF (d := d) (o := (0x28000400#64, 216)) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.lt_of_lt_of_le (show (q - 0x28000400#64).toNat < 32 from hc) (by decide : 32 ≤ 216))
      omega
    · exact absurd hc (Nat.not_lt_zero _)
    · have := stack_atF hc
      omega
  have word : ∀ {l}, l ∈ entryImage.got ++ entryImage.weak → (gotAddr l, 8) ∈ entryImage.fixed := fun hl ↦
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨_, hl, rfl⟩))
  exact {
    link := L.link
    file := (fileX hF hX).of_same fun r hr q hq ↦ H.fixed q ⟨r, hr, hq⟩
    loader := {
      got := fun l hl ↦ slots (word (List.mem_append_left _ hl)) (List.mem_append_left _ (List.mem_append_left _ ((List.append_nil proveImageAll.got) ▸ hl)))
      weak := fun l hl ↦ .inl (slots (word (List.mem_append_right _ hl)) (List.mem_append_left _ (List.mem_append_right _ ((List.append_nil proveImageAll.weak) ▸ hl))))
      tls := fun l hl ↦ (L.loader.tls l hl).of_agree fun i hi ↦ fx (r := (addrOf l, 16)) (tls_fixed hl) (by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
        exact ProverAsm.Runtime.inRange_add (by omega))
      scratch := L.loader.scratch
      cxa := L.loader.cxa }
    held := {
      held := fun r hr ↦ off r (List.mem_append_left _ hr)
      cells := fun r hr ↦ off r (List.mem_append_right _ hr)
      cellsNoWrap := L.held.cellsNoWrap
      cellsGot := L.held.cellsGot
      cellsOff := L.held.cellsOff
      cellsApart := L.held.cellsApart } }

theorem sharedCall (H : ColdMem ws G C e σ d) (hP : Shaped L ws bl) (hF : HostFacts G C) (hX : InWindows) :
    SharedCall (@callRepr L) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σ (mF d) (sharedK C) stackX σ wProgram bl (mF d) where
  shared := ⟨H.shared hF hX, fun p hp ↦ by
    have h := ((after_call (ws := ws) hF).held hF (H.heldMem hp)).2
    exact ⟨fun hs ↦ by have := stack_atF hs; omega, fun o ho hx ↦ by have := object_atF (d := d) ho hx; omega⟩⟩
  inputs := ⟨fun b hb ↦ blocks_offK hF (hP.sub b hb), [], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  hole := H.hole
  image := (H.image hF hX).of_sub proveAll_sub_entry
  off := fun q h ⟨r, hr, hq⟩ ↦ by
    obtain ⟨h1, h2⟩ := image_offF hF hX ⟨r, proveAll_sub_entry.fixed hr, hq⟩
    exact h.elim h1 fun h ↦ h2 (H.heldMem h)
  live := fun q h b hb hx ↦ by
    have h1 := mine_atF h
    have h2 := (after_call (ws := ws) hF).live_at (H.live ▸ hb) hx
    omega

/-- **The executor's image at the call.** -/
theorem loaded (H : ColdMem ws G C e σ d) (hF : HostFacts G C) (hX : InWindows) (hl : ListPlaced) :
    ExecLoaded (fun q ↦ callMine stackX (mF d) q ∨ HeldMem σ (sharedK C) q) σ (mF d) tbP (C scratchDtpoffLabel) := by
  have I := H.image hF hX
  refine .of_callImage ((I.of_sub (prove_sub_all.trans proveAll_sub_entry)).exec (ObjectsAt.of_callImage I (prove_sub_all.trans proveAll_sub_entry) execOnly_sub_entry)) (fun q hq hz ↦ ?_) H.hole
    (LaterCall.exec_link hF) (execCode_of_listPlaced hl).2.2
  obtain ⟨r, hr, hin⟩ := hq
  have hr : r ∈ proveImage.fixed ∨ r ∈ execOnly.readOnly := by
    simp only [execImage, Image.fixed, Image.readOnly, Image.loaderWords, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at hr ⊢
    simp only [execOnly, List.map_nil, List.not_mem_nil, or_false, false_or] at hr ⊢
    tauto
  have hr : r ∈ entryImage.fixed := hr.elim (fun hr ↦ proveAll_sub_entry.fixed (prove_sub_all.fixed hr)) fun hr ↦ List.mem_append_left _ (execOnly_sub_entry.readOnly hr)
  obtain ⟨h1, h2⟩ := image_offF hF hX ⟨r, hr, hin⟩
  exact hz.elim h1 fun h ↦ h2 (H.heldMem h)

/-- **The published run starts at the call.** -/
theorem start (H : ColdMem ws G C e σ d) (hP : Shaped L ws bl) (hF : HostFacts G C) (hX : InWindows) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (B : Nat) :
    PublishStart (wrt B) tbP (C scratchDtpoffLabel) stackX wInput wProgram bl wInput.rho σ (sharedK C) (mF d) :=
  publish_start (H.pre hP hF hX B) (H.sharedCall hP hF hX) {
    res := .inl (by decide : (0x28000400#64).toNat + 216 ≤ (0x28000500#64).toNat)
    blocks := fun b hb q hq hx ↦ by
      have h1 := block_at (hP.sub b hb) hq
      have h2 := object_atF (d := d) (o := (0x28000400#64, 216)) (List.mem_cons_of_mem _ List.mem_cons_self) hx
      omega
    pub := .inr (by decide : (0x28000400#64).toNat + 216 ≤ (0x28000640#64).toNat)
    pubRes := .inr (by decide : (0x28000500#64).toNat + 296 ≤ (0x28000640#64).toNat)
    pubGot := got_objects hF (A := 0x28000640) (by decide) (by decide) } CallInput.rate_ok hpath

end ColdMem

end

#guard_axioms ColdMem.loaded
#guard_axioms ColdMem.start

end ProverAsm.Witness.States
