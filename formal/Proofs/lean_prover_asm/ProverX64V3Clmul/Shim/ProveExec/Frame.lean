module

public import ProverAsm.Runtime.X64.FinishGrow
public import ProverX64V3Clmul.Shim.Spec
public import ProverAsm.Runtime.LibcWitness.Heap
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `cpu::prove_execution`'s frame and outer memory (B2.7)

Every cut of `prove_execution`'s glue is anchored at the function's entry `m0` with the frame size `frameSize`
(`2944`: the callees' return slot, the 2888-byte frame, the six pushes). This module fixes what every piece
shares:

- `base m0`, the frame's base (the callees' RSP at their entry, region `0`'s base past the return slot);
- `Out σ0 S m0 fr`, the function's **outer memory**: the runtime's memory at the entry, the callees' stack below
  the frame, and the heap blocks `fr` the function is handed and frees (the run's and the lanes', `ebl ++ kbl`):
  a free's gift lies there (`CallEff.of_rtpost`). A region inside one of `fr` is `born`;
- `Ent`, a byte the function owns at the entry (data memory, not outer memory);
- `RtAt`, the runtime at a later state: its invariant, its live blocks apart and mapped, its GOT slots, and
  owning only what it owned, what was unmapped, or what the function freed;

and the frame lemmas a callee's precondition needs (`rtpre_callee`, `scratchRet_callee`, `scratch_out`).
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub unm_of_kept)

set_option linter.unusedSectionVars false

@[expose] public section

/-- `prove_execution`'s frame size from the entry RSP: the callees' return slot, the 2888-byte frame and the six
pushes. -/
abbrev frameSize : Nat := 2944

/-- The frame's base, the callees' RSP at their entry. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 frameSize

/-- **The function's outer memory**: the runtime's at the entry, the callees' stack below the frame, the heap
blocks `fr` it is handed and frees. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a ∨ InRegions fr a

/-- No heap part: the function's dirty bytes are its cuts' ranges and outer memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 fr a

/-- **The runtime at `σ1` in `d`**: its invariant, its live blocks apart and mapped, its GOT slots; it owns only
what it owned at the entry, what was not data memory then, or a byte of the blocks `fr` (freed). -/
def RtAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : List (BitVec 64 × Nat))
    (σ1 : RtState) (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ GotSlots σ1 d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions fr a

section
variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)}

/-- The frame's base, in numbers. -/
theorem base_toNat (hS0 : frameSize ≤ (rspOf m0).toNat) :
    (base m0).toNat = (rspOf m0).toNat - frameSize := rsp_sub hS0

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : RtPre rt S σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte of the outer stack is on the call's stack. -/
theorem scratchRet_of_out (hS : frameSize ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a) : scratchRet m0 S a := by
  unfold scratchRet
  unfold InRange at h ⊢
  omega

/-- **A caller's object is the function's**: data memory, not the runtime's, off the call's stack and off the
blocks `fr`. -/
theorem ent_of_obj (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem b n)
    (hown : ∀ i < n, ¬σ0.own (b + BitVec.ofNat 64 i))
    (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    (hfr : ∀ i < n, ¬InRegions fr (b + BitVec.ofNat 64 i)) {i : Nat} (hi : i < n) :
    Ent σ0 S m0 fr (b + BitVec.ofNat 64 i) :=
  ⟨hmap i hi, fun h ↦ h.elim (hown i hi) fun h ↦ h.elim (fun h ↦ hoff i hi (scratchRet_of_out hS h))
    (hfr i hi)⟩

/-- A frame byte is on the call's stack. -/
theorem scratchRet_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A frame byte is the function's. -/
theorem ent_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S)
    (hfr : ∀ a, scratchRet m0 S a → ¬InRegions fr a) {i : Nat}
    (hi : i < frameSize + 8) : Ent σ0 S m0 fr (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  have ht : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - frameSize + i := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  obtain ⟨hm, ho⟩ := stack_ok hpre (a := base m0 + BitVec.ofNat 64 i) (by omega) (by omega)
  refine ⟨hm, fun h ↦ h.elim ho fun h ↦ h.elim (fun h ↦ ?_)
    (hfr _ (scratchRet_frame hpre hS hi))⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

/-- A range off the call's stack is apart from the frame. -/
theorem apart_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (base m0) (frameSize + 8) b n := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  refine Classical.byContradiction fun h ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  apply hoff j hj
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A range apart from the GOT slots is apart from slot `l`. -/
theorem apart_got {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n) (hg : GotApart a n) {l : Label}
    (hl : l ∈ runtimeSyms) (hnwg : NoWrap (gotAddr l) 8) : Apart a n (gotAddr l) 8 := by
  unfold Apart
  unfold NoWrap at hnw hnwg
  refine Classical.byContradiction fun h ↦ ?_
  by_cases hle : a.toNat ≤ (gotAddr l).toNat
  · apply hg l hl 0 (by decide)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply hg l hl (a.toNat - (gotAddr l).toNat) (by omega)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

/-- A byte the runtime owned, that was not data memory at the entry, or of the blocks `fr` is not the
function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a ∨ InRegions fr a) (he : Ent σ0 S m0 fr a) : False := by
  rcases h with h | h | h
  · exact he.2 (.inl h)
  · have := he.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact he.2 (.inr (.inr h))

/-- `RtAt` across writes to the function's bytes, none of the runtime's GOT slots. -/
theorem RtAt.frame {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 fr σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → ¬(σ0.own a ∨ Unm m0 a ∨ InRegions fr a))
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 m0 fr σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha ↦ hso a fun hw ↦ hW a hw (hrt.2.2.2 a ha),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.1 hso hgot, hrt.2.2.2⟩

/-- The runtime at the entry. -/
theorem rtAt_entry (hrt : RtPre rt S σ0 m0) : RtAt rt σ0 m0 fr σ0 m0 :=
  ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1, fun _ h ↦ .inl h⟩

/-- A callee's stack is the function's call stack. -/
theorem scratchRet_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  rw [inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratch d Sc a) : Out σ0 S m0 fr a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratch at ha
  rw [hd, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's precondition**: entered at the frame's base, the runtime at `σ1`. -/
theorem rtpre_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S)
    (hfr : ∀ a, scratchRet m0 S a → ¬InRegions fr a) {d : MachineData}
    (hd : rspOf d = base m0) (hk : Kept m0.dmem d.dmem) {σ1 : RtState}
    (h1 : RtAt rt σ0 m0 fr σ1 d) : RtPre rt Sc σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi ↦ ?_⟩, h1.1, h1.2.1,
    fun a ha ho ↦ ?_, h1.2.2.1, fun l hl i hi h ↦ hoff l hl i hi (scratchRet_callee hrt hS hd h)⟩
  · have := hk _ (hmap (S - frameSize - Sc + i) (by omega))
    have he : base m0 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - frameSize - Sc + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · have hs := scratchRet_callee hrt hS hd ha
    obtain ⟨hm, hno⟩ := stack_ok hrt (a := a) (by
      unfold scratchRet at hs; rw [inRange_iff (by omega), hlo] at hs; omega) (by
      unfold scratchRet at hs; rw [inRange_iff (by omega), hlo] at hs; omega)
    rcases h1.2.2.2 a ho with h | h | h
    · exact hno h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
    · exact hfr _ hs h

end

end

end ProverX64V3Clmul.Shim.ProveExec
