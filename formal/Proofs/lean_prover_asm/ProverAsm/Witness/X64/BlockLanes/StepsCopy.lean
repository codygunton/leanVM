module

public import ProverAsm.Witness.X64.BlockLanes.StepsFirst
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: from the slice to the first `lanes` call

`c372_step`: without a slot, the code goes from the slice (`c372`) to the call at once, and stores segment `0`.

What the rounds use too: the bytes below the frame (`Ok.fabS`) and the function's blocks off the stack
(`Ok.blockApart`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)
open ProverAsm.Witness.X64.BlockLanes (BlLanesSpec)
open ProverAsm.Model.KeccakGkr.Witness (states image)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The frame and the `n ≤ S' + 8` bytes below it** are on the stack. -/
theorem Ok.fabS (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) (n + 1248) p) : scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  have e : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  have hnw : (x.fr - BitVec.ofNat 64 n).toNat + (n + 1248) ≤ 2 ^ 64 := by
    rw [e]; simp only [Ctx.rsp0] at *; omega
  rw [inRange_iff hnw, e] at h
  apply hx.stackOf <;> simp only [Ctx.rsp0] at * <;> omega

/-- **The `n ≤ S' + 8` bytes below the frame** are on the stack. -/
theorem Ok.belowS (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) n p) : scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have e1 : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hnw := hx.frNoWrap
  have hb0 : (x.fr - BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 64 := by rw [e1]; clear h; omega
  have h' := (inRange_iff hb0).mp h
  rw [e1] at h'
  refine hx.fabS hn ?_
  have hb : (x.fr - BitVec.ofNat 64 n).toNat + (n + 1248) ≤ 2 ^ 64 := by
    rw [e1]
    have h4 := hfr.2.2.2
    refine Nat.le_trans (Nat.le_of_eq ?_) hnw
    clear h h' e1 hfr hx hnw
    omega
  rw [inRange_iff hb, e1]
  clear h
  omega

/-- **The `n ≤ S' + 8` bytes below the frame**: the outer stack, or the frame region's first `8`
bytes. -/
theorem Ok.belowSplit (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) n p) :
    InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ InRange (x.fr - 8#64 + BitVec.ofNat 64 0) (8 - 0) p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e1 : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h' := (inRange_iff (by rw [e1]; omega)).mp h
  rw [e1] at h'
  have e2 : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e3 : (x.fr - 8#64 + BitVec.ofNat 64 0).toNat = x.fr.toNat - 8 := by
    rw [BitVec.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  by_cases hlt : p.toNat < x.fr.toNat - 8
  · left
    rw [inRange_iff (by rw [e2]; have := x.lo.isLt; omega), e2]
    omega
  · right
    rw [inRange_iff (by rw [e3]; omega), e3]
    omega

/-- A byte of one of the function's blocks: not the slot's, not on the stack. -/
theorem Ok.blockApart (hx : Ok x) {g : Nat → BitVec 64} {d : DataMem} (hrt : Live x g d)
    {c : BitVec 64 × Nat} (hc : c ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)])
    {p : BitVec 64} (hp : InRange c.1 c.2 p) : ¬ x.InSlot p ∧ ¬ scratchRet x.m0 x.S p := by
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hp
  have h := hx.liveByte hrt hc hj
  exact ⟨fun hs ↦ h.1.elim (hx.slotOff hs).2.1.1 (hx.slotOff hs).2.1.2.1, h.2⟩

/-- A byte of the frame region's range `[lo, hi)` is in a cut's dirty range. -/
theorem inFrameLim (hx : Ok x) {c : Cut2} (hrs : c.rs = rs) (hd : (6, 0, 1256) ∈ c.dirty)
    {g : Nat → BitVec 64} (h21 : g 21 = x.fr - 8#64) {d : MachineData} {lo hi : Nat} (hlo : lo < hi)
    (hhi : hi ≤ 1256) {a : BitVec 64} (h : InRange (g 21 + BitVec.ofNat 64 lo) (hi - lo) a) :
    InLim (c.envAt k g d) c.dirty a := by
  have hnw := hx.frameNoWrap
  unfold NoWrap at hnw
  rw [← h21] at hnw
  have e := toNat_add_ofNat (g 21) lo (by omega)
  rw [inRange_iff (by rw [e]; omega), e] at h
  refine ⟨(6, 0, 1256), hd, g 21, 1256, ?_, ?_, ?_⟩
  · show (c.regions g)[6]? = _
    rw [Cut.regions_get, hrs]; rfl
  · simp only; omega
  · simp only; omega

/-- **From the slice to the first `lanes` call's return**, without a slot: segment `0`. -/
theorem c372_step (hp : Placed code k) (hx : Ok x) (hls : BlLanesSpec x.S') (hno : x.tag = false)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c372 x.tag) (P62 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c429 x.tag) (P429 x) g' st' (rtRel x.σ0.own)) st := by
  rw [hno] at hA ⊢
  obtain ⟨S0, hw, chk⟩ := walk_372N
  exact first_lanes hp hx hls rfl rfl (fun _ h ↦ h) hw (fun _ _ ↦ rfl) rfl chk
    { hA with p := ⟨hA.p, fun b hb ↦ by simp [Ctx.tag, hb] at hno⟩ }

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
