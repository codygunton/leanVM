module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxProbe
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowEval
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Run

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the strides and the first powers, from `Held`

`g^k`'s factors as the modes' walks load them from region `2`: the strides' pointer (`56`) and the
first powers (`184 + 8 i`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem

public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}
variable {ex : List Region} {ro : List Nat} {ret : BitVec 64}

/-- The strides' pointer. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l56 (h : On c s L m) : (c.env m ex ro ret).load 2 56 8 = s.hm.gh.strides := by
  have hw := h.held.gp.1.2.1
  rw [E3.mem_load (by rw [ma_add] at hw; exact hw), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The strides' count. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.l64 (h : On c s L m) :
    (c.env m ex ro ret).load 2 64 8 = BitVec.ofNat 64 s.mem.g.strides.size := by
  have hw := h.held.gp.1.2.2.1
  exact E3.mem_load (by rw [ma_add] at hw; exact hw)

/-- The first power `first[i]`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lFirst (h : On c s L m) {i : Nat} (hi : i < 64) :
    (c.env m ex ro ret).load 2 (184 + 8 * i) 8 = (s.mem.g.first[i]!).lane.toBitVec := by
  have gp := h.held.gp
  have hfi : i < s.mem.g.first.size := by rw [gp.2.2.2.2.2.1]; exact hi
  have hw := gp.2.2.2.2.2.2 i hfi
  rw [ma_add, show 48 + (ProverX64V3Clmul.Hints.firstOff + 8 * i) = 184 + 8 * i by
    simp only [ProverX64V3Clmul.Hints.firstOff]; omega] at hw
  rw [E3.mem_load hw, getElem!_pos s.mem.g.first i hfi, lane_ofNat]

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
