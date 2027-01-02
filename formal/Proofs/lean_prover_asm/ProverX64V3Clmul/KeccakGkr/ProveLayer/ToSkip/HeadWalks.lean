module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks to the head of the skip rounds, and to a round's table (x86-64)

From `2952` to `2975`: the next claim's point is allocated, its length is zero, and the first round starts with `81` sums. From `2975` to the call before `2983` (`okre`, one walk for each round): the table of `eq` at the later bit coordinates.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

@[expose] public section

/-- To the allocation of the next point: `24` bytes for each coordinate. -/
def toHa : To where
  stop := .call "malloc" 2958
  rsp := 8
  regs := same [.rbx] ++ [(.r14, lS 168), (.rdi, .bin .add .W64 (.bin .mul .W64 (lS 168) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (lS 168) (.lit 8)) (.lit 2)))]
/-- To the head of round `0`. -/
def toHb : To where
  stop := .at 2975
  regs := same [.rbx] ++ [(.r15, .lit 0), (.rdi, .ptr 0 5328)]
  words := [(0, 1448, .reg .r14), (0, 1456, .reg .rax), (0, 1464, .lit 0), (0, 328, .lit 81)]
  fr := [(1448, 1472), (328, 336)]

/-- The head of round `i`, `i < 4`. -/
def reS (i : Nat) : SState := vS [] [] [(.rsp, .ptr 0 16), (.r15, .lit i), (.rdi, .ptr 0 5328)] []
/-- To the table of `eq` at the coordinates from `i + 1` to `3`. -/
def toRe (i : Nat) : To where
  stop := .call Field.MultilinearEqTable.entryLabel 2983
  rsp := 8
  regs := same [.rbx] ++ [(.r15, .lit (i + 1)), (.rdi, .ptr 0 5328), (.rsi, .bin .add .W64 (lS 576) (.lit (24 * (i + 1)))), (.rdx, .lit (3 - i))]

end

public section
sym_walk kha := run Rows.layerCode jumpTargets [] 2952 (libS "malloc")
sym_walk khr := run Rows.layerCode jumpTargets [] 2958 rf51
sym_walk khb := run Rows.layerCode jumpTargets [2975, 10562] 2958 peS

theorem okha : ∃ lv, run Rows.layerCode jumpTargets [] 2952 (libS "malloc") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toHa].any (·.ok lf)) = true := ⟨_, kha, by heavy_decide⟩
theorem okhr : ∃ lv, run Rows.layerCode jumpTargets [] 2958 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10567 8].any (·.ok lf)) = true := ⟨_, khr, by heavy_decide⟩
theorem okhb : ∃ lv, run Rows.layerCode jumpTargets [2975, 10562] 2958 peS = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toHb].any (·.ok lf)) = true := ⟨_, khb, by heavy_decide⟩
theorem okre : ((List.range 4).all fun i ↦ walkOk [] 2975 (reS i) [] [toRe i]) = true := by heavy_decide
theorem call2982 : (2982, some Field.MultilinearEqTable.entryLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel
theorem call2957 : (2957, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okha
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okhr
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okhb
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okre
