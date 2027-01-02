module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Elim
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupOrder
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Elim
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupOrder
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks of the tables of `PowerBasis::new` (x86-64)

From `1602` to the call of `free` before `1661`: one walk for each entry of a table (`okte`), and the walks between the calls.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

/-- The index of the column of entry `b`, its lowest set bit `z`. -/
def tcS (z : Nat) : Sym := if z = 0 then .reg .rax else aS (.reg .rax) (.lit z)
def teA (z : Nat) : Sym := aS (.reg .rbx) (.bin .shl .W64 (aS (tcS z) (.bin .mul .W64 (tcS z) (.lit 2))) (.lit 4))
/-- Entry `b`, the column at region `1`. -/
def teS (b : Nat) : SState := withB [] (withV [] (vS [48] [1] [(.rsp, .ptr 0 16), (.rcx, .lit b), (.rdx, .ptr 0 (.ofNat (11472 + 24 * b))), (.r12, .lit 9223372036854775808)] [] [] [(teA (ctz b), 1, 0)]))
def teD (b : Nat) : List (SBool × Bool) := [(.and (.not (.cmp .ult .W64 (tcS (ctz b)) (.lit 191))) (.not (.cmp .eq .W64 (tcS (ctz b)) (.lit 191))), true)]
def teR : List Reg64 := [.rax, .rbx, .r13, .r14, .r15]
def toTe (b : Nat) : To where
  stop := .at (if b = 255 then 1642 else 1618)
  regs := same teR ++ [(.rcx, .lit (b + 1)), (.rdx, .ptr 0 (.ofNat (11472 + 24 * (b + 1)))), (.r12, .lit 9223372036854775808)]
  words := (List.range 3).map fun j ↦ (0, 11472 + 24 * b + 8 * j, .bin .xor .W64 (.load 0 (11472 + 24 * (b &&& (b - 1)) + 8 * j) 8) (.load 1 (24 + 8 * j) 8))
  fr := [(11472 + 24 * b, 11496 + 24 * b)]

/-- From the allocation to the loop over the tables. -/
def tbS0 : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] []))
def toTb0 : To where
  stop := .at 1605
  regs := same [.rbx, .r12]
  words := [(0, 112, .reg .rax)]
  fr := [(112, 120)]
def toTbA (i : Nat) (r : Sym) : To where
  stop := .call "memset" 1614
  rsp := 8
  regs := same [.rbx, .r12] ++ [(.rdi, .ptr 0 11472), (.rsi, .lit 0), (.rdx, .lit 6144), (.r13, .ptr 0 11472), (.r14, .lit (i + 1)), (.r15, r)]
def tbS1 (i : Nat) : SState := vS [8] [1] [(.rsp, .ptr 0 16), (.rdi, .ptr 0 11472), (.r15, .lit i)] [⟨1, 0, 8, .label "memset"⟩] [] [(.label "memset@GOTPCREL", 1, 0)]
def toTbB : To where
  stop := .at 1618
  regs := same [.rbx, .r12, .r13, .r14, .r15] ++ [(.rax, .bin .mul .W64 (.reg .r15) (.lit 8)), (.rcx, .lit 1), (.rdx, .ptr 0 11496)]
def toTbC : To where
  stop := .call "memcpy" 1648
  rsp := 8
  regs := same [.rbx, .r13, .r14] ++ [(.rdi, .ptr 0 49872), (.rsi, .reg .r13), (.rdx, .lit 6144), (.r12, .reg .r15), (.r15, .label "memcpy")]
def tbS3 : SState := vS [] [] [(.rsp, .ptr 0 16), (.r15, .label "memcpy")] [⟨0, 112, 8, .var 0⟩]
def toTbD : To where
  stop := .call "memcpy" 1654
  rsp := 8
  regs := same [.rbx, .r13, .r14] ++ [(.rdi, aS (.var 0) (.bin .shl .W64 (aS (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 11))), (.rsi, .ptr 0 49872), (.rdx, .lit 6144)]
def tbS4 (i : Nat) : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.r13, .ptr 0 11472), (.r14, .lit (i + 1))] []))
def toTbE (i : Nat) : To where
  stop := .at (if i = 23 then 1659 else 1608)
  regs := same [.rbx] ++ [(.rdi, .ptr 0 11472), (.r15, .lit (i + 1)), (.r12, .lit 9223372036854775808)]
def toTbF : To where
  stop := .call "free" 1661
  rsp := 8
  regs := [(.rdi, .reg .rbx)]

end

public section

sym_walk ktb0 := run Rows.layerCode jumpTargets [1605, 10538] 1602 tbS0
sym_walk ktbB := run Rows.layerCode jumpTargets [1618] 1614 tbS0
sym_walk ktbC := run Rows.layerCode jumpTargets [] 1642 cpS
sym_walk ktbD := run Rows.layerCode jumpTargets [] 1648 tbS3
sym_walk ktbF := run Rows.layerCode jumpTargets [] 1659 (libS "free")
sym_walk krf1602 := run Rows.layerCode jumpTargets [] 1602 rf51

theorem oktb0 : ∃ lv, run Rows.layerCode jumpTargets [1605, 10538] 1602 tbS0 = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toTb0].any (·.ok lf)) = true := ⟨_, ktb0, by heavy_decide⟩
theorem oktbA0 : walkOk [] 1605 (libS "memset") [] [toTbA 0 (.lit 0)] = true := by decide +kernel
theorem oktbA : (List.range 24).all (fun i ↦ walkOk [] 1608 (tbS1 i) [] [toTbA i (.lit i)]) = true := by decide +kernel
theorem oktbB : ∃ lv, run Rows.layerCode jumpTargets [1618] 1614 tbS0 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTbB].any (·.ok lf)) = true := ⟨_, ktbB, by heavy_decide⟩
theorem oktbC : ∃ lv, run Rows.layerCode jumpTargets [] 1642 cpS = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTbC].any (·.ok lf)) = true := ⟨_, ktbC, by heavy_decide⟩
theorem oktbD : ∃ lv, run Rows.layerCode jumpTargets [] 1648 tbS3 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTbD].any (·.ok lf)) = true := ⟨_, ktbD, by heavy_decide⟩
theorem oktbE : (List.range 24).all (fun i ↦ walkOk [1608, 1659] 1654 (tbS4 i) [] [toTbE i]) = true := by decide +kernel
theorem oktbF : ∃ lv, run Rows.layerCode jumpTargets [] 1659 (libS "free") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTbF].any (·.ok lf)) = true := ⟨_, ktbF, by heavy_decide⟩
theorem okrf1602 : ∃ lv, run Rows.layerCode jumpTargets [] 1602 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10541 8].any (·.ok lf)) = true := ⟨_, krf1602, by heavy_decide⟩
theorem okte : (List.range 255).all (fun b ↦ walkOk [1618, 1642, 9964] 1618 (teS (b + 1)) (teD (b + 1)) [toTe (b + 1)]) = true := by heavy_decide
theorem call1601 : (1601, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip
