module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotSums
public import ProverX64V3Clmul.KeccakGkr.OpenFn.EndWalks
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Draw
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSumcheckClosure0
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotSums
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.EndWalks
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Draw
public meta import ProverAsm.Runtime.X64.GrowOneCopies
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSumcheckClosure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# `open`: the walks of a round over the slot (x86-64)

Directives `2748` to `3058`: the sums of the round's two values over the pairs of slots, their reduction, the two sends, the draw, and the two folds.

The sums are in twelve registers (`slR`): of the value at zero and then of the value at infinity, each coefficient's low word and then its high word.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (addScalarSym duplexSym)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

/-! ## The sums -/

/-- The registers of the sums. -/
def slR : List Reg64 := [.r11, .rbx, .rbp, .r12, .rcx, .rax, .rdi, .r9, .r10, .r8, .rdx, .rsi]

/-- The leaf has the sums' new words. -/
def slOk (S : SState) : Bool := (List.range 12).all fun i ↦ match S.reg (slR.getD i .rax) with
  | some s => hasT (slT i) s
  | none => false

/-- The start of the round `r`. -/
def slA (r : Nat) : SState := vS [] [] [(.rsp, .ptr 0 16), (.r12, .lit (64 * 2 ^ (6 - r))), (.r13, .lit (64 * 2 ^ (6 - r)))] []
def toSlA (r : Nat) : To where
  stop := .at 2778
  regs := [(.r13, .bin .add .W64 (.reg .rax) (.lit 1552)), (.r14, .bin .add .W64 (.lit 1552) (.reg .r14)), (.r15, .lit 0)] ++ slR.map fun x ↦ (x, .lit 0)
  words := [(0, 560, .reg .rcx), (0, 480, .lit (64 * 2 ^ (6 - r))), (0, 624, .lit (64 * 2 ^ (6 - r))), (0, 64, .lit (2 ^ (5 - r))), (0, 24, .reg .r14), (0, 368, .reg .rax)]
  fr := [(24, 32), (64, 72), (368, 376), (480, 488), (560, 568), (624, 632)]

/-- The start of a pair of slots. -/
def slB : SState := vS [] [] [(.rsp, .ptr 0 16)] []
def toSlB : To where
  stop := .at 2782
  regs := same (.r13 :: .r14 :: slR) ++ [(.r15, .lit 18446744073709550080)]
  words := [(0, 32, .reg .r15)]
  fr := [(32, 40)]

/-- The three words of an element of region `r`, at `o`, from the variable `n` on. -/
def e3o (r o n : Nat) : List Write := [⟨r, o, 8, .var n⟩, ⟨r, o + 8, 8, .var (n + 1)⟩, ⟨r, o + 16, 8, .var (n + 2)⟩]

/-- One pair of entries: the slices' in region `1`, the weights' in region `2`. -/
def slC : SState := withB [] (withV [] (vS [1560, 1560] [1, 2] ((.rsp, .ptr 0 16) :: slR.zipIdx.map fun p ↦ (p.1, .var (160 + p.2))) (e3o 1 0 100 ++ e3o 1 1536 106 ++ e3o 2 0 103 ++ e3o 2 1536 109) []
  [(.bin .add .W64 (.reg .r14) (.reg .r15), 1, 16), (.bin .add .W64 (.reg .r13) (.reg .r15), 2, 16)]))

/-- The next entry of the pair. -/
def sl24 : Sym := .bin .add .W64 (.lit 24) (.reg .r15)
def toSlC (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same [.r13, .r14] ++ [(.r15, sl24)]
  fr := [(80, 88)]
  conds := [(.not (.cmp .eq .W64 sl24 (.lit 0)), b)]
  more := slOk

/-- The next pair of slots. -/
def sl1 : Sym := .bin .add .W64 (.var 1) (.lit 1)
def slD : SState := vS [] [] [(.rsp, .ptr 0 16)] [fwV 64 0, fwV 32 1]
def toSlD (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same slR ++ [(.r13, .bin .add .W64 (.lit 3072) (.reg .r13)), (.r14, .bin .add .W64 (.lit 3072) (.reg .r14)), (.r15, sl1)]
  conds := [(.not (.cmp .eq .W64 sl1 (.var 0)), b)]

/-! ## The reduction -/

/-- The places of the six limbs of the two values: the value at zero at `272`, the value at infinity at `320`. -/
def slO : List Nat := [272, 280, 288, 320, 328, 336]

/-- The leaf wrote the limb `k` of the two values at its place. -/
def slRed (S : SState) : Bool := (List.range 6).all fun k ↦ match S.mem.find? (fun w ↦ decide (w.r = 0 ∧ w.off = slO.getD k 0)) with
  | some w => ProverX64V3Clmul.Runtime.wroteAt 0 (slO.getD k 0) 8 w.v S.mem && hasT (rdT k) w.v
  | none => false

def slE : SState := withB [frAl, alignFact 1 16] (withV [] (vS [16] [1] ((.rsp, .ptr 0 16) :: slR.zipIdx.map fun p ↦ (p.1, .var (100 + p.2)))
  [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, fwV 376 0] [] [(.label ".LCPI227_0", 1, 0)]))
def toSlE : To where
  stop := .at 2971
  regs := [(.rbx, .var 0), (.rdi, .var 0), (.rsi, .ptr 0 272)]
  fr := [(272, 344)]
  more := slRed

/-! ## The sends and the draw -/

def slS : SState := vS [] [] [(.rsp, .ptr 0 16)] []
def toSlF : To where
  stop := .call addScalarSym 2973
  rsp := 8
  regs := same [.rbx, .rdi, .rsi]
def toSlG : To where
  stop := .call addScalarSym 2976
  rsp := 8
  regs := same [.rbx] ++ [(.rdi, .reg .rbx), (.rsi, .ptr 0 320)]
def slH : SState := vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] [fwV 480 0, fwV 368 1, fwV 560 2]
def toSlH : To where
  stop := .call duplexSym 2997
  rsp := 8
  regs := [(.r15, .var 0), (.r12, .var 1), (.rbp, .var 2), (.rdi, .ptr 0 192), (.rsi, .reg .rbx)]
/-- The registers of the folds. -/
def slK5 : List Reg64 := [.r12, .r15, .rbp]
def slI : SState := vS [] [] [(.rsp, .ptr 0 16)] [fwV 24 0, fwV 120 1, fwV 104 2]
def toSlI (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same slK5 ++ [(.r14, .var 0), (.rbx, .var 1)]
  conds := [(.not (.cmp .eq .W64 (.var 1) (.var 2)), b)]
/-- To `grow_one` of the point. -/
def toSlJ : To where
  stop := .call ProverAsm.Runtime.X64.GrowOneCopies.f192GrowOneSym 3004
  rsp := 8
  regs := same (.r14 :: .rbx :: slK5) ++ [(.rdi, .ptr 0 104)]

/-! ## The folds -/

/-- The challenge is pushed to the point: its place is region `1`. -/
def slK : SState := withB [frAl] (withV [] (vS [24] [] [(.rsp, .ptr 0 16), (.rbx, .var 1)] [fwV 112 0, fwV 192 2, fwV 200 3, fwV 208 4] []
  [(.bin .add .W64 (.var 0) (.bin .mul .W64 (.bin .add .W64 (.var 1) (.bin .mul .W64 (.var 1) (.lit 2))) (.lit 8)), 1, 0)]))
def toSlK : To where
  stop := .at 3023
  regs := same (.r14 :: slK5) ++ [(.rdi, .ptr 0 512), (.rsi, .reg .r14), (.rdx, .reg .r15), (.rcx, .ptr 0 288)]
  words := [(1, 0, .var 2), (1, 8, .var 3), (1, 16, .var 4), (0, 120, .bin .add .W64 (.var 1) (.lit 1)), (0, 288, .var 2), (0, 296, .var 3), (0, 304, .var 4)]
  fr := [(120, 128), (272, 312)]
  hp := [(1, [(0, 24)])]
/-- To a fold, which returns to `n`. -/
def toSlL (n : Nat) (rs : List Reg64) : To where
  stop := .call KeccakGkr.SlotSumcheckClosure0.entryLabel n
  rsp := 8
  regs := same (.rdi :: .rsi :: .rdx :: .rcx :: rs)
def toSlM : To where
  stop := .call "free" 3028
  rsp := 8
  regs := same [.r12, .rbp] ++ [(.rdi, .reg .r14)]
def slP : SState := withB [frAl] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [fwV 512 0, fwV 520 1, fwV 528 2, fwV 624 3, fwV 192 4, fwV 200 5, fwV 208 6]))
def toSlP : To where
  stop := .at 3043
  regs := same [.r12, .rbp] ++ [(.r14, .var 1), (.r13, .var 2), (.rdi, .ptr 0 512), (.rsi, .reg .r12), (.rdx, .var 3), (.rcx, .ptr 0 288)]
  words := [(0, 128, .var 0), (0, 288, .var 4), (0, 296, .var 5), (0, 304, .var 6)]
  fr := [(128, 136), (272, 312)]
def toSlQ : To where
  stop := .call "free" 3048
  rsp := 8
  regs := same [.r13, .r14] ++ [(.rdi, .reg .r12)]
/-- The round `r` ends with the half of its slots. -/
def slR' (r : Nat) : SState := vS [] [] [(.rsp, .ptr 0 16), (.r13, .lit (64 * 2 ^ (5 - r)))] [fwV 512 0, fwV 520 1, fwV 528 2, fwV 104 3, fwV 112 4, fwV 120 5]
def toSlR (r : Nat) : To where
  stop := .at (if r = 5 then 3058 else 2748)
  regs := [(.r13, .lit (64 * 2 ^ (5 - r))), (.r14, .reg .r14), (.rcx, .var 0), (.rax, .var 1)] ++ if r = 5 then [(.rbx, .var 3), (.r12, .var 4), (.rbp, .var 5)] else [(.r12, .var 2)]

end

public section

sym_walk kslC := run openCode jumpTargets [2782, 2890] 2782 slC
sym_walk kslE := run openCode jumpTargets [2971] 2910 slE

theorem okslA : (List.range 6).all (fun r ↦ walkOk [2778, 2910] 2748 (slA r) [] [toSlA r]) = true := by decide +kernel
theorem okslB : walkOk [2782] 2778 slB [] [toSlB] = true := by decide +kernel
theorem okslC : ∃ lv, run openCode jumpTargets [2782, 2890] 2782 slC = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSlC 2782 true, toSlC 2890 false].any (·.ok lf)) = true := ⟨_, kslC, by heavy_decide⟩
theorem okslD : walkOk [2778, 2910] 2890 slD [] [toSlD 2778 true, toSlD 2910 false] = true := by decide +kernel
theorem okslE : ∃ lv, run openCode jumpTargets [2971] 2910 slE = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSlE].any (·.ok lf)) = true := ⟨_, kslE, by heavy_decide⟩
theorem okslF : walkOk [] 2971 slS [] [toSlF] = true := by decide +kernel
theorem okslG : walkOk [] 2973 slS [] [toSlG] = true := by decide +kernel
theorem okslT : (match run openCode jumpTargets [2978] 2976 (vS [288] [] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0)] [⟨1, 0, 8, .var 0⟩]) with
  | some lv => lv.all (okTag .rbx 2978)
  | none => false) = true := by decide +kernel
theorem okslH : walkOk [] 2978 slH [] [toSlH] = true := by decide +kernel
theorem okslI : walkOk [3001, 3004] 2997 slI [] [toSlI 3001 false, toSlI 3004 true] = true := by decide +kernel
theorem okslJ : walkOk [] 3001 slS [] [toSlJ] = true := by decide +kernel
theorem okslK : walkOk [3023] 3004 slK [] [toSlK] = true := by decide +kernel
theorem okslL : walkOk [] 3023 slS [] [toSlL 3024 [.r14, .r12, .rbp]] = true := by decide +kernel
theorem okslM : walkOk [3028] 3024 (libS "free" [fwV 128 0]) zero0 [toSlM] = true := by decide +kernel
theorem okslP : walkOk [3043] 3028 slP [] [toSlP] = true := by decide +kernel
theorem okslL2 : walkOk [] 3043 slS [] [toSlL 3044 [.r14, .r13, .r12, .rbp]] = true := by decide +kernel
theorem okslQ : walkOk [2742] 3044 (libS "free") (zeroR .rbp) [toSlQ] = true := by decide +kernel
theorem okslR : (List.range 6).all (fun r ↦ walkOk [2748, 3058] 3048 (slR' r) [] [toSlR r]) = true := by decide +kernel
theorem slot_calls : (2972, some addScalarSym) ∈ callsIn openCode 0 openCode.length ∧ (2975, some addScalarSym) ∈ callsIn openCode 0 openCode.length ∧ (3003, some ProverAsm.Runtime.X64.GrowOneCopies.f192GrowOneSym) ∈ callsIn openCode 0 openCode.length ∧
    (3023, some KeccakGkr.SlotSumcheckClosure0.entryLabel) ∈ callsIn openCode 0 openCode.length ∧ (3043, some KeccakGkr.SlotSumcheckClosure0.entryLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
