module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# `open`: the walks from the end of the rounds to the return (x86-64)

Directives `3058` to `3209`: the last weights are freed, the `64` slices are sent, the two points are joined in a new block, the result is written, and what is left is freed.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (addScalarSym)
open ProverX64V3Clmul.Trace (writesIn)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The register `r` is `0`. -/
def zeroR (r : Reg64) : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0), true)]

/-- To `free` of the weights. -/
def toEnA : To where
  stop := .call "free" 3065
  rsp := 8
  regs := same [.rbx, .rbp, .r12, .r13] ++ [(.rdi, .reg .rax)]
  words := [(0, 24, .reg .r14)]
  fr := [(24, 32)]
def enB : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.r13, .lit 64)] [fwV 24 0]))
def toEnB : To where
  stop := .at 3071
  regs := same [.rbx, .rbp, .r12] ++ [(.r13, .lit 64), (.r14, .lit 1536), (.r15, .var 0)]
def enC : SState := vS [] [] [(.rsp, .ptr 0 16)] [fwV 376 0]
/-- To `add_scalar`. -/
def toEnC : To where
  stop := .call addScalarSym 3076
  rsp := 8
  regs := same [.rbx, .rbp, .r12, .r13, .r14, .r15] ++ [(.rdi, .var 0), (.rsi, .reg .r15)]
def enD (i : Nat) : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.r14, .lit (1536 - 24 * i))] []))
def toEnD (i : Nat) : To where
  stop := .at (if i = 63 then 3079 else 3071)
  regs := same [.rbx, .rbp, .r12, .r13] ++ [(.r14, .lit (1536 - 24 * (i + 1))), (.r15, .bin .add .W64 (.lit 24) (.reg .r15))]
def enE : SState := vS [] [] [(.rsp, .ptr 0 16), (.r13, .lit 64), (.rbp, .lit 6)] [fwV 384 0, fwV 96 1, fwV 136 2, fwV 800 3]

/-- `24` times a term, as `lea` makes it. -/
def t24 (v : Sym) : Sym := .bin .add .W64 (.bin .mul .W64 v (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 v (.lit 8)) (.lit 2))
/-- The joined point's length. -/
def enN : Sym := .bin .add .W64 (.var 2) (.lit 6)
/-- To `__rust_alloc` of the joined point. -/
def toEnE : To where
  stop := .call rustAllocLabel 3111
  rsp := 8
  regs := same [.rbx, .r12] ++ [(.rbp, .lit 8), (.r14, enN), (.rdi, t24 enN), (.rsi, .lit 8)]
  words := [(0, 80, .lit 6), (0, 480, .lit 64)]
  fr := [(272, 320), (480, 488), (80, 88)]
/-- The length is above the bound, or the size is `0`. -/
def enEd : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (t24 enN) (t24 enN)) (.lit 0), true), (.or (.cmp .ult .W64 enN (.var 3)) (.cmp .eq .W64 enN (.var 3)), false)]
def enF : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] []))
def enFd : List (SBool × Bool) := [(.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)), false)]
def toEnF : To where
  stop := .at 3128
  regs := same [.rbx, .r12, .r14] ++ [(.r15, .reg .rax)]
/-- To the copy of the steps' point. -/
def toEnG : To where
  stop := .call "memcpy" 3146
  rsp := 8
  regs := same [.rbx, .r14, .r15] ++ [(.rbp, .reg .r12), (.r13, .lit 0), (.r12, .var 0), (.rdi, .reg .r15), (.rsi, .var 1), (.rdx, t24 (.var 0))]
  words := [(0, 192, .reg .r14), (0, 200, .reg .r15)]
  fr := [(192, 216)]
/-- The joined point has room. -/
def enGd : List (SBool × Bool) := [(.and (.not (.cmp .ult .W64 (.var 0) (.reg .r14))) (.not (.cmp .eq .W64 (.var 0) (.reg .r14))), true)]
def enI : SState := vS [8] [1] [(.rsp, .ptr 0 16), (.r13, .lit 0), (.r14, .reg .r14)] [⟨1, 0, 8, .label "memcpy"⟩, ⟨0, 80, 8, .lit 6⟩] [] [(.label "memcpy@GOTPCREL", 1, 0)]

def enId : List (SBool × Bool) := [(.and (.not (.cmp .ult .W64 (.lit 6) (.bin .sub .W64 (.reg .r14) (.reg .r12)))) (.not (.cmp .eq .W64 (.lit 6) (.bin .sub .W64 (.reg .r14) (.reg .r12)))), true)]
/-- To the copy of the slots' point. -/
def toEnI : To where
  stop := .call "memcpy" 3164
  rsp := 8
  regs := same [.rbx, .r15] ++ [(.r14, .reg .rbp), (.r12, .lit 6), (.r13, .reg .r12), (.rdi, .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 8))), (.rsi, .reg .rbp), (.rdx, .lit 144)]
  fr := [(208, 216)]
/-- The result is region `2`. -/
def enH : SState := vS [8, 48] [1] [(.rsp, .ptr 0 16), (.r12, .lit 6)] [⟨1, 0, 8, .label "free"⟩, ⟨0, 808, 8, .ptr 2 0⟩, fwV 384 0, fwV 96 1, fwV 192 2, fwV 200 3, fwV 128 4, fwV 24 5, fwV 480 6] [] [(.label "free@GOTPCREL", 1, 0)]
/-- The result is written; to `free` of the steps' point. -/
def toEnH : To where
  stop := .call "free" 3181
  rsp := 8
  regs := same [.rbx, .r14] ++ [(.rdi, .var 1)]
  words := [(2, 0, .var 2), (2, 8, .var 3), (2, 16, .bin .add .W64 (.lit 6) (.reg .r13)), (2, 24, .var 4), (2, 32, .var 5), (2, 40, .var 6)]
  fr := [(208, 216)]
  hp := [(2, [(0, 48)])]
/-- To `free` of the slots' point. -/
def toEnJ : To where
  stop := .call "free" 3186
  rsp := 8
  regs := [(.rdi, .reg .r14)]

/-- The stack from the frame's base to the return address. -/
def enR : SState := initRo [] [896] [(.rsp, .ptr 0 16)] [] [] []
/-- The return: the saved registers and RSP. -/
def okRet (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.load 0 888 8)) && decide (lf.conds = []) && writesIn [] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 896)) &&
    [(Reg64.rbx, 840), (.r12, 848), (.r13, 856), (.r14, 864), (.r15, 872), (.rbp, 880)].all fun p ↦ decide (lf.S.reg p.1 = some (.load 0 p.2 8))

end

public section

theorem okenA : walkOk [3065] 3058 (libS "free") (zeroR .rcx) [toEnA] = true := by decide +kernel
theorem okenB : walkOk [3071, 3079] 3065 enB [] [toEnB] = true := by decide +kernel
theorem okenC : walkOk [] 3071 enC [] [toEnC] = true := by decide +kernel
theorem okenE : walkOk [3096, 3125] 3079 enE enEd [toEnE] = true := by decide +kernel
theorem okenF : walkOk [3096, 3128] 3111 enF enFd [toEnF] = true := by decide +kernel
theorem okenG : walkOk [3728] 3128 (libS "memcpy" [fwV 136 0, fwV 96 1]) enGd [toEnG] = true := by decide +kernel
theorem okenI : walkOk [3739] 3146 enI enId [toEnI] = true := by decide +kernel
theorem okenH : walkOk [3181] 3164 enH zero0 [toEnH] = true := by decide +kernel
theorem okenJ : walkOk [3186] 3181 (libS "free") (zeroR .rbx) [toEnJ] = true := by decide +kernel
theorem okenK : walkOk [3191] 3186 (libS "free" [fwV 504 0, fwV 144 1]) zero0 [toFree 3191 (same [])] = true := by decide +kernel
theorem okenL : walkOk [3196] 3191 (libS "free" [fwV 152 0, fwV 56 1]) zero0 [toFree 3196 (same [])] = true := by decide +kernel
theorem okenM : walkOk [3201] 3196 (libS "free" [fwV 672 0, fwV 680 1]) zero0 [toFree 3201 (same [])] = true := by decide +kernel
theorem okenR : (match run openCode jumpTargets [] 3201 enR with | some [lf] => okRet lf | _ => false) = true := by decide +kernel
theorem okenErr : walkOk [] 3111 (vS [] [] ((.rsp, .ptr 0 16) :: (.rax, .lit 0) :: [(.rbp, .lit 8)]) []) [] [toErr 3101 8] = true := by decide +kernel
theorem call3075 : (3075, some addScalarSym) ∈ callsIn openCode 0 openCode.length := by decide +kernel
theorem call3110 : (3110, some rustAllocLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel

/-- `24` times a number. -/
theorem t24_eval [Kraken.Labels] {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) : (t24 v).eval env = BitVec.ofNat 64 (24 * n) := by
  unfold t24
  simp only [ev_bin, ev_lit, h]
  rw [ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply]
  rw [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem okenD : (List.range 64).all (fun i ↦ walkOk [3071, 3079] 3076 (enD i) [] [toEnD i]) = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
