module

public import ProverX64V3Clmul.Whir.JoinBytes.Checks
import all ProverX64V3Clmul.Whir.JoinBytes.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public import ProverX64V3Clmul.Whir.JoinBytes.Contract
import ProverAsm.Heavy

/-!
# `Vec<u8>::from_iter` of the opening's tokens: the edges' checks
-/

namespace ProverX64V3Clmul.Whir.JoinBytes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-- The bytes of the first token after its first byte, as the code counts them. -/
def sbS : Sym := .bin .sub .W64 (.bin .add .W64 (.var 26) (.var 35)) (.bin .add .W64 (.var 26) (.lit 1))
def zS : Sym := .ite (.not (.cmp .addC .W64 (.lit 0) sbS)) (.bin .add .W64 sbS (.lit 1)) (.bin .add .W64 (.lit 18446744073709551615) (.lit 1))
def mS : Sym := .ite (.not (.cmp .eq .W64 zS (.lit 0))) zS (.lit 18446744073709551615)
/-- The new vector's first capacity. -/
def capS : Sym := .ite (.not (.cmp .ult .W64 mS (.lit 9))) mS (.lit 8)
/-- The place of the token before. -/
def dn (j : Nat) : Sym := .bin .add .W64 (.lit 18446744073709551592) (.var j)
/-- A byte as a register has it. -/
def byS (r : Nat) : Sym := .un (.zext .W8) .W32 (.load r 0 1)

def s0 : List (Nat × Sym) := [(24, capS), (27, .bin .add .W64 (.var 26) (.lit 1)), (29, .bin .add .W64 (.var 26) (.var 35)), (30, .bin .add .W64 (.var 34) (.lit 18446744073709551592)), (36, byS 4)]
def s1 : List (Nat × Sym) := [(25, .lit 1), (31, .load 4 72 8), (32, .load 4 88 8)]
def s2 : List (Nat × Sym) := [(30, .bin .add .W64 (dn 30) (.lit 24))]
def s3 : List (Nat × Sym) := [(30, .bin .add .W64 (dn 30) (.lit 24)), (38, dn 30)]
def s4 : List (Nat × Sym) := [(27, .bin .add .W64 (.var 27) (.lit 1)), (36, byS 3), (37, .bin .add .W64 (.var 23) (.var 25))]
def s5 : List (Nat × Sym) := [(27, .bin .add .W64 (.var 27) (.lit 1)), (36, byS 3)]
def s6 : List (Nat × Sym) := [(37, .bin .add .W64 (.var 23) (.var 25))]
def s7 : List (Nat × Sym) := [(25, .bin .add .W64 (.var 25) (.lit 1))]
def s8 : List (Nat × Sym) := [(30, .bin .add .W64 (.lit 24) (.var 38))]
def s9 : List (Nat × Sym) := [(26, .load 3 8 8), (27, .load 3 8 8), (28, .load 3 0 8), (29, .bin .add .W64 (.load 3 8 8) (.load 3 16 8)), (30, .bin .add .W64 (dn 38) (.lit 24))]

theorem e0a : callC 256 s0 [(.rax, 23)] c0 c120 w0.S3 [(5, 0, 96)] [] = true := by decide +kernel
theorem e0b : callC 256 s0 [(.rax, 23)] c0 c120 w0.S5 [(5, 0, 96)] [] = true := by decide +kernel
theorem e120 : edgeC 256 [] c120 c122 w120.S1 = true := by decide +kernel
theorem e122 : edgeC 256 s1 c122 c160 w122.S1 [(3, 0, 1)] = true := by decide +kernel
theorem e160 : edgeC 256 s2 c160 c217 w160.S1 = true := by decide +kernel
theorem f160 : callC 256 s3 [] c160 c175 w160.S3 [] [] = true := by decide +kernel
theorem e217 : edgeC 256 s4 c217 c152 w217.S0 = true := by decide +kernel
theorem f217 : callC 256 s5 [] c217 c259 w217.S2 [] [(0, 56, 72)] [(0, 56, 24), (0, 64, 23)] = true := by decide +kernel
theorem e259 : edgeC 256 s6 c259 c152 w259.S0 = true := by decide +kernel
theorem e152 : edgeC 256 s7 c152 c160 w152.S0 [(3, 0, 1)] = true := by decide +kernel
theorem e175a : edgeC 256 s8 c175 c194 w175.S0 = true := by decide +kernel
theorem e175b : edgeC 256 [] c175 c178 w175.S1 = true := by decide +kernel
theorem e178 : edgeC 256 s9 c178 c217 w178.S1 = true := by decide +kernel
theorem f194 : callC 256 [] [] c194 c421 w194.S2 [] [] = true := by decide +kernel
theorem x421 : exitOk 256 c421.toCut w421.S0 (.var 16) [(0, 0, 256), (3, 0, 24)] = true := by decide +kernel

theorem r0 : ∀ S ∈ [w0.S3, w0.S5], S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some capS := by decide +kernel
theorem r160 : w160.S3.reg .rsp = some (.ptr 0 0) ∧ w160.S3.reg .rdi = some (.var 26) := by decide +kernel
theorem r217 : w217.S2.reg .rsp = some (.ptr 0 0) ∧ w217.S2.reg .rdi = some (.ptr 0 56) ∧ w217.S2.reg .rsi = some (.var 25) ∧ w217.S2.reg .rcx = some (.lit 1) ∧ w217.S2.reg .r8 = some (.lit 1) := by decide +kernel
theorem r194 : w194.S2.reg .rsp = some (.ptr 0 0) ∧ w194.S2.reg .rdi = some (.var 20) := by decide +kernel
theorem r120 : w120.S0.reg .rdi = some (.lit 1) := by decide +kernel
theorem m122 : findWrite 3 0 w122.S1.mem = some (.un .trunc .W8 (.var 36), 0) := by decide +kernel
theorem m152 : findWrite 3 0 w152.S0.mem = some (.un .trunc .W8 (.var 36), 0) := by decide +kernel
theorem m421 : ∀ t < 8, findWrite 3 (0 + t) w421.S0.mem = some (.var 24, t) ∧ findWrite 3 (8 + t) w421.S0.mem = some (.var 23, t) ∧ findWrite 3 (16 + t) w421.S0.mem = some (.var 25, t) := by decide +kernel
/-- The bytes that are left of the token, as the code counts them. -/
def lfS : Sym := .bin .sub .W64 (.var 29) (.bin .add .W64 (.var 27) (.lit 1))
def nxS : Sym := .ite (.cmp .addC .W64 (.lit 0) lfS) (.bin .add .W64 (.lit 18446744073709551615) (.lit 1)) (.bin .add .W64 lfS (.lit 1))
def adS : Sym := .ite (.cmp .eq .W64 nxS (.lit 0)) (.lit 18446744073709551615) nxS
theorem a217 : w217.S2.reg .rdx = some adS := by decide +kernel
theorem k217 : ∀ t < 8, findWrite 0 (56 + t) w217.S2.mem = none ∧ findWrite 0 (64 + t) w217.S2.mem = none := by decide +kernel

end

end ProverX64V3Clmul.Whir.JoinBytes
