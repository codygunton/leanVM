module

public import ProverX64V3Clmul.Whir.EvalSk.Checks
import all ProverX64V3Clmul.Whir.EvalSk.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
public import ProverAsm.Commit.X64.StandardMul
import ProverAsm.Heavy

/-!
# `eval_sk_at_vks`: the edges' checks

`eI…`: the kernel's check that a path's state is the next cut's. `rI…`, `fI…`: a register, or a word that the path writes.
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Commit.X64.Standard (lutLanes idxT maskT)

set_option Elab.async false

@[expose] public section

/-- `n - 1`. -/
def nm : Sym := .bin .add .W64 (.var 4) (.lit 18446744073709551615)
/-- The limits of the loops by 16 and by 4. -/
def m16 : Sym := .bin .and .W64 nm (.lit 18446744073709551600)
def m4 : Sym := .bin .and .W64 (.var 24) (.lit 18446744073709551612)
def av (j n : Nat) : Sym := .bin .add .W64 (.var j) (.lit n)
def va (n j : Nat) : Sym := .bin .add .W64 (.lit n) (.var j)
/-- The address of word `i` of the buffer at `b`. -/
def wd (b : Nat) (i : Sym) : Sym := .bin .add .W64 (.var b) (.bin .mul .W64 i (.lit 8))

/-- A lane of `2 ^ v`. -/
def sl (v : Sym) : Sym := .ite (.cmp .ult .W64 (.bin .and .W64 v (.lit 63)) (.lit 64)) (.bin .shl .W64 (.lit 1) (.bin .and .W64 v (.lit 63))) (.lit 0)

/-- The product's lookup. -/
def sh (a b : Sym) : Sym := shufLaneSym lutLanes [maskT (idxT a b), maskT (idxT a b)] 0

/-- `next_s(s, v) = s·s + v·s`, as the code has it. -/
def nxS (v s : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .clmul .W64 s s) (.bin .clmul .W64 (.bin .clmulhi .W64 s s) (.lit 27))) (.bin .clmul .W64 v s))
    (.bin .clmul .W64 (.bin .clmulhi .W64 v s) (.lit 27))) (.bin .xor .W64 (sh s s) (sh v s))

theorem e0 : callC 64 [] [(.rax, 19)] c0 c13 w0.S0 [] [] = true := by decide +kernel
theorem r0a : w0.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r0b : w0.S0.reg .rdi = some (.bin .add .W64 b8 (.lit 8)) := by decide +kernel
theorem r0c : c13.S.reg .rsp = some (.ptr 0 (8 : Nat)) := by decide +kernel
theorem e13a : edgeC 64 [] c13 c232 w13.S0 = true := by decide +kernel
theorem r232 : w232.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem e13b : edgeC 64 [(24, n1)] c13 c36 w13.S1 = true := by decide +kernel
theorem e13c : edgeC 64 [(22, wd 19 (.var 4))] c13 c19 w13.S1 = true := by decide +kernel
theorem e19 : callC 64 [] [] c19 c24 w19.S0 [] [(13, 0, 8), (14, 0, 0)] = true := by decide +kernel
theorem r19a : w19.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r19b : w19.S0.reg .rdi = some (.var 19) := by decide +kernel
theorem r19c : w19.S0.reg .rdx = some (.bin .add .W64 b8 (.lit 0)) := by decide +kernel
theorem e24 : callC 64 [] [(.rax, 20)] c24 c29 w24.S0 [(13, 0, 8), (14, 0, 8)] [] = true := by decide +kernel
theorem r24a : w24.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r24b : w24.S0.reg .rdi = some b8 := by decide +kernel
theorem r24c : c29.S.reg .rsp = some (.ptr 0 (8 : Nat)) := by decide +kernel
theorem e29a : edgeC 64 [] c29 c236 w29.S0 = true := by decide +kernel
theorem r236 : w236.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem e29b : edgeC 64 [] c29 c49 w29.S1 = true := by decide +kernel
theorem e29c : edgeC 64 [(23, .lit 0), (30, .var 20)] c29 c131 w29.S2 = true := by decide +kernel
theorem k29b : ∀ i < 8, findWrite 13 (0 + i) w29.S1.mem = none := by decide +kernel
theorem k29c : ∀ i < 8, findWrite 13 (0 + i) w29.S2.mem = none := by decide +kernel
theorem e49a : edgeC 64 [(23, m16), (24, nm), (25, .lit 0), (26, .lit 1), (27, .lit 2), (28, .lit 3), (29, .lit 4), (30, .var 20)] c49 c76 w49.S0 = true := by decide +kernel
theorem e49b : edgeC 64 [(23, .lit 0), (24, nm), (25, .lit 1)] c49 c100 w49.S1 = true := by decide +kernel
theorem e49c : edgeC 64 [(23, .lit 0), (24, .lit 1), (30, .var 20)] c49 c123 w49.S2 = true := by decide +kernel
theorem e76a : edgeC 64 [(25, va 16 25), (26, av 26 16), (27, av 27 16), (28, av 28 16), (29, av 29 16), (30, wd 20 (va 16 25))] c76 c76 w76.S0 [(13, 0, 128)] = true := by decide +kernel
theorem e76b : edgeC 64 [(30, wd 20 (.var 23))] c76 c131 w76.S1 [(13, 0, 128)] = true := by decide +kernel
theorem e76c : edgeC 64 [(24, av 23 1), (30, wd 20 (.var 23))] c76 c123 w76.S2 [(13, 0, 128)] = true := by decide +kernel
theorem e76d : edgeC 64 [(25, av 23 1)] c76 c100 w76.S2 [(13, 0, 128)] = true := by decide +kernel
/-- The lane and the offset of word `j` of a pass by 16. -/
def s16 (j : Nat) : Sym := sl (if j < 4 then .var (26 + j) else av (26 + j % 4) (4 * (j / 4)))
theorem f76a : ∀ j < 16, ∀ t < 8, findWrite 13 (8 * j + t) w76.S0.mem = some (s16 j, t) := by decide +kernel
theorem f76b : ∀ j < 16, ∀ t < 8, findWrite 13 (8 * j + t) w76.S1.mem = some (s16 j, t) := by decide +kernel
theorem f76c : ∀ j < 16, ∀ t < 8, findWrite 13 (8 * j + t) w76.S2.mem = some (s16 j, t) := by decide +kernel
theorem e100 : edgeC 64 [(23, m4), (25, .var 23), (26, .var 25), (27, av 25 1), (28, av 25 2), (29, av 25 3), (30, wd 20 (.var 23))] c100 c112 w100.S0 = true := by decide +kernel
theorem e112a : edgeC 64 [(25, va 4 25), (26, av 26 4), (27, av 27 4), (28, av 28 4), (29, av 29 4), (30, wd 20 (va 4 25))] c112 c112 w112.S0 [(13, 0, 32)] = true := by decide +kernel
theorem e112b : edgeC 64 [(30, wd 20 (.var 23))] c112 c131 w112.S1 [(13, 0, 32)] = true := by decide +kernel
theorem e112c : edgeC 64 [(24, av 23 1), (30, wd 20 (.var 23))] c112 c123 w112.S1 [(13, 0, 32)] = true := by decide +kernel
theorem f112a : ∀ j < 4, ∀ t < 8, findWrite 13 (8 * j + t) w112.S0.mem = some (sl (.var (26 + j)), t) := by decide +kernel
theorem f112b : ∀ j < 4, ∀ t < 8, findWrite 13 (8 * j + t) w112.S1.mem = some (sl (.var (26 + j)), t) := by decide +kernel
theorem e123a : edgeC 64 [(23, av 23 1), (24, av 24 1), (30, wd 20 (av 23 1))] c123 c123 w123.S0 [(13, 0, 8)] = true := by decide +kernel
theorem e123b : edgeC 64 [(23, av 23 1), (30, wd 20 (av 23 1))] c123 c131 w123.S0 [(13, 0, 8)] = true := by decide +kernel
theorem f123 : ∀ t < 8, findWrite 13 (0 + t) w123.S0.mem = some (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.var 24)), t) := by decide +kernel
theorem e131 : edgeC 64 [(24, .var 4), (25, .lit 0), (30, .var 19), (33, av 23 1)] c131 c148 w131.S0 [(13, 0, 8)] = true := by decide +kernel
theorem f131 : ∀ t < 8, findWrite 13 (0 + t) w131.S0.mem = some (.bin .shl .W64 (.lit 1) (.var 4), t) := by decide +kernel
theorem e148a : edgeC 64 [(25, av 25 1)] c148 c144 w148.S3 [(14, 8, 16)] = true := by decide +kernel
theorem e148b : edgeC 64 [(25, av 25 1), (30, .var 20), (31, .load 14 0 8), (32, .bin .sub .W64 (.var 24) (.lit 1)), (21, .lit 0)] c148 c178 w148.S4 [(14, 8, 16)] = true := by decide +kernel
theorem f148a : ∀ t < 8, findWrite 14 (8 + t) w148.S3.mem = some (nxS (.load 14 0 8) (.load 13 0 8), t) := by decide +kernel
theorem f148 : ∀ t < 8, findWrite 14 (8 + t) w148.S4.mem = some (nxS (.load 14 0 8) (.load 13 0 8), t) := by decide +kernel
theorem e178a : edgeC 64 [(21, av 21 1), (30, wd 20 (av 21 1))] c178 c178 w178.S1 [(13, 0, 8)] = true := by decide +kernel
theorem e178b : edgeC 64 [] c178 c144 w178.S1 [(13, 0, 8)] = true := by decide +kernel
theorem f178 : ∀ t < 8, findWrite 13 (0 + t) w178.S1.mem = some (nxS (.var 31) (.load 13 8 8), t) := by decide +kernel
theorem e144a : edgeC 64 [] c144 c200 w144.S0 = true := by decide +kernel
theorem e144b : edgeC 64 [(24, .bin .sub .W64 (.var 24) (.lit 1)), (30, wd 19 (.var 25))] c144 c148 w144.S0 = true := by decide +kernel
theorem e200 : tailOk 64 c200 w200.S0 [(13, 0, 24)] = true := by decide +kernel
theorem r200 : w200.S0.reg .rdi = some (.var 20) := by decide +kernel
theorem f200a : ∀ t < 8, findWrite 13 (0 + t) w200.S0.mem = some (n1, t) := by decide +kernel
theorem f200b : ∀ t < 8, findWrite 13 (8 + t) w200.S0.mem = some (.var 19, t) := by decide +kernel
theorem f200c : ∀ t < 8, findWrite 13 (16 + t) w200.S0.mem = some (n1, t) := by decide +kernel
theorem e36 : exitOk 64 c36.toCut w36.S0 (.var 16) [(0, 0, 64), (13, 0, 8), (14, 0, 24)] = true := by decide +kernel
theorem f36a : ∀ t < 8, findWrite 14 (0 + t) w36.S0.mem = some (.var 24, t) := by decide +kernel
theorem f36b : ∀ t < 8, findWrite 14 (8 + t) w36.S0.mem = some (.var 19, t) := by decide +kernel
theorem f36c : ∀ t < 8, findWrite 14 (16 + t) w36.S0.mem = some (.lit 1, t) := by decide +kernel
theorem f36d : ∀ t < 8, findWrite 13 (0 + t) w36.S0.mem = some (.lit 1, t) := by decide +kernel

end

end ProverX64V3Clmul.Whir.EvalSk
