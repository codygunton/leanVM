module

public import ProverAsm.Witness.X64.FromCommitted.Tail.Walks
public import ProverAsm.Witness.X64.FromCommitted.Head.Cuts
public meta import ProverAsm.Witness.X64.FromCommitted.Head.Cuts
public meta import ProverAsm.Witness.X64.FromCommitted.Tail.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted

/-!
# `from_committed` up to the tasks: the walks

The walks between the cuts, the checks of their leaves' edges and calls, and the values that the edges give the
ghosts.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Witness.X64.FromCommitted.Tail (jt LF)

set_option Elab.async false

@[expose] public section

/-- The frame's range and the window's in the vector loop, in the scalar one; and `IN_TASK`. -/
def LV : List (Nat × Nat × Nat) := [(0, 0, 224), (11, 0, 256)]
def LS : List (Nat × Nat × Nat) := [(0, 0, 224), (11, 0, 16)]
def LT : List (Nat × Nat × Nat) := [(0, 0, 224), (10, 0, 1)]

/-! ## The ghosts of the edges -/

/-- The shape's instances. -/
def σ22 : List (Nat × Sym) := [(36, .bin .shl .W64 (.lit 1) (.var 4))]

/-- `instances mod 512 ≠ 0`, as a word. -/
def remS : Sym :=
  .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.var 2) (.lit 511)) (.lit 0))) (.lit 1) (.lit 0))

/-- `instances / 512`. -/
def quoS : Sym := .bin .shr .W64 (.var 2) (.lit 9)

/-- `written` and its two parts. -/
def σ29 : List (Nat × Sym) := [(30, .bin .add .W64 remS quoS), (37, remS), (38, quoS)]

/-- The extent's words. -/
def extS : Sym := .bin .mul .W64 (.var 30) (.lit 320000)

/-- No extent: its buffer dangles at `8`. -/
def σ66 : List (Nat × Sym) := [(31, extS), (33, .lit 8)]

/-- No block holds an input: the slots' buffer dangles too. -/
def σZero : List (Nat × Sym) := [(34, .lit 8), (40, .lit 0)]

def σ58 : List (Nat × Sym) := [(31, extS)]

/-- The slots less one, as the code computes them: the least of `written` and `written - 1`. -/
def lessS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.var 37) (.var 38)) (.lit 1)) (.var 30))) (.var 30)
    (.bin .sub .W64 (.bin .add .W64 (.var 37) (.var 38)) (.lit 1))

/-- A slot's length, `12800 · written`. -/
def lenS : Sym := .bin .mul .W64 (.var 30) (.lit 12800)

def σ98 : List (Nat × Sym) := [(39, lenS), (58, lessS)]

/-- To the scalar loop at once. -/
def σ171a : List (Nat × Sym) :=
  [(39, lenS), (48, .var 34), (49, .bin .add .W64 (.lit 8) (.var 34)), (56, .var 33),
    (57, .bin .add .W64 (.var 37) (.var 38))]

/-- The slots that the vector loop fills: a multiple of `16`, at least one left. -/
def vecS : Sym :=
  .bin .sub .W64 (.bin .add .W64 (.var 58) (.lit 1))
    (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))) (.lit 15)) (.lit 0)))
      (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))) (.lit 15)) (.lit 16))

/-- To the vector loop. -/
def σ121a : List (Nat × Sym) :=
  [(48, .var 34), (49, .bin .add .W64 (.lit 192) (.var 34)), (50, .lit 0), (51, .lit 1), (52, .lit 2), (53, .lit 3),
    (54, vecS), (55, vecS)]

/-- The next `16` slots. -/
def σ121 : List (Nat × Sym) :=
  [(48, .bin .add .W64 (.lit 256) (.var 48)), (49, .bin .add .W64 (.lit 256) (.var 49)),
    (50, .bin .add .W64 (.lit 16) (.var 50)), (51, .bin .add .W64 (.lit 16) (.var 51)),
    (52, .bin .add .W64 (.lit 16) (.var 52)), (53, .bin .add .W64 (.lit 16) (.var 53)),
    (54, .bin .add .W64 (.lit 18446744073709551600) (.var 54))]

/-- From the vector loop to the scalar one. -/
def σ171b : List (Nat × Sym) :=
  [(48, .bin .add .W64 (.var 34) (.bin .shl .W64 (.var 55) (.lit 4))),
    (49, .bin .add .W64 (.lit 8) (.bin .add .W64 (.var 34) (.bin .shl .W64 (.var 55) (.lit 4)))),
    (56, .bin .add .W64 (.var 33) (.bin .mul .W64 (.var 55) (.lit 102400))),
    (57, .bin .sub .W64 (.bin .add .W64 (.var 37) (.var 38)) (.var 55))]

/-- The next slot. -/
def σ171 : List (Nat × Sym) :=
  [(48, .bin .add .W64 (.lit 16) (.var 48)), (49, .bin .add .W64 (.lit 16) (.var 49)),
    (56, .bin .add .W64 (.lit 102400) (.var 56)), (57, .bin .sub .W64 (.var 57) (.lit 1))]

/-- The slots are filled. -/
def σ181 : List (Nat × Sym) := [(40, .var 30)]

/-- `IN_TASK`'s address. -/
def σEnd : List (Nat × Sym) := [(42, itS)]

/-! ## The walks -/

sym_walk w0 := run code jt cuts h0.i h0.S
sym_walk w22 := run code jt cuts h22.i h22.S
sym_walk w29 := run code jt cuts h29.i h29.S
sym_walk w58 := run code jt cuts h58.i h58.S
sym_walk w66 := run code jt cuts h66.i h66.S
sym_walk w76 := run code jt cuts h76.i h76.S
sym_walk w98 := run code jt cuts h98.i h98.S
sym_walk w121 := run code jt cuts h121.i h121.S
sym_walk w171 := run code jt cuts h171.i h171.S
sym_walk w181 := run code jt cuts h181.i h181.S
sym_walk w198 := run code jt cuts h198.i h198.S
sym_walk w323 := run code jt cuts h323.i h323.S
sym_walk wS604 := run code jt [] 604 stopS
sym_walk wS608 := run code jt [] 608 stopS

theorem chk_0 : edgeOk2 σ22 h0 h22 11 w0.S1 LF = true ∧ writesWithin w0.S1 LF = true := by decide +kernel

theorem chk_22 : edgeOk2 σ29 h22 h29 11 w22.S0 [] = true := by decide +kernel

theorem chk_29 : edgeOk2 σ66 h29 h66 11 w29.S1 LF = true ∧
    w29.S2.reg .rsp = some (.ptr 0 0) ∧ w29.S2.reg .rdi = some (.bin .mul .W64 extS (.lit 8)) ∧
    writesWithin w29.S2 LF = true ∧ callOk2 σ58 [(.rax, 33)] [] h29 h58 11 w29.S2 LF [] [] = true := by decide +kernel

theorem chk_58 : w58.S0.reg .rsp = some (.ptr 0 8) ∧ edgeOk2 [] h58 h66 11 w58.S1 LF = true := by decide +kernel

theorem chk_66 : edgeOk2 σZero h66 h181 11 w66.S0 LF = true ∧
    w66.S1.reg .rsp = some (.ptr 0 0) ∧ w66.S1.reg .rdi = some (.bin .shl .W64 (.var 30) (.lit 4)) ∧
    writesWithin w66.S1 LF = true ∧ callOk2 [] [(.rax, 34)] [] h66 h76 11 w66.S1 LF [] [] = true := by decide +kernel

theorem chk_76 : w76.S0.reg .rsp = some (.ptr 0 8) ∧ edgeOk2 σ98 h76 h98 11 w76.S1 LF = true ∧
    edgeOk2 σ171a h76 h171 11 w76.S2 LF = true := by decide +kernel

theorem chk_98 : edgeOk2 σ121a h98 h121 11 w98.S0 [] = true := by decide +kernel

theorem chk_121 : edgeOk2 σ121 h121 h121 11 w121.S0 LV = true ∧ edgeOk2 σ171b h121 h171 11 w121.S1 LV = true := by
  decide +kernel

theorem chk_171 : edgeOk2 σ171 h171 h171 11 w171.S1 LS = true ∧ edgeOk2 σ181 h171 h181 11 w171.S2 LS = true := by
  decide +kernel

theorem chk_181 : w181.S0.reg .rsp = some (.ptr 0 0) ∧
    w181.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    writesWithin w181.S0 LF = true ∧ callOk2 [] [(.rax, 41)] [] h181 h198 11 w181.S0 LF [] [] = true := by
  decide +kernel

theorem chk_198 : edgeOk2 σEnd h198 h323 11 w198.S0 LT = true ∧ edgeOk2 σEnd h198 h323 11 w198.S1 LT = true ∧
    edgeOk2 σEnd h198 h213 11 w198.S1 LT = true := by decide +kernel

theorem chk_323 : writesWithin w323.S0 [] = true ∧ w323.S0.reg .rsp = some (.ptr 0 8) ∧
    w323.S0.reg .r15 = some (.var 30) ∧
    writesWithin w323.S1 LF = true ∧ w323.S1.reg .rsp = some (.ptr 0 0) ∧ w323.S1.reg .rdi = some (.ptr 0 128) ∧
    w323.S1.reg .rsi = some (.lit 0) ∧ w323.S1.reg .rdx = some (.var 30) := by decide +kernel

/-- The trampoline's call writes only its return address. -/
theorem chk_323c : writesWithin w323.S1 [(0, 0, 8)] = true ∧ w323.S1.reg .r15 = some (.var 30) ∧ w323.S0.mem = [] := by decide +kernel

/-- `x` from its two halves, as a blend of dwords gives it. -/
def joinS (x : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))

/-- `ext + 102400 · v` for the lane `v` at ghost `j`, by two products of dwords. -/
def mulS (j : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.bin .and .W64 (.var j) (.lit 4294967295)) (.lit 102400)) (.var 33))
    (.bin .shl .W64 (.bin .mul .W64 (.bin .and .W64 (.bin .shr .W64 (.var j) (.lit 32)) (.lit 4294967295))
      (.lit 102400)) (.lit 32))

/-- The address and the length of slot `q` of the `16` that an iteration writes. -/
def slotS (q : Nat) : Sym :=
  let b := if q / 4 = 0 then mulS (50 + q % 4) else .bin .add .W64 (mulS (50 + q % 4)) (.lit (409600 * (q / 4)))
  if q % 4 < 2 then b else joinS b

def lenQ (q : Nat) : Sym := if q % 4 < 2 then .var 39 else joinS (.var 39)

theorem mem_121 : ∀ S ∈ [w121.S0, w121.S1], ∀ q < 16, ∀ i < 8,
    findWrite 11 (16 * q + i) S.mem = some (slotS q, i) ∧
      findWrite 11 (16 * q + 8 + i) S.mem = some (lenQ q, i) := by decide +kernel

theorem mem_171 : ∀ S ∈ [w171.S1, w171.S2], ∀ i < 8,
    findWrite 11 (0 + i) S.mem = some (.var 56, i) ∧ findWrite 11 (8 + i) S.mem = some (.var 39, i) := by
  decide +kernel

end

end ProverAsm.Witness.X64.FromCommitted.Head
