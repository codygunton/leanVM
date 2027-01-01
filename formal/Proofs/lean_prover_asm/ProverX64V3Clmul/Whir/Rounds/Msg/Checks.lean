module

public import ProverX64V3Clmul.Whir.Rounds.Msg.Walks
public import ProverX64V3Clmul.Whir.Slots.Vals
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import ProverX64V3Clmul.Whir.ChunkWalk.Words
import all ProverX64V3Clmul.Whir.Rounds.Msg.Walks

/-!
# `round_msg_lsb`: the checks of its edges (x86-64)

`s…` are the next cut's ghosts at a walk's leaf, `k…` the check of the edge, `v…` the values of the ghosts that the proof names.
-/

namespace ProverX64V3Clmul.Whir.Rounds.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Slots (valsC accC same)
open ProverX64V3Clmul.Whir.ChunkWalk (redV redG sh2 shN)
open ProverX64V3Clmul.KeccakGkr.RowsSums (mkσG)

set_option Elab.async false

public section

@[expose] section

def add (a b : Sym) : Sym := .bin .add .W64 a b
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b
/-- The threads, and their slots' bytes. -/
def thrS : Sym := add (.load 1 8 8) (.load 1 0 8)
def sizeS : Sym := .bin .shl .W64 thrS (.lit 7)
def tasksS : Sym := .bin .shr .W64 (add (.var 3) (.lit 2047)) (.lit 11)
/-- The end of a piece. -/
def endS : Sym := .ite (.cmp .ult .W64 (.var 3) (.var 42)) (.var 3) (.var 42)
def lenS : Sym := add (.var 43) endS

noncomputable def s0a : List (Nat × Sym) := mkσG 23 c47 w0.S4
noncomputable def s0b : List (Nat × Sym) := [(23, .load 1 0 8), (24, .load 1 8 8), (26, tasksS), (27, sizeS), (28, thrS)]
noncomputable def s47 : List (Nat × Sym) := [(49, add (.var 44) (.lit 2048))]
noncomputable def s76a : List (Nat × Sym) := mkσG 23 c47 w76.S0
noncomputable def s76b : List (Nat × Sym) := mkσG 23 c483 w76.S1
noncomputable def s195a : List (Nat × Sym) := (35, .var 29) :: mkσG 23 c213 w195.S1
noncomputable def s195b : List (Nat × Sym) := (39, .var 29) :: mkσG 23 c230 w195.S2
noncomputable def s213a : List (Nat × Sym) := (35, add (.var 35) (.lit 512)) :: mkσG 23 c213 w213.S0
/-- The first of the rest. -/
def restS : Sym := add (.var 29) (.bin .shl .W64 (add (.lit 4) (.var 31)) (.lit 7))
noncomputable def s213b : List (Nat × Sym) := (39, restS) :: mkσG 23 c230 w213.S2
noncomputable def s230 : List (Nat × Sym) := (39, add (.var 39) (.lit 128)) :: mkσG 23 c230 w230.S0
noncomputable def s245 : List (Nat × Sym) := [(41, itS)]
noncomputable def s373 : List (Nat × Sym) := (45, .var 29) :: mkσG 26 c401 w373.S1
noncomputable def s401a : List (Nat × Sym) := (45, add (.var 45) (.lit 128)) :: mkσG 26 c401 w401.S0
noncomputable def s401b : List (Nat × Sym) := (45, add (.var 45) (.lit 128)) :: mkσG 26 c401 w401.S1
noncomputable def s401c : List (Nat × Sym) := mkσG 26 c457 w401.S0
noncomputable def s401d : List (Nat × Sym) := mkσG 26 c457 w401.S1
noncomputable def s472 : List (Nat × Sym) := mkσG 26 c483 w472.S0

/-- The sums that `adjacent_dots` leaves. -/
def resW : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (0, 240 + 8 * i, 50 + i)
def outL : List (Nat × Nat × Nat) := [(0, 240, 336)]
/-- `posix_memalign`'s answer. -/
def resM : List (Nat × Nat × Nat) := [(0, 240, 29)]
def ansL : List (Nat × Nat × Nat) := [(0, 240, 248)]
def limT : List (Nat × Nat × Nat) := [(4, 0, 1)]
def limZ : List (Nat × Nat × Nat) := [(6, 0, 512)]
def limO : List (Nat × Nat × Nat) := [(6, 0, 8)]
def limR : List (Nat × Nat × Nat) := [(5, 0, 48)]

/-- The words of the message: word `2` of each element by the scalar code, the others by the vector code; `b` its sum's first word. -/
def outS (b l : Nat) : Sym := if l = 2 then redG (shN (.var (b + 5))) (.var (b + 4)) (.var (b + 5)) else redV (sh2 [.var (b + 1), .var (b + 3)] l) (.var (b + 2 * l)) (.var (b + 2 * l + 1))

end

theorem k0a : edgeC F s0a c0 c47 w0.S4 = true := by decide +kernel
theorem k0b : callC F s0b [(.rax, 25)] c0 c165 w0.S1 [] ansL resM = true := by decide +kernel
theorem k47 : callC F s47 [] c47 c76 w47.S2 [] outL resW = true := by decide +kernel
theorem k76a : edgeC F s76a c76 c47 w76.S0 = true := by decide +kernel
theorem k76b : edgeC F s76b c76 c483 w76.S1 = true := by decide +kernel
theorem k165 : edgeC F [] c165 c195 w165.S1 = true := by decide +kernel
theorem k195a : edgeC F s195a c195 c213 w195.S1 = true := by decide +kernel
theorem k195b : edgeC F s195b c195 c230 w195.S2 = true := by decide +kernel
theorem k213a : edgeC F s213a c213 c213 w213.S0 limZ = true := by decide +kernel
theorem k213b : edgeC F s213b c213 c230 w213.S2 limZ = true := by decide +kernel
theorem k213c : edgeC F [] c213 c235 w213.S1 limZ = true := by decide +kernel
theorem k230a : edgeC F s230 c230 c230 w230.S0 limO = true := by decide +kernel
theorem k230b : edgeC F [] c230 c235 w230.S0 limO = true := by decide +kernel
theorem k235 : callC F [] [(.rax, 40)] c235 c245 w235.S0 [] [] = true := by decide +kernel
theorem k245a : edgeC F s245 c245 c264 w245.S0 limT = true := by decide +kernel
theorem k245b : edgeC F s245 c245 c257 w245.S0 limT = true := by decide +kernel
theorem k373 : edgeC F s373 c373 c401 w373.S1 [(3, 0, 1)] = true := by decide +kernel
theorem k401a : edgeC F s401a c401 c401 w401.S0 = true := by decide +kernel
theorem k401b : edgeC F s401b c401 c401 w401.S1 = true := by decide +kernel
theorem k401c : edgeC F s401c c401 c457 w401.S0 = true := by decide +kernel
theorem k401d : edgeC F s401d c401 c457 w401.S1 = true := by decide +kernel
theorem k457 : callC F [] [] c457 c472 w457.S1 [] [] = true := by decide +kernel
theorem k472 : edgeC F s472 c472 c483 w472.S0 = true := by decide +kernel
theorem k483 : exitOk F c483.toCut w483.S0 (.var 16) ((0, 0, F) :: [(2, 0, 48)]) = true := by decide +kernel

/-! ## Values -/

theorem v0a : valsC s0a ([(42, .lit 2048), (43, .lit 0), (44, .lit 0), (45, .var 4), (46, .var 2), (47, .bin .shl .W64 tasksS (.lit 11)),
  (48, .bin .and .W64 (add (.lit 2048) (.var 3)) (.lit 18446744073709549568))] ++ same [18, 19, 20, 22]) = true ∧ accC s0a 30 (fun _ ↦ .lit 0) = true := by decide +kernel
theorem v76a : valsC s76a ([(42, add (.lit 2048) (.var 42)), (43, add (.lit 18446744073709549568) (.var 43)), (44, .var 49), (45, add (.lit 49152) (.var 45)), (46, add (.lit 49152) (.var 46))] ++
  same [18, 19, 20, 22, 47, 48]) = true ∧ accC s76a 30 (fun i ↦ xorS (.var (30 + i)) (.var (50 + i))) = true := by decide +kernel
theorem v76b : valsC s76b (same [18, 19, 20, 22]) = true ∧ accC s76b 30 (fun i ↦ xorS (.var (30 + i)) (.var (50 + i))) = true := by decide +kernel
theorem r0b : w0.S1.reg .rsp = some (.ptr 0 0) ∧ w0.S1.reg .rdi = some (.ptr 0 240) ∧ w0.S1.reg .rsi = some (.lit 128) ∧ w0.S1.reg .rdx = some sizeS := by decide +kernel
theorem r47 : w47.S2.reg .rsp = some (.ptr 0 0) ∧ w47.S2.reg .rdi = some (.ptr 0 240) ∧ w47.S2.reg .rsi = some (.var 45) ∧ w47.S2.reg .rdx = some lenS ∧ w47.S2.reg .rcx = some (.var 46) ∧
  w47.S2.reg .r8 = some lenS := by decide +kernel
theorem r165 : c165.regs.lookup .rsp = some (.ptr 0 8) ∧ c165.regs.lookup .rax = some (.var 25) := by decide +kernel
theorem v195a : valsC s195a ([(31, .lit 0), (32, add (.var 29) (.lit 384)), (33, .bin .and .W64 (.lit 144115188075855868) (.var 28)), (34, .bin .and .W32 (.un .trunc .W32 (.var 28)) (.lit 3)),
  (35, .var 29)] ++ same [18, 19, 20, 22, 23, 24, 26, 28, 29]) = true := by decide +kernel
theorem v195b : valsC s195b ([(36, .var 29), (37, .lit 0), (38, .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.var 28)) (.lit 3)) (.lit 7)), (39, .var 29)] ++
  same [18, 19, 20, 22, 23, 24, 26, 28, 29]) = true := by decide +kernel
theorem v213a : valsC s213a ([(31, add (.lit 4) (.var 31)), (32, add (.lit 512) (.var 32)), (35, add (.var 35) (.lit 512))] ++ same [18, 19, 20, 22, 23, 24, 26, 28, 29, 33, 34]) = true := by decide +kernel
theorem v213b : valsC s213b ([(36, restS), (37, .lit 0), (38, .bin .shl .W32 (.var 34) (.lit 7)), (39, restS)] ++ same [18, 19, 20, 22, 23, 24, 26, 28, 29]) = true := by decide +kernel
theorem z213 : ∀ S ∈ [w213.S0, w213.S1, w213.S2], ∀ j < 4, ∀ i < 8, findWrite 6 (128 * j + i) S.mem = some (.lit 0, i) := by decide +kernel
theorem v230 : valsC s230 ([(37, .bin .sub .W64 (.var 37) (.lit 18446744073709551488)), (39, add (.var 39) (.lit 128))] ++ same [18, 19, 20, 22, 23, 24, 26, 28, 29, 36, 38]) = true := by decide +kernel
theorem z230 : ∀ i < 8, findWrite 6 i w230.S0.mem = some (.lit 0, i) := by decide +kernel
theorem r235 : w235.S0.reg .rsp = some (.ptr 0 0) ∧ w235.S0.reg .rdi = some (.label ProverAsm.Statement.inTaskTlsIndexLabel) := by decide +kernel
theorem r257 : writesWithin w257.S1 [(0, 0, 8)] = true ∧ w257.S1.reg .rsp = some (.ptr 0 0) ∧ w257.S1.reg .rbx = some (.var 26) ∧ w257.S1.reg .rbp = some (.var 23) ∧
  w257.S1.reg .r12 = some (.var 29) ∧ w257.S1.reg .r13 = some (.var 41) ∧ w257.S1.reg .r15 = some (.var 28) ∧ w257.S1.reg .rdi = some (.ptr 0 168) ∧ w257.S1.reg .rsi = some (.lit 0) ∧
  w257.S1.reg .rdx = some (.var 26) := by decide +kernel
theorem v373 : valsC s373 ([(43, .lit 0), (44, add (.bin .shl .W64 (.var 25) (.lit 7)) (.bin .shl .W64 (.var 24) (.lit 7))), (45, .var 29)] ++ same [18, 19, 20, 22, 23, 28, 29]) = true ∧
  accC s373 30 (fun _ ↦ .lit 0) = true := by decide +kernel
theorem z373 : findWrite 3 0 w373.S1.mem = some (.lit 0, 0) := by decide +kernel
/-- The next slot's offset. -/
def nextS : Sym := .bin .sub .W64 (.var 43) (.lit 18446744073709551488)
theorem v401a : valsC s401a ([(43, nextS), (45, add (.var 45) (.lit 128))] ++ same [18, 19, 20, 22, 23, 28, 29, 44]) = true ∧ accC s401a 30 (fun i ↦ .var (30 + i)) = true := by decide +kernel
theorem v401b : valsC s401b ([(43, nextS), (45, add (.var 45) (.lit 128))] ++ same [18, 19, 20, 22, 23, 28, 29, 44]) = true ∧
  accC s401b 30 (fun i ↦ xorS (.var (30 + i)) (.load 3 (8 + 8 * i) 8)) = true := by decide +kernel
theorem v401c : valsC s401c (same [18, 19, 20, 22, 23, 28, 29]) = true ∧ accC s401c 30 (fun i ↦ .var (30 + i)) = true := by decide +kernel
theorem v401d : valsC s401d (same [18, 19, 20, 22, 23, 28, 29]) = true ∧ accC s401d 30 (fun i ↦ xorS (.var (30 + i)) (.load 3 (8 + 8 * i) 8)) = true := by decide +kernel
theorem r457 : w457.S1.reg .rsp = some (.ptr 0 0) ∧ w457.S1.reg .rdi = some (.var 29) := by decide +kernel
theorem v472 : valsC s472 (same [18, 19, 20, 22, 23]) = true ∧ accC s472 30 (fun i ↦ .var (30 + i)) = true := by decide +kernel
theorem o483 : ∀ h < 2, ∀ l < 3, ∀ i < 8, findWrite 2 (24 * h + 8 * l + i) w483.S0.mem = some (outS (30 + 6 * h) l, i) := by decide +kernel

end

end ProverX64V3Clmul.Whir.Rounds.Msg
