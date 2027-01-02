module

public import ProverX64V3Clmul.Whir.FoldMsg.Job.Walks
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import ProverX64V3Clmul.Whir.Slots.Kit
public import ProverX64V3Clmul.Whir.Slots.Vals
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Walks

/-!
# `fold_and_msg_lsb`'s claim closure: the checks of its edges (x86-64)

`T…` is the state at a walk's leaf, `g…` the next cut's ghosts there, `k…` the check of the edge, `v…` the values of the ghosts that the proof names. The Booleans say which of the two copies of
a division the walk starts from, and which it goes to.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC mkσG)
open ProverX64V3Clmul.Whir.Slots

set_option Elab.async false

public section

@[expose] section

/-- From the head of a task to the first division. -/
noncomputable def T1 (b : Bool) : SState := if b then w77.S0 else w77.S1
/-- From the first division to the second. -/
noncomputable def T2 (b b' : Bool) : SState := if b then if b' then wQft.S0 else wQft.S1 else if b' then wQff.S2 else wQff.S3
/-- From the second to the call. -/
noncomputable def T3 (b : Bool) : SState := if b then wQtt.S0 else wQtf.S0

noncomputable def gF : List (Nat × Sym) := mkσG 50 c77 w14.S2
noncomputable def gE : List (Nat × Sym) := mkσG 50 c77 w14.S4
noncomputable def g2 (b b' : Bool) : List (Nat × Sym) := mkσG 50 (cD true b') (T2 b b')
noncomputable def g3 (b : Bool) : List (Nat × Sym) := [(53, ((T3 b).reg .r14).getD (.lit 0))]
noncomputable def gL : List (Nat × Sym) := mkσG 50 c77 w61.S0
noncomputable def gX : List (Nat × Sym) := mkσG 50 c146 w61.S0

/-- The call's results: the task's sums. -/
def resW : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (0, 112 + 8 * i, 80 + i)
def outL : List (Nat × Nat × Nat) := [(0, 112, 208)]

def highC (σ : List (Nat × Sym)) : Bool := σ.all fun p ↦ decide (50 ≤ p.1)
def add (a b : Sym) : Sym := .bin .add .W64 a b
/-- The first element of task `var 50`. -/
def ofsS : Sym := .bin .mul .W64 (.lit 2048) (.var 50)
/-- The bytes before it. -/
def bytS : Sym := .bin .shl .W64 (add ofsS (.bin .mul .W64 ofsS (.lit 2))) (.lit 3)
def leftS : Sym := .bin .sub .W64 (.var 33) ofsS
/-- The task's elements. -/
def numS : Sym := .ite (.not (.cmp .ult .W64 leftS (.lit 2048))) (.lit 2048) leftS
/-- The chunks, by a quotient and a remainder. -/
def cntS : Sym := .bin .sub .W64 (.bin .sub .W64 (.var 95) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 96) (.lit 1)) (.lit 1) (.lit 0))
/-- The task is one of them. -/
def inS : SBool := .cmp .ult .W64 (.var 50) cntS
/-- The lengths are on 32 bits. -/
def smallS : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 33) (.lit 2048)) (.lit 32)) (.lit 0)
def xorS (i : Nat) : Sym := .bin .xor .W64 (.var (60 + i)) (.var (80 + i))

end

theorem kF : edgeC gF c14 c77 9 w14.S2 dirtyS dirtyF [(slotA, 8, 0)] = true := by decide +kernel
theorem kE : edgeC gE c14 c77 9 w14.S4 dirtyS dirtyF [(slotA, 8, 0)] = true := by decide +kernel
theorem k1 : ∀ b, edgeC [] c77 (cD false b) 9 (T1 b) dirtyF dirtyF [(slotA, 8, 0)] = true := by decide +kernel
theorem kD : ∀ s b, edgeC [] (cD s b) (cQ s b) 9 (afterDiv 95 96 (cD s b).S) [] [] [(slotA, 8, 0)] = true := by decide +kernel
theorem k2 : ∀ b b', edgeC (g2 b b') (cQ false b) (cD true b') 9 (T2 b b') dirtyF dirtyF [(slotA, 8, 0)] = true := by decide +kernel
theorem k3 : ∀ b, callOk2 (g3 b) [] resW (cQ true b) c61 9 (T3 b) dirtyF outL [] = true := by decide +kernel
theorem kL : edgeC gL c61 c77 9 w61.S0 dirtyS dirtyF [(slotA, 8, 0)] = true := by decide +kernel
theorem kX1 : edgeC gX c61 c146 9 w61.S0 dirtyS dirtyF [(slotA, 8, 0)] = true := by decide +kernel
theorem kX : exitOk fsz c146.toCut w146.S0 (.var 16) dirtyF = true := by decide +kernel
theorem cov3 : ∀ b, ((cQ true b).dirty ++ dirtyF ++ outL).all (covered (g3 b) (exOf [] resW) (cQ true b) c61) = true := by decide +kernel

theorem vF : (highC gF && valsC gF [(50, .var 4), (73, .var 72)] && accC gF 60 fun i ↦ .var (60 + i)) = true := by decide +kernel
theorem vE : (highC gE && valsC gE [(50, .var 4), (73, .lit 1)] && accC gE 60 fun _ ↦ .lit 0) = true := by decide +kernel
theorem v2 : ∀ b b', (highC (g2 b b') && valsC (g2 b b') [(50, .var 50), (51, numS), (52, add (.var 34) bytS), (73, .var 73)] && accC (g2 b b') 60 fun i ↦ .var (60 + i)) = true := by decide +kernel
theorem v3 : ∀ b, (T3 b).reg .rdi = some (.ptr 0 112) ∧ (T3 b).reg .rsp = some (.ptr 0 0) ∧ (T3 b).reg .rsi = some (.var 25) ∧ (T3 b).reg .rdx = some (.var 50) ∧
    (T3 b).reg .rcx = some (.var 52) ∧ (T3 b).reg .r8 = some (.var 51) ∧ (T3 b).reg .r9 = some (add (.var 35) bytS) ∧ g3 b = [(53, add (.var 50) (.lit 1))] := by decide +kernel
/-- The second chunk's length is the word above the call's return address. -/
theorem v3m : ∀ b, ChunkWalk.storesOk 0 2 (fun s ↦ if s = 0 then .retAddr else numS) (T3 b) = true := by decide +kernel
theorem vL : (highC gL && valsC gL [(50, .var 53), (73, .var 73)] && accC gL 60 xorS) = true := by decide +kernel
theorem vX : (highC gX && valsC gX [(73, .var 73)] && accC gX 60 xorS) = true := by decide +kernel

theorem regs14 : Slots.regsC 256 c14 rosJ wosJ = true := by decide +kernel
theorem regsE : Slots.regsC 256 entry rosJ wosJ = true := by decide +kernel
theorem regs77 : Slots.regsC 256 c77 rosJ wosJ = true := by decide +kernel
theorem regsD : ∀ s b, Slots.regsC 256 (cD s b) rosJ wosJ = true := by decide +kernel
theorem regsQ : ∀ s b, Slots.regsC 256 (cQ s b) rosJ wosJ = true := by decide +kernel
theorem regs61 : Slots.regsC 256 c61 rosJ wosJ = true := by decide +kernel
theorem regs146 : Slots.regsC 256 c146 rosJ wosJ = true := by decide +kernel
/-- A leaf that writes the frame and the slot. -/
theorem limS : limC 256 c14 dirtyS dirtyF = true ∧ limC 256 c61 dirtyS dirtyF = true := by decide +kernel
theorem limF : limC 256 c77 dirtyF dirtyF = true ∧ (∀ s b, limC 256 (cQ s b) dirtyF dirtyF = true) ∧ limC 256 c146 dirtyF dirtyF = true := by decide +kernel
theorem slotX : ((List.range 12).all fun i ↦ wordOk [] [] c146.toCut c146.toCut w146.S0 ⟨8, 8 + 8 * i, 8, .var (60 + i)⟩) = true ∧
    wordOk [] [] c146.toCut c146.toCut w146.S0 ⟨8, 0, 8, .var 73⟩ = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.FoldMsg.Job
