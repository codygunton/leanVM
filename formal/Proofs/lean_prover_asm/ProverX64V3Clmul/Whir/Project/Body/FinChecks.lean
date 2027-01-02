module

public import ProverX64V3Clmul.Whir.Project.Body.FinWalks
public import ProverX64V3Clmul.Whir.Project.Body.PatChecks
public import ProverX64V3Clmul.Whir.LanesDot.Terms
public import ProverX64V3Clmul.Whir.Project.Body.Checks1
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks

/-!
# The closure of `Terms::project`: the edges of its finish

The ghosts that each edge sets (`f…`), and the kernel's checks of the edges (`g…`) and of the words that the code computes (`s…`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0
open ProverX64V3Clmul.Whir.LanesDot (endC6 dotT)
open ProverX64V3Clmul.Whir.Slots (tabsC)
open ProverAsm.Field.Lanes (tabV)

set_option Elab.async false

@[expose] public section

/-- The words of a product's two elements. -/
def ga (l : Nat) : Sym := .load 33 (8 * l) 8
def qa (l : Nat) : Sym := .load 34 (8 * l) 8
/-- The sums before the reduction, at a leaf. -/
def sumsS (S : SState) : List (Nat × Sym) := [(148, lane S .mm8 0), (149, lane S .mm2 0), (150, lane S .mm8 1), (151, lane S .mm2 1), (152, lane S .mm3 0), (153, lane S .mm3 1)]
/-- The reduced sum, at a leaf. -/
def sumS (S : SState) : List (Nat × Sym) := [(174, lane S .mm2 0), (175, lane S .mm2 1), (176, rv S .rbp)]
def r1 (j : Nat) (S : SState) (r : Reg64) : Nat × Sym := (j, rv S r)
def f4134 : List (Nat × Sym) := [(93, rv E4134.S1 .rdx), (94, wat E4134.S1 0 184), (195, wat E4134.S1 0 152), (196, .lit 0)]
def f4163n : List (Nat × Sym) := [(196, .bin .add .W64 (.var 196) (.lit 1))]
def f4163c : List (Nat × Sym) := [(201, .var 197), r1 95 E4163.S1 .r12, (200, wat E4163.S1 0 48)]
def f4189c : List (Nat × Sym) := [(201, .bin .add .W64 (.lit 8) (.var 201))]
def f4193 (S : SState) : List (Nat × Sym) := [r1 160 S .r8, r1 161 S .r9, r1 164 S .r11, r1 165 S .r10] ++ (List.range 6).map fun j ↦ (148 + j, .lit 0)
def f4193b : List (Nat × Sym) := f4193 E4193.S8 ++ [(162, .lit 0), r1 163 E4193.S8 .rbp]
noncomputable def f4249 : List (Nat × Sym) := [(162, .bin .add .W64 (.var 162) (.lit 1)), (163, .bin .sub .W64 (.var 163) (.lit 1))] ++ sumsS E4249.S0
def f4429c : List (Nat × Sym) := sumS E4429.S1 ++ [r1 168 E4429.S1 .r8, r1 169 E4429.S1 .r9, (170, .lit 0), r1 171 E4429.S1 .rcx]
/-- The high word of the last coefficient, in the code's order. -/
noncomputable def h4468 : Sym := ((find60 (rv E4468.S0 .rbp)).getD (.lit 0))
noncomputable def f4468 : List (Nat × Sym) := sumS E4468.S0 ++ [(170, .bin .add .W64 (.var 170) (.lit 1)), (171, .bin .sub .W64 (.var 171) (.lit 1))]
def f4564 : List (Nat × Sym) := [(178, .lit 0), (179, .lit 0)]
def f4573 : List (Nat × Sym) := [(181, .load 33 0 8), (182, .load 33 8 8), (183, .load 33 16 8), (184, .bin .shl .W64 (.lit 1) (.var 178))]
def fNext : List (Nat × Sym) := [(178, .bin .add .W64 (.var 178) (.lit 1)), (179, .bin .add .W64 (.lit 24) (.var 179))]
def blsr (j : Nat) : Sym := .bin .and .W64 (.var j) (.bin .sub .W64 (.var j) (.lit 1))
def lanes0 (S : SState) : List (Nat × Sym) := (List.range 4).map fun j ↦ (188 + j, lane S .mm0 j)
def f4612 : List (Nat × Sym) := [r1 185 E4612.S1 .rax, r1 186 E4612.S1 .rcx, r1 187 E4612.S1 .rdx] ++ lanes0 E4612.S1

/-- The word of bit `j` of limb `l`, its byte in the frame. -/
def ksO (l j : Nat) : Nat := 664 + 512 * l + 8 * j
def orS (l j : Nat) : Sym := .bin .or .W64 (.load 0 (ksO l j) 8) (.var 184)
/-- A bit's leaf: one word of the frame is written. -/
def bitW (S : SState) (l j : Nat) : Bool := writesWithin S [(0, ksO l j, ksO l j + 8)] && wal S 0 && wok S 0 (ksO l j) && wat S 0 (ksO l j) == orS l j
def bitT (l : Nat) : SBool := .not (.cmp .eq .W64 (blsr (181 + l)) (.lit 0))
def nxB (l : Nat) : Cut2 := if l = 0 then c4586 else c4595
/-- **The check of bit `j` of limb `l < 2`.** -/
def bitC (l j : Nat) : Bool := match run code jl cutsX (cBit l j).i (cBit l j).S with
  | some [⟨c0, S0, .at i0⟩, ⟨c1, S1, .at i1⟩] => decide (c0 = [(bitT l, true)]) && decide (c1 = [(bitT l, false)]) && Nat.beq i0 (cBitp l).i && Nat.beq i1 (nxB l).i &&
    edgeC 11984 [(181 + l, blsr (181 + l))] (cBit l j) (cBitp l) S0 && edgeC 11984 [] (cBit l j) (nxB l) S1 && bitW S0 l j && bitW S1 l j
  | _ => false
/-- **The check of bit `j` of the last limb**, after which the next element follows. -/
def bitC2 (j : Nat) : Bool := match run code jl cutsX (cBit 2 j).i (cBit 2 j).S with
  | some [⟨c0, S0, .at i0⟩, ⟨c1, S1, .at i1⟩, ⟨c2, S2, .at i2⟩] => decide (c0 = [(bitT 2, true)]) && decide (c1 = [(endT, true), (bitT 2, false)]) && decide (c2 = [(endT, false), (bitT 2, false)]) &&
    Nat.beq i0 (cBitp 2).i && Nat.beq i1 c4606.i && Nat.beq i2 c4573p.i && edgeC 11984 [(183, blsr 183)] (cBit 2 j) (cBitp 2) S0 && edgeC 11984 [] (cBit 2 j) c4606 S1 &&
    edgeC 11984 fNext (cBit 2 j) c4573p S2 && bitW S0 2 j && bitW S1 2 j && bitW S2 2 j
  | _ => false
where endT : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 24) (.var 179)) (.lit 1536)

/-- The word `w` of the copy. -/
def cpO (w : Nat) : Nat := 3776 + 8 * w
def xorS (e w : Nat) : Sym := .bin .xor .W64 (.load 33 (24 * e) 8) (.load 0 (cpO w) 8)
/-- The next cut after vector turn `n`. -/
def nxV (n : Nat) : Cut2 := if n < 46 then c4649 (n + 1) else c4665 188
def fV (n : Nat) (S : SState) : List (Nat × Sym) := if n < 46 then (185, .bin .add .W64 (.lit 96) (.var 185)) :: lanes0 S else [(185, .var 187)]
/-- **The check of vector turn `n`**: one word of each of four entries is written. -/
def vecC (n : Nat) : Bool := match run code jl cutsX (c4649 n).i (c4649 n).S with
  | some [⟨c0, S0, .at i0⟩] => decide (c0 = []) && Nat.beq i0 (nxV n).i && edgeC 11984 (fV n S0) (c4649 n) (nxV n) S0 [(33, 0, 96)] &&
    (S0.mem.all fun w ↦ Nat.beq w.r 33 && Nat.beq w.n 8 && Nat.beq (w.off % 24) 0) && (List.range 4).all fun e ↦ wok S0 33 (24 * e) && acEq 1 (unjD (wat S0 33 (24 * e))) (xorS e (4 * n + e))
  | _ => false
def lstT : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.var 185)) endP.2)
/-- **The check of a single word**, `m` of the copy. -/
def oneC (m : Nat) : Bool := match run code jl cutsX (c4665 m).i (c4665 m).S with
  | some [⟨c0, S0, .at i0⟩, ⟨c1, S1, .at i1⟩] => decide (c0 = [(lstT, true)]) && decide (c1 = [(lstT, false)]) && Nat.beq i0 4665 && Nat.beq i1 4675 &&
    edgeC 11984 [(185, .bin .add .W64 (.lit 24) (.var 185))] (c4665 m) (c4665 (m + 1)) S0 [(33, 0, 24)] && edgeC 11984 [] (c4665 m) c4675 S1 [(33, 0, 24)] &&
    [S0, S1].all fun S ↦ (S.mem.all fun w ↦ Nat.beq w.r 33 && Nat.beq w.n 8 && Nat.beq (w.off % 24) 0) && wok S 33 0 && wat S 33 0 == xorS 0 m
  | _ => false

/-- The lookup by the top nibble of a word, moved through a 32-bit register. -/
def shM (h : Sym) : Sym := shufLaneSym tabV [.un .trunc .W32 (shr60 h), .lit 0] 0

end

public section

theorem s4249 : tabsC 54 (endC6 148 fun i ↦ dotT 8 48 i 8) [(sumsS E4249.S0, List.range' 148 6)] [] = true := by decide +kernel
theorem s4249b : tabsC 54 (endC6 148 fun i ↦ dotT 8 48 i 8) [(sumsS E4249.S1, List.range' 148 6)] [] = true := by decide +kernel

theorem s4429 : ∀ l < 2, acEq 4 (lane E4429.S0 .mm2 l) (redV (sh2 [.var 149, .var 151] l) (.var (148 + 2 * l)) (.var (149 + 2 * l))) = true ∧
    acEq 4 (lane E4429.S1 .mm2 l) (redV (sh2 [.var 149, .var 151] l) (.var (148 + 2 * l)) (.var (149 + 2 * l))) = true := by decide +kernel
theorem s4429b : acEq 4 (rv E4429.S0 .rbp) (redG (shM (.var 153)) (.var 152) (.var 153)) = true ∧ acEq 4 (rv E4429.S1 .rbp) (redG (shM (.var 153)) (.var 152) (.var 153)) = true := by decide +kernel
theorem s4468 : ∀ l < 2, acS 5 (nrm 9 (lane E4468.S0 .mm2 l)) (redS l ga qa (.var (174 + l))) = true := by decide +kernel
theorem s4468b : acEq 4 (rv E4468.S0 .rbp) (xo (.var 176) (redG (shN h4468) (net 2 cl ga qa) h4468)) = true ∧ acEq 4 h4468 (net 2 ch ga qa) = true := by decide +kernel

/-! ## The edges -/

theorem dvE : ∀ b : Bool, ProjectClosure0.code[(cE b).i]? = some (divDir (if b then .W32 else .W64) .rcx) ∧ edgeC 11984 [] (cE b) (cR b) (afterDiv 112 111 (cE b).S) = true ∧ stFree (some 112) (cE b).S = true ∧
    stFree (some 111) (cE b).S = true ∧ (cE b).S.reg .rdx = some (.lit 0) ∧ (cE b).S.reg .rax = some (if b then .un .trunc .W32 (.var 65) else .var 65) ∧ (cE b).S.reg .rcx = some (.var 64) ∧
    (cR b).i = (cE b).i + 1 ∧ (cE b).rs.all (fun p ↦ p.1 != 112 && p.1 != 111) = true := by decide +kernel
theorem g4114f : edgeC 11984 [] c4114 (cE false) E4114.S1 = true := by decide +kernel
theorem g4114t : edgeC 11984 [] c4114 c4133p E4114.S1 = true ∧ recutOk c4133p (cE true) [0] [] = true := by decide +kernel
theorem g4130 : edgeC 11984 [] (cR false) (cR true) E4130.S0 = true := by decide +kernel
theorem g4134 : edgeC 11984 f4134 (cR true) c4163p E4134.S1 = true := by decide +kernel
theorem g4163e : edgeC 11984 [] c4163 c4528 E4163.S0 = true := by decide +kernel
theorem g4163n : edgeC 11984 f4163n c4163 c4163p E4163.S0 = true := by decide +kernel
theorem g4163c : edgeC 11984 f4163c c4163 c4193p E4163.S1 = true := by decide +kernel
theorem g4189e : edgeC 11984 [] c4189 c4528 E4189.S0 = true := by decide +kernel
theorem g4189n : edgeC 11984 f4163n c4189 c4163p E4189.S0 = true := by decide +kernel
theorem g4189c : edgeC 11984 f4189c c4189 c4193p E4189.S1 = true := by decide +kernel
theorem g4193n : edgeC 11984 [] c4193 c4189 E4193.S1 = true := by decide +kernel
theorem g4193z : edgeC 11984 (f4193 E4193.S7) c4193 c4429 E4193.S7 = true := by decide +kernel
theorem g4193b : edgeC 11984 f4193b c4193 c4249p E4193.S8 = true := by decide +kernel
theorem g4249 : edgeC 11984 f4249 c4249 c4249p E4249.S0 = true := by decide +kernel
theorem g4249e : edgeC 11984 (sumsS E4249.S1) c4249 c4429 E4249.S1 = true := by decide +kernel
theorem g4429e : edgeC 11984 (sumS E4429.S0) c4429 c4181p E4429.S0 = true := by decide +kernel
theorem g4429c : edgeC 11984 f4429c c4429 c4468p E4429.S1 = true := by decide +kernel
theorem g4468 : edgeC 11984 f4468 c4468 c4468p E4468.S0 = true := by decide +kernel
theorem g4468e : edgeC 11984 (sumS E4468.S0) c4468 c4181p E4468.S0 = true := by decide +kernel
theorem g4181 : edgeC 11984 [] c4181 c4189 E4181.S0 [(33, 0, 24)] = true := by decide +kernel
theorem g4528 : callC 11984 [] [] c4528 c4564 E4528.S1 [] [(0, 664, 2200)] = true ∧ E4528.S1.reg .rsp = some (.ptr 0 0) ∧ E4528.S1.reg .rdi = some (.ptr 0 664) ∧
    E4528.S1.reg .rdx = some (.lit 1536) ∧ E4528.S1.reg .rsi = some (.lit 0) := by decide +kernel
theorem g4564 : edgeC 11984 f4564 c4564 c4573p E4564.S0 = true := by decide +kernel
theorem g4573a : edgeC 11984 f4573 c4573 c4586 E4573.S0 = true := by decide +kernel
theorem g4573b : edgeC 11984 f4573 c4573 (cBitp 0) E4573.S1 = true := by decide +kernel
theorem g4586a : edgeC 11984 [] c4586 c4595 E4586.S0 = true := by decide +kernel
theorem g4586b : edgeC 11984 [] c4586 (cBitp 1) E4586.S1 = true := by decide +kernel
theorem g4595a : edgeC 11984 [] c4595 c4606 E4595.S0 = true := by decide +kernel
theorem g4595b : edgeC 11984 fNext c4595 c4573p E4595.S0 = true := by decide +kernel
theorem g4595c : edgeC 11984 [] c4595 (cBitp 2) E4595.S1 = true := by decide +kernel
theorem g4606 : callC 11984 [] [] c4606 c4612 E4606.S0 [] [(0, 3776, 5312)] = true ∧ E4606.S0.reg .rsp = some (.ptr 0 0) ∧ E4606.S0.reg .rdi = some (.ptr 0 3776) ∧
    E4606.S0.reg .rsi = some (.ptr 0 664) ∧ E4606.S0.reg .rdx = some (.lit 1536) := by decide +kernel
theorem g4612 : edgeC 11984 f4612 c4612 c4649p E4612.S1 = true := by decide +kernel
theorem g4649 : recutOk c4649p (c4649 0) [2] [] = true := by decide +kernel
theorem g4680 : exitOk 11984 c4680.toCut E4680.S0 (.var 16) [(0, 0, 11984), (33, 0, 24)] = true := by decide +kernel
theorem g4675 : E4675.S0.reg .rsp = some (.ptr 0 0) ∧ E4675.S0.reg .rdi = some (.ptr 0 528) ∧ callC 11984 [] [] c4675 c4680p E4675.S0 [] [(0, 0, 8)] = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
