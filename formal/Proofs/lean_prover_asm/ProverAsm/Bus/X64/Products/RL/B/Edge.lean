module

public import ProverAsm.Bus.X64.Products.RL.B.Blocks
public import ProverAsm.Bus.X64.Products.RL.B.Cuts
public import ProverAsm.Bus.X64.Products.RL.Step

/-!
# `RL`'s scalar message (part b): the check of a walk's leaves

A walk from a cut of tree `k` (`RL.B.turn k`) ends at a cut of `tgts k`, at a call returning to a
cut of it, or at a panic (`panics`). `walkOk k A Bs` checks every leaf:
`Products.leafOk` (the edge or the call's edge, the callee `callee k`), `RL.leafLims` (the ghosts
keep the base ones, the ranges `limsE`'s, the heap regions `heap`), at a panic RSP the local area's
base (`stopRsp`), and the `Vec`s the cut there holds part of `A`'s under the leaf's ghosts
(`blocksOk`: `edgeBlk`, `callBlk` but those the call hands out, `nNew`; a `free`'s or a `realloc`'s
block taken out).

`callee k n` is what the step lemmas assume of the call returning to `n` (its contract): the result
in RAX when the cut there names RAX; `posix_memalign`'s block at 1472 (6658); the closure's message
at 1472, 96 bytes (6692); the `Pool` for `lock_contended` (7120, 7137) and `drain` (6830).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open R BIN

@[expose] public section

/-- The register result: RAX, when `B` names it as a ghost. -/
def resOf (B : Cut2) : List (Reg64 × Nat) :=
  match B.regs.lookup .rax with
  | some (.var j) => [(.rax, j)]
  | _ => []

/-- The call returning to `n` in tree `k`: its results and the ranges it writes. -/
def callee (k n : Nat) : Callee :=
  { res := resOf (cutAt k n)
    resM := if n == 6658 then [(8, 1472, 1158)]
      else if n == 6692 then (List.range 12).map fun j => (8, 1472 + 8 * j, 1146 + j)
      else []
    clim := if n == 6658 then [(8, 1472, 1480)]
      else if n == 6692 then [(8, 1472, 1568)]
      else if n == 7120 || n == 7137 || n == 6830 then [(own 1, 0, 640)]
      else [] }

/-- The regions whose bytes the caller shows in the heap part: the cuts' own regions (the new
blocks, the `Pool`, the sleeper's thread). -/
def heap : List Nat := [own 1, own 2, own 3]

/-- At a stop but a cut of `Bs`, RSP the local area's base. -/
def stopRsp (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => (Bs.find? (·.i == n)).isSome || l.S.reg .rsp == some (.ptr 8 0)
  | _ => true

/-- A call returns to `A`'s return directive. -/
def retOk (A : Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .call _ n => n == A.ret
  | _ => true

/-- A call that frees a block: `free`, `__rust_realloc`. -/
def frees (lb : Label) : Bool := lb == "free" || lb == ProverAsm.Runtime.rustReallocLabel

/-- The `Vec`s a leaf of tree `k` from `A` holds at a cut `B` of `Bs`: under the leaf's ghosts part of
`A`'s; after a call, but those it hands out (`nNew`), `A`'s but the block it frees. -/
def blocksOk (k : Nat) (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => edgeBlk A (σOf [] A B l.S) l.conds (bsS k A.i) (bsS k B.i)
    | none => true
  | .call lb n => match Bs.find? (·.i == n) with
    | some B =>
      callBlk A (σOf (exOf (callee k n).res (callee k n).resM) A B l.S)
        (exOf (callee k n).res (callee k n).resM) l.conds l.S (frees lb) (bsS k A.i)
        ((bsS k B.i).drop (nNew n))
    | none => true
  | _ => true

/-- `c` is `Plain`: `cut3`'s regions, aliases, bounds and dirty ranges, `IN_TASK`'s byte and the
`ProverState` (`R.psR`), none of its own. -/
def isPlain (c : Cut2) : Bool :=
  c.rs == baseRs ++ constRs ++ (taskG, 1) :: psR && c.labels == labs ++ constLabs 10 &&
    c.aliases == (.ptr 8 (-8), 9, 0) :: psA && c.bounds == alignB ++ constAl 10 &&
    c.dirty == [(0, 0, 48), (24, 0, 1)]

theorem isPlain_plain {c : Cut2} (h : isPlain c = true) : Plain c := by
  simp only [isPlain, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨_, h1⟩, h2, ⟨_, h3⟩, ⟨[], by rw [h4, List.append_nil]⟩, ⟨_, h5⟩⟩, h1, h3, h4, h5⟩

/-- `PR`'s ghosts (`PRG`) none of `js`. -/
def prgFree (js : List Nat) : Bool :=
  js.all fun j => !(j == 26 || j == 40 || j == 41 || (420 ≤ j && j < 427))

theorem prgFree_not {js : List Nat} (h : prgFree js = true) {j : Nat} (hj : PRG j) : j ∉ js := fun hm => by
  have := List.all_eq_true.mp h j hm
  simp only [PRG] at hj
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at this
  omega

theorem prgFree_lookup {σ : List (Nat × Sym)} (h : prgFree (σ.map (·.1)) = true) {j : Nat} (hj : PRG j) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    have hq : j ≠ q.1 := fun e => prgFree_not h hj (by rw [e]; exact List.mem_cons_self ..)
    rw [List.lookup_cons, beq_false_of_ne hq]
    exact ih (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_cons_of_mem _ hx))

/-- A leaf of a walk of tree `k` from a `Plain` cut that goes on to `Plain` cuts of `Bs` with indices
`outs`, writing only the stack: at a cut, every region kept (`pOf` 26) and `PR`'s ghosts; a call, a
`free` that hands nothing out, no range of the callee's, RSP 8 below the local area's base, `PR`'s
ghosts kept and none a result. -/
def plainLeaf (k : Nat) (A : Cut2) (Bs : List Cut2) (outs : List Nat) (l : Leaf) : Bool :=
  (limOf l.S).all StackLim && match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => outs.contains n && isPlain B && decide (26 ≤ pOf (σOf [] A B l.S) [] A B) &&
        prgFree ((σOf [] A B l.S).map (·.1))
    | none => true
  | .call lb n => match Bs.find? (·.i == n) with
    | some B =>
      let ex := exOf (callee k n).res (callee k n).resM
      outs.contains n && isPlain B && lb == "free" && nNew n == 0 && (callee k n).clim.isEmpty &&
        decide (26 ≤ pOf (σOf ex A B l.S) ex A B) && l.S.reg .rsp == some (.ptr 8 (-8)) &&
        prgFree ((σOf ex A B l.S).map (·.1)) && prgFree ex
    | none => false
  | _ => true

/-- `A` is `Plain`, born only the local area's regions (8, 9), and every leaf of its walk is
`plainLeaf`. -/
def plainOk (k : Nat) (A : Cut2) (Bs : List Cut2) (outs : List Nat) : Option (List Leaf) → Bool
  | some lv => isPlain A && A.born.all (fun r => r == 8 || r == 9) && lv.all (plainLeaf k A Bs outs)
  | none => false

theorem plainOk_parts {k : Nat} {A : Cut2} {Bs : List Cut2} {outs : List Nat} {lv : List Leaf}
    (h : plainOk k A Bs outs (some lv) = true) :
    Plain A ∧ (∀ r ∈ A.born, r = 8 ∨ r = 9) ∧ ∀ l ∈ lv, plainLeaf k A Bs outs l = true := by
  simp only [plainOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨isPlain_plain h1, fun r hr => by simpa using List.all_eq_true.mp h2 r hr, List.all_eq_true.mp h3⟩

/-- A leaf of tree `k` from `A`. -/
def leafOk (k : Nat) (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  Products.leafOk (callee k) panics A Bs l && leafLims (callee k) A Bs heap l && stopRsp Bs l &&
    retOk A l && blocksOk k A Bs l

/-- A walk of tree `k` from `A` whose every leaf is `leafOk`. -/
def walkOk (k : Nat) (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all (leafOk k A Bs)
  | none => false

variable {k : Nat} {A : Cut2} {Bs : List Cut2} {lv : List Leaf}

/-- The parts of `walkOk`. -/
theorem walkOk_parts (h : walkOk k A Bs (some lv) = true) :
    Products.walkOk (callee k) panics A Bs (some lv) = true ∧
      limsOk (callee k) A Bs heap (some lv) = true := by
  have h' := List.all_eq_true.mp h
  refine ⟨List.all_eq_true.mpr fun l hl => ?_, List.all_eq_true.mpr fun l hl => ?_⟩ <;>
  · have := h' l hl
    simp only [leafOk, Bool.and_eq_true] at this
    first | exact this.1.1.1.1 | exact this.1.1.1.2

/-- **A leaf at no cut**: of a `walkOk` walk, at a panic, RSP the local area's base. -/
theorem walkOk_stop (h : walkOk k A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {n : Nat}
    (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = none) :
    n ∈ panics ∧ l.S.reg .rsp = some (.ptr 8 0) := by
  refine ⟨Products.walkOk_stop (walkOk_parts h).1 hl hs hB, ?_⟩
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, stopRsp, hs, hB, Bool.and_eq_true, Option.isSome_none, Bool.false_or,
    beq_iff_eq] at h'
  exact h'.1.1.2

/-- **A call leaf returns to `A`'s return directive**, of a `walkOk` walk. -/
theorem walkOk_ret (h : walkOk k A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {lb : Label}
    {n : Nat} (hs : l.stop = .call lb n) : n = A.ret := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, retOk, hs, Bool.and_eq_true, beq_iff_eq] at h'
  exact h'.1.2

/-- **A leaf at a cut keeps `B`'s `Vec`s**, of a `walkOk` walk. -/
theorem walkOk_edgeBlk (h : walkOk k A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {n : Nat}
    (hs : l.stop = .at n) {B : Cut2} (hB : Bs.find? (·.i == n) = some B) :
    edgeBlk A (σOf [] A B l.S) l.conds (bsS k A.i) (bsS k B.i) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, Bool.and_eq_true] at h'
  have h2 := h'.2
  simp only [blocksOk, hs, hB] at h2
  exact h2

/-- **A call leaf keeps `B`'s `Vec`s but those it hands out**, of a `walkOk` walk. -/
theorem walkOk_callBlk (h : walkOk k A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {lb : Label}
    {n : Nat} (hs : l.stop = .call lb n) {B : Cut2} (hB : Bs.find? (·.i == n) = some B) :
    callBlk A (σOf (exOf (callee k n).res (callee k n).resM) A B l.S)
      (exOf (callee k n).res (callee k n).resM) l.conds l.S (frees lb) (bsS k A.i)
      ((bsS k B.i).drop (nNew n)) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, Bool.and_eq_true] at h'
  have h2 := h'.2
  simp only [blocksOk, hs, hB] at h2
  exact h2

end

end ProverAsm.Bus.X64.Products.RL.B
