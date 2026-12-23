module

public import ProverAsm.Bus.X64.Products.RL.B.Bounds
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
block taken out), and its ranges from `A`'s (`bndOk`, `callBnd`); at the next tree's turn that
tree's (`tB`).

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

/-- **The values' fit along a leaf** (ghosts `σ`, results `ex`): each tree's values' capacity and
length both kept, or both the same term (a `Vec` stored with its length its capacity). -/
def vfOk (σ : List (Nat × Sym)) (ex : List Nat) : Bool :=
  (List.range 3).all fun u =>
    !ex.contains (1700 + 10 * u) && !ex.contains (1702 + 10 * u) &&
      ((Cfg.sv σ (1700 + 10 * u) == .var (1700 + 10 * u) && Cfg.sv σ (1702 + 10 * u) == .var (1702 + 10 * u)) ||
        Cfg.sv σ (1700 + 10 * u) == Cfg.sv σ (1702 + 10 * u))

/-- The `Vec`s a leaf of tree `k` from `A` holds at a cut `B` of `Bs`: under the leaf's ghosts part of
`A`'s; after a call, but those it hands out (`nNew`), `A`'s but the block it frees. And `B`'s ranges
(`bdS`) from `A`'s (`bndOk`, `callBnd`). -/
def blocksOk (k : Nat) (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => edgeBlk A (σOf [] A B l.S) l.conds (bsS k A.i) (bsS (tB k B.i) B.i) &&
        bndOk (bdS k A.i) (σOf [] A B l.S) l.conds (bdS (tB k B.i) B.i) && vfOk (σOf [] A B l.S) []
    | none => true
  | .call lb n => match Bs.find? (·.i == n) with
    | some B =>
      callBlk A (σOf (exOf (callee k n).res (callee k n).resM) A B l.S)
        (exOf (callee k n).res (callee k n).resM) l.conds l.S (frees lb) (bsS k A.i)
        ((bsS (tB k B.i) B.i).drop (nNew n)) &&
      callBnd (bdS k A.i) (σOf (exOf (callee k n).res (callee k n).resM) A B l.S)
        (exOf (callee k n).res (callee k n).resM) l.conds (bdS (tB k B.i) B.i) &&
      vfOk (σOf (exOf (callee k n).res (callee k n).resM) A B l.S) (exOf (callee k n).res (callee k n).resM)
    | none => true
  | _ => true

/-- The slots' overflow branch (to `.LBB384_1153`, 8829): their bytes `x << 7` past `2^63 - 128`,
or `x` past `2^57 - 1`. -/
def ovfP (x : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.lit 9223372036854775680) (.ite (.and
      (.not (.cmp .ult .W64 (.bin .shl .W64 x (.lit 7)) (.lit 9223372036854775680)))
      (.not (.cmp .eq .W64 (.bin .shl .W64 x (.lit 7)) (.lit 9223372036854775680)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 144115188075855871) (.ite (.and
      (.not (.cmp .ult .W64 x (.lit 144115188075855871)))
      (.not (.cmp .eq .W64 x (.lit 144115188075855871)))) (.lit 1) (.lit 0)))) (.lit 0))

/-- **The slots' `posix_memalign`** (`l`, a call of tree `t` from `A`): returning to 6658, RSP the
return address's, `out` the word at 1472 (RDI), the alignment 128 (RSI), the bytes `x << 7` (RDX) of
the slots `x` (`ZTg`'s capacity under the leaf's ghosts), the overflow branch not taken (`ovfP`) and
the bytes not `0` (the leaf's branch, `holds`). -/
def pmOk (A B : Cut2) (l : Leaf) : Bool :=
  let σ := σOf (exOf [(.rax, 1161)] [(8, 1472, 1158)]) A B l.S
  let x := ZTg.cap.sub σ
  l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (.ptr 8 1472) &&
    l.S.reg .rsi == some (.lit 128) && l.S.reg .rdx == some (.bin .shl .W64 x (.lit 7)) &&
    l.conds.contains (ovfP x, false) && holds A l.conds (.bin .shl .W64 x (.lit 7), .W64, false)

/-- **A call's `__rust_alloc`** (`l`, of tree `t` from `A` to `B`): the new `Vec` `Y` (first of `B`'s,
`nNew` 1; its pointer and guard the result `j` in RAX, the callee's only result), the alignment 8
(`ra`, RSI), `rs` (RDI) `Y`'s bytes: `16 c` as `c << 4` (a `coarsen`'s growth) or `96 x` as
`32 x + 64 x` with `Y`'s capacity `4 x` (the new values), the count from `1` by the ranges (`rng`)
below `2^60`, `2^57`. -/
def allocChk (t : Nat) (A B : Cut2) (l : Leaf) (rs : Reg64 := .rdi) (ra : Reg64 := .rsi) : Bool :=
  match bsS t B.i, l.S.reg rs with
  | Y :: _, some r =>
    match Y.gd, Y.ptr with
    | some (.var j, .W64, false), .var j' =>
      j == j' && !Y.cap.vars.contains j && decide ((callee t B.i).res = [(.rax, j)]) &&
        (callee t B.i).resM.isEmpty && (callee t B.i).clim.isEmpty && nNew B.i == 1 && B.i != 6371 &&
        l.S.reg ra == some (.lit 8) &&
        let c := Y.cap.sub (σOf (exOf [(.rax, j)] []) A B l.S)
        let R := rng (symBd (bdS t A.i)) l.conds 4
        ((Y.sz == 16 && r == .bin .shl .W64 c (.lit 4) && decide (1 ≤ (R c).1) && decide ((R c).2 ≤ 2 ^ 60)) ||
          match c with
          | .bin .mul .W64 x (.lit 4) => Y.sz == 24 &&
            r == .bin .add .W64 (.bin .shl .W64 x (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 x (.lit 5)) (.lit 2)) &&
            decide (1 ≤ (R x).1) && decide ((R x).2 ≤ 2 ^ 57)
          | _ => false)
    | _, _ => false
  | _, _ => false

/-- **A call's `__rust_realloc`** (`l`, of tree `t` from `A` to `B`): the new `Vec` as `allocChk`'s,
its bytes in RCX and the alignment 8 in RDX; RDI the old block (`A`'s `Vec` `x` as `eraseAt` finds
it), of `16` bytes an element, RSI its bytes `x.cap << 4`. -/
def reallocChk (t : Nat) (A B : Cut2) (l : Leaf) : Bool :=
  allocChk t A B l .rcx .rdx &&
  match l.S.reg .rdi, l.S.reg .rsi with
  | some p, some n0 =>
    match ((bsS t A.i).map (relax A l.conds ∘ symB)).find? (·.ptr == normA A p) with
    | some x => x.sz == 16 && normA A n0 == .bin .shl .W64 x.cap (.lit 4)
    | none => false
  | _, _ => false

/-- **A call's `malloc(64)`** (`l`, of tree `t` to `B`): a `coarsen`'s first block, `MMg` (first of
`B`'s, `nNew` 1; its pointer and guard the result 1115 in RAX, the callee's only result), RDI `64`. -/
def mallocChk (t : Nat) (B : Cut2) (l : Leaf) : Bool :=
  decide ((bsS t B.i).head? = some MMg) && decide ((callee t B.i).res = [(.rax, 1115)]) &&
    (callee t B.i).resM.isEmpty && (callee t B.i).clim.isEmpty && nNew B.i == 1 && B.i != 6371 &&
    l.S.reg .rdi == some (.lit 64)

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
`free` that hands nothing out and no range of the callee's, a `__rust_alloc` (`allocChk`), a
`malloc(64)` (`mallocChk`) or a `__rust_realloc` (`reallocChk`), RSP 8 below the local area's base,
`PR`'s ghosts kept and none a result. -/
def plainLeaf (k : Nat) (A : Cut2) (Bs : List Cut2) (outs : List Nat) (l : Leaf) : Bool :=
  (limOf l.S).all StackLim && match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => outs.contains n && isPlain B && decide (26 ≤ pOf (σOf [] A B l.S) [] A B) &&
        prgFree ((σOf [] A B l.S).map (·.1))
    | none => true
  | .call lb n => match Bs.find? (·.i == n) with
    | some B =>
      let ex := exOf (callee k n).res (callee k n).resM
      outs.contains n && isPlain B &&
        (lb == "free" && nNew n == 0 && (callee k n).clim.isEmpty ||
          lb == ProverAsm.Runtime.rustAllocLabel && allocChk k A B l || lb == "malloc" && mallocChk k B l ||
          lb == ProverAsm.Runtime.rustReallocLabel && reallocChk k A B l) &&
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

/-- **A leaf at a cut keeps `B`'s `Vec`s and ranges**, of a `walkOk` walk. -/
theorem walkOk_edgeBlk (h : walkOk k A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {n : Nat}
    (hs : l.stop = .at n) {B : Cut2} (hB : Bs.find? (·.i == n) = some B) :
    edgeBlk A (σOf [] A B l.S) l.conds (bsS k A.i) (bsS (tB k B.i) B.i) = true ∧
      bndOk (bdS k A.i) (σOf [] A B l.S) l.conds (bdS (tB k B.i) B.i) = true ∧ vfOk (σOf [] A B l.S) [] = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, Bool.and_eq_true] at h'
  have h2 := h'.2
  simp only [blocksOk, hs, hB, Bool.and_eq_true] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

/-- **A call leaf keeps `B`'s `Vec`s but those it hands out, and its ranges**, of a `walkOk` walk. -/
theorem walkOk_callBlk (h : walkOk k A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {lb : Label}
    {n : Nat} (hs : l.stop = .call lb n) {B : Cut2} (hB : Bs.find? (·.i == n) = some B) :
    callBlk A (σOf (exOf (callee k n).res (callee k n).resM) A B l.S)
      (exOf (callee k n).res (callee k n).resM) l.conds l.S (frees lb) (bsS k A.i)
      ((bsS (tB k B.i) B.i).drop (nNew n)) = true ∧
    callBnd (bdS k A.i) (σOf (exOf (callee k n).res (callee k n).resM) A B l.S)
      (exOf (callee k n).res (callee k n).resM) l.conds (bdS (tB k B.i) B.i) = true ∧
    vfOk (σOf (exOf (callee k n).res (callee k n).resM) A B l.S) (exOf (callee k n).res (callee k n).resM) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, Bool.and_eq_true] at h'
  have h2 := h'.2
  simp only [blocksOk, hs, hB, Bool.and_eq_true] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

end

public section
variable [Host]

/-- **The values' fit along a leaf** (`vfOk`): `A`'s at its ghosts `e.vars` gives `B`'s at the
leaf's (`gOf σ e`). -/
theorem vfOk_gOf {σ : List (Nat × Sym)} {ex : List Nat} (h : vfOk σ ex = true) {e : Env}
    (hA : ValsFit e.vars) : ValsFit (gOf σ e) := fun t ht => by
  have hu := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hu
  have e2 : 1700 + 10 * t + 2 = 1702 + 10 * t := by omega
  unfold stG
  rw [Nat.add_zero, e2]
  show ((Cfg.sv σ (1702 + 10 * t)).eval e).toNat ≤ ((Cfg.sv σ (1700 + 10 * t)).eval e).toNat
  rcases hu.2 with ⟨h0, h2⟩ | heq
  · rw [h0, h2]
    have := hA t ht
    unfold stG at this
    rw [Nat.add_zero, e2] at this
    exact this
  · rw [heq]

/-- **The values' fit along a call's leaf** (`vfOk`, its results `ex` none of the trees' values'
ghosts): `A`'s gives `B`'s at the ghosts after the call (`gC`). -/
theorem vfOk_gC {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (h : vfOk σ (exOf res resM) = true) {e : Env} (hA : ValsFit e.vars) (d2 : MachineData) :
    ValsFit (gC σ res resM e d2) := fun t ht => by
  have hu := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
  have hg := vfOk_gOf h hA t ht
  unfold stG at hg ⊢
  rw [show 1700 + 10 * t + 2 = 1702 + 10 * t by omega] at hg ⊢
  rw [Nat.add_zero] at hg ⊢
  rw [gC_gOf hu.1.2, gC_gOf hu.1.1]
  exact hg

end

end ProverAsm.Bus.X64.Products.RL.B
