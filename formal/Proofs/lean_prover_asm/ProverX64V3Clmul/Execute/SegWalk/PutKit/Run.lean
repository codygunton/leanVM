module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a copy's run from `ensure` to `put` done

A copy of `put` (`PutKit.Setup`) has the same blocks as any other, in its own order, with its own
registers (the not-own flag, the events' length) and its own cuts. This module runs any copy from
its cut after `ensure(t)` to its cut after `put`, given its cuts (`Cuts`, `Cuts.Ok`) and its walks
(`Walks`): each walk's leaves, in any order, each of a kind this module dispatches (`NLeaf`,
`PLeaf`, `CLeaf`, `TLeaf`, `RLeaf`, `GLeaf`, `VLeaf`, `LLeaf`, `ALeaf`).

A leaf's kind names what its conditions decide through their atoms (`Consistent`): the walk's
branch conditions are the copy's, in its block order, over atoms every copy shares (the own
ranges' tests `nAtoms`, the store's `cAtoms`, the event's `tAtoms`, the old state's `lAtoms`). A
copy proves each leaf's kind from its walks' checks (`edgeOk2`, `callOk2`, the leaves' values, by
`decide +kernel` in its walks' module) and the kind's conditions by `decide +kernel` over the
atoms' values.

- `ens_next`: the own test, the page table's bound, `Segment::over` or the page's slot;
- `pgSlot_cell`: the own cell's place; `cell_next`: the store's tests;
- `stored_next`: the event, through `grow_one<Event>` (`ret_grow` when it returns to a cut of its
  own); `grow_next`, `ev_next`: the new event's place, the push;
- `linked_next`, `spread_exit`: `Segment::spread`;
- `run_ens`: from `ens` to `exit`, or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (outFlag_low own_false own_true1 own_true2
  state_eval load_word lane_eval eq64_eval word_eq_iff linked_eval limCall climSeg limAb u32v)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

/-! ## A walk's conditions over named atoms -/

@[expose] public section

/-- A condition without its outer negation, and whether it had one. -/
def strip : SBool → SBool × Bool
  | .not s => (s, true)
  | s => (s, false)

/-- **A condition's value from the atoms' values** `as`, if it is an atom or an atom's negation
(either way round). -/
def atomVal (as : List (SBool × Bool)) (c : SBool) : Option Bool :=
  (as.find? fun p ↦ (strip p.1).1 == (strip c).1).map fun p ↦
    xor (xor p.2 (strip p.1).2) (strip c).2

/-- **The conditions `cs` agree with the atoms' values** `as`: each condition the atoms give has
its leaf's value. -/
def Consistent (as cs : List (SBool × Bool)) : Bool :=
  cs.all fun c ↦ (atomVal as c.1).all (· == c.2)

end

public section

variable [Kraken.Labels] {env : Env}

theorem strip_eval (c : SBool) : xor ((strip c).1.eval env) (strip c).2 = c.eval env := by
  cases c <;> simp [strip, SBool.eval]

omit [Kraken.Labels] in
theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α} {a : α}, AllOf P l → a ∈ l → P a
  | _ :: _, _, h, .head _ => h.1
  | _ :: _, _, h, .tail _ hm => allOf_mem h.2 hm

theorem atomVal_sound {as : List (SBool × Bool)} (has : AllOf (fun p ↦ p.1.eval env = p.2) as)
    {c : SBool} {x : Bool} (h : atomVal as c = some x) : c.eval env = x := by
  unfold atomVal at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have hpm := List.mem_of_find?_eq_some hp
  have hpe : (strip p.1).1 = (strip c).1 := by
    have := List.find?_some hp
    simpa using this
  have hv : p.1.eval env = p.2 := allOf_mem (P := fun p ↦ p.1.eval env = p.2) has hpm
  rw [← strip_eval c, ← hpe, ← hv, ← strip_eval p.1]
  cases (strip p.1).2 <;> cases (strip c).2 <;> simp

/-- **The leaf's conditions agree with the atoms' values**, when the conditions hold and the atoms
have those values. -/
theorem consistent_of {as cs : List (SBool × Bool)}
    (has : AllOf (fun p ↦ p.1.eval env = p.2) as) (hc : CondsOk env cs) :
    Consistent as cs = true := by
  unfold Consistent
  rw [List.all_eq_true]
  intro c hcm
  have hcv : c.1.eval env = c.2 := allOf_mem (P := fun p : SBool × Bool ↦ p.1.eval env = p.2)
    hc hcm
  cases h : atomVal as c.1 with
  | none => rfl
  | some x =>
    rw [Option.all_some, ← atomVal_sound has h, hcv]
    exact beq_self_eq_true _

end

/-! ## The atoms -/

@[expose] public section

/-- `t` below the first own range. -/
def atomA : SBool :=
  (SBool.cmp .ult .W32 (u32v 40) (.var 33)).not.and (SBool.cmp .eq .W32 (u32v 40) (.var 33)).not

/-- `t` at or above the first own range's end. -/
def atomB : SBool := (SBool.cmp .ult .W32 (.var 33) (u32v 41)).not

/-- `t` outside the second own range (`testb` of the `seta`/`setb` bytes in RSI, RDX). -/
def atomC : SBool :=
  SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rsi) (.ite ((SBool.cmp .ult .W32
      (u32v 42) (.var 33)).or (SBool.cmp .eq .W32 (u32v 42) (.var 33))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rdx) (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)) (.lit 1)
      (.lit 0)))) (.lit 0)

/-- The page's index `t >> 16` past the page table. -/
def atomI : SBool :=
  (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)) (.var 46)).not

/-- The own test's atoms: `t` below the first range (`a`), past it (`b`), outside the second
(`c`), its page past the table (`d`). -/
def nAtoms (a b c d : Bool) : List (SBool × Bool) :=
  [(atomA, a), (atomB, b), (atomC, c), (atomI, d)]

/-- The slot's cell `written`. -/
def stAtom : SBool := SBool.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 2)

/-- The cell's lanes the word's: the first's (ghost 30), the others as the copy has them (`w1`,
`w2`: the ghosts `31`, `32`, or a literal `0` for a word with zero lanes). -/
def l0Atom : SBool := SBool.cmp .eq .W64 (.load 2 0 8) (.var 30)
def l1Atom (w1 : Sym) : SBool := SBool.cmp .eq .W64 (.load 2 8 8) w1
def l2Atom (w2 : Sym) : SBool := SBool.cmp .eq .W64 (.load 2 16 8) w2

/-- The store's atoms, the word's lanes `w1`, `w2`: `written` (`w`), each lane the word's (`b0`,
`b1`, `b2`). -/
def cAtoms (w1 w2 : Sym) (w b0 b1 b2 : Bool) : List (SBool × Bool) :=
  [(stAtom, w), (l0Atom, b0), (l1Atom w1, b1), (l2Atom w2, b2)]

/-- The not-own flag zero: an own cell. -/
def ownAtom : SBool := SBool.cmp .eq .W8 (.bin .and .W8 (.var 34) (.var 34)) (.lit 0)

/-- The events' `Vec` full. -/
def fullAtom : SBool := SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)

/-- The event's atoms: own (`o`), full (`f`). -/
def tAtoms (o f : Bool) : List (SBool × Bool) := [(ownAtom, o), (fullAtom, f)]

/-- The old state `linked`. -/
def lAtoms (l : Bool) : List (SBool × Bool) := [(SBool.cmp .eq .W8 (.var 48) (.lit 1), l)]

/-- The not-own flag after the second own range's test (`seta; orb %cl`), over the flag's
register `R`. -/
def flagT (R : Sym) : Sym :=
  .bin .merge .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 R (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rcx) (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)).not (.lit 1)
        (.lit 0))))

/-- The page's index `t >> 16`. -/
def idxT : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)

/-- The cell's offset in its page, `32 (t mod 2^16)`. -/
def offT : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- `ensure`'s new `used` from `t + 1` (`x`): `cmova` of `x` over `used` (ghost 44). -/
def usedS (x : Sym) : Sym :=
  .ite ((SBool.cmp .ult .W64 x (.var 44)).not.and (SBool.cmp .eq .W64 x (.var 44)).not) x (.var 44)

/-- `ensure`'s new `used` from the cell `e` (`leaq 1(%rax); cmpq; cmovaq`): `usedS` of `t + 1`
from `t`'s `u32`. -/
def usedT (e : Sym) : Sym := usedS (.bin .add .W64 (.un .trunc .W32 e) (.lit 1))

end

public section

/-- **`ensure`'s new `used`** from `t + 1` (`x`), below `2^64`: `max used (t + 1)`. -/
theorem usedS_eval [Kraken.Labels] {env : Env} {x : Sym} {t u : Nat}
    (hx : x.eval env = BitVec.ofNat 64 (t + 1)) (h44 : env.vars 44 = BitVec.ofNat 64 u)
    (hc : t + 1 < 2 ^ 64) (hu : u < 2 ^ 64) :
    (usedS x).eval env = BitVec.ofNat 64 (max u (t + 1)) := by
  show (if ((CmpOp.apply .ult .W64 (x.eval env) (env.vars 44)) = false &&
      (CmpOp.apply .eq .W64 (x.eval env) (env.vars 44)) = false) then x.eval env
    else env.vars 44) = _
  rw [hx, h44, FrameAddress.ult_ofNat hc hu, Arith.Put.eq64 hc hu]
  by_cases h1 : t + 1 < u
  · simp [h1, Nat.max_eq_left (Nat.le_of_lt h1)]
  · by_cases h2 : t + 1 = u
    · simp [h2]
    · simp [h1, h2, Nat.max_eq_right (by omega : u ≤ t + 1)]

/-- **`ensure`'s new `used`**, the cell `t` below `2^32`: `max used (t + 1)`. -/
theorem usedT_eval [Kraken.Labels] {env : Env} {e : Sym} {t u : Nat}
    (he : e.eval env = BitVec.ofNat 64 t) (h44 : env.vars 44 = BitVec.ofNat 64 u)
    (ht : t < 2 ^ 32) (hu : u < 2 ^ 64) :
    (usedT e).eval env = BitVec.ofNat 64 (max u (t + 1)) := by
  refine usedS_eval ?_ h44 (by omega) hu
  show BinOp.apply .add .W64 ((Sym.un .trunc .W32 e).eval env) (BitVec.ofNat 64 1) = _
  rw [trunc_eval he ht]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_add]

end

@[expose] public section

/-! ## A copy's cuts -/

/-- **A copy's cuts** from `ensure` to `put` done: `ret` where `grow_one<Event>` returns (`grow`
itself or a cut of its own), `D` the cell's dirty ranges before the cell's own, the word in the
frame from `vo` at `linked`; the word's second and third lanes as the copy compares and writes them
(`w1`, `w2`: a literal `0` for a word with zero lanes, else the ghosts `31`, `32`); whether a
written cell holding the same word has its lanes rewritten (`sameRw`, a copy for zero lanes); the
frame ranges the own test's walks write (`nlim`, region 0, a local the copy stores between the
own test's compare and its branch). -/
structure Cuts where
  ens : Cut2
  pgSlot : Cut2
  cell : Cut2
  stored : Cut2
  ret : Cut2
  grow : Cut2
  evSlot : Cut2
  linked : Cut2
  afterSpread : Cut2
  exit : Cut2
  D : List (Nat × Nat × Nat)
  vo : Nat
  w1 : Sym := .lit 0
  w2 : Sym := .lit 0
  sameRw : Bool := true
  nlim : List (Nat × Nat × Nat) := []

/-- **A copy's cuts' shapes**, `os` their aligned frame words. -/
structure Cuts.Ok (C : Cuts) (os : List Nat) : Prop where
  ens : Shape C.ens [] os
  ensB : C.ens.born = []
  ensR : C.ens.ret = C.cell.i
  pg : Shape C.pgSlot [(21, 8)] os
  pgA : C.pgSlot.aliases = [(mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8)), 2, 0)]
  pgB : C.pgSlot.born = []
  cell : Shape C.cell [(22, 32)] os
  cellA : C.cell.aliases = []
  cellB : C.cell.born = [2]
  cellD : C.cell.dirty = C.D ++ [(2, 0, 32)]
  covConf : (C.D ++ limAb).all (covered [] [] C.cell C.exit) = true
  covSame : C.D.all (covered [] [] C.cell C.exit) = true
  stored : Shape C.stored [] os
  storedA : C.stored.aliases = []
  storedB : C.stored.born = []
  storedR : C.stored.ret = C.ret.i
  ret : Shape C.ret [] os
  retA : C.ret.aliases = []
  grow : Shape C.grow [] os
  growA : C.grow.aliases = []
  ev : Shape C.evSlot [(23, 32)] os
  evA : C.evSlot.aliases = [(mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5)), 2, 0)]
  evB : C.evSlot.born = [2]
  linked : Shape C.linked [] os
  linkedA : C.linked.aliases = []
  linkedB : C.linked.born = []
  linkedR : C.linked.ret = C.afterSpread.i
  vo : C.vo + 24 ≤ 2800
  val : ∀ w ∈ valAt C.vo, w ∈ C.linked.words
  after : Shape C.afterSpread [] os
  afterA : C.afterSpread.aliases = []
  exit : Shape C.exit [] os
  exitA : C.exit.aliases = []

/-- **The own test's frame writes are the piece's**: each of `C.nlim` a range of region 0 (the
frame from `R - 8`) that `fr` names. -/
def NlimIn (C : Cuts) (fr : List (Nat × Nat)) : Prop :=
  ∀ q ∈ C.nlim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr

/-! ## The leaves' kinds -/

/-- **A leaf of the own test** (from `ens`): `Segment::over` for a cell outside both own ranges
(the not-own flag `a34`); the bounds panic; the page's slot for a cell in the second range (the
flag `a34`) or the first (the flag zero), its page in the table; each walk also writing the
copy's `nlim`. -/
def NLeaf (C : Cuts) (lf : Leaf) : Prop :=
  (lf.stop = .call overLabel C.cell.i ∧
    (∀ a b c d, Consistent (nAtoms a b c d) lf.conds = true → ((a || b) && c) = true) ∧
    ∃ R a34, a34 = flagT R ∧
      callOk2 [(34, a34)] [(.rax, 22)] [] C.ens C.cell 2 lf.S (limCall ++ C.nlim) climSeg [] = true ∧
      writesWithin lf.S (limCall ++ C.nlim) = true ∧
      (C.ens.dirty ++ (limCall ++ C.nlim) ++ climSeg).all
        (covered [(34, a34)] (exOf [(.rax, 22)] []) C.ens C.cell) = true ∧
      lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 1 0) ∧
      lf.S.reg .rsi = some (.un .trunc .W32 (.var 33))) ∨
  (lf.stop = .at 9665 ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
  (lf.stop = .at C.pgSlot.i ∧ ∃ a34 a36 a37,
    (((∀ a b c d, Consistent (nAtoms a b c d) lf.conds = true → (!c && !d) = true) ∧
        ∃ R, a34 = flagT R) ∨
      ((∀ a b c d, Consistent (nAtoms a b c d) lf.conds = true → (!a && !b && !d) = true) ∧
        a34 = .lit 0)) ∧
    a36 = offT ∧ a37 = idxT ∧
    edgeOk2 (σPg a34 a36 a37) C.ens C.pgSlot 2 lf.S C.nlim = true ∧
    (C.ens.dirty ++ C.nlim).all (covered (σPg a34 a36 a37) [] C.ens C.pgSlot) = true)

/-- **The page's slot's leaf**: the cell `a22` its slot's page plus its offset. -/
def PLeaf (C : Cuts) (lf : Leaf) : Prop :=
  lf.stop = .at C.cell.i ∧ ∃ a22, a22 = .bin .add .W64 (.load 2 0 8) (.var 36) ∧
    edgeOk2 [(22, a22)] C.pgSlot C.cell 2 lf.S [] = true ∧
    C.pgSlot.dirty.all (covered [(22, a22)] [] C.pgSlot C.cell) = true

/-- **A leaf of the store's tests** (from `cell`): not written, the word stored (its old state
`a48`); written and another word, `abandoned` set; written and the same word, its zero lanes
rewritten (`sameRw`) or nothing written. -/
def CLeaf (C : Cuts) (lf : Leaf) : Prop :=
  (lf.stop = .at C.stored.i ∧
    (∀ w b0 b1 b2, Consistent (cAtoms C.w1 C.w2 w b0 b1 b2) lf.conds = true → (!w) = true) ∧
    ∃ a48, a48 = .un (.zext .W8) .W32 (.load 2 28 1) ∧
      edgeOk2 [(48, a48)] C.cell C.stored 2 lf.S [(2, 0, 32)] = true ∧
      C.D.all (covered [(48, a48)] [] C.cell C.stored) = true ∧
      (∀ i < 8, findWrite 2 (0 + i) lf.S.mem = some (.var 30, i)) ∧
      (∀ i < 8, findWrite 2 (8 + i) lf.S.mem = some (C.w1, i)) ∧
      (∀ i < 8, findWrite 2 (16 + i) lf.S.mem = some (C.w2, i)) ∧
      (∀ i < 1, findWrite 2 (28 + i) lf.S.mem = some (.lit 2, i)) ∧
      (∀ i < 4, findWrite 2 (24 + i) lf.S.mem = none)) ∨
  (lf.stop = .at C.exit.i ∧
    (∀ w b0 b1 b2, Consistent (cAtoms C.w1 C.w2 w b0 b1 b2) lf.conds = true →
      (w && !(b0 && b1 && b2)) = true) ∧
    edgeOk2 [] C.cell C.exit 2 lf.S limAb = true ∧
    (∀ i < 1, findWrite 1 (264 + i) lf.S.mem = some (.lit 1, i))) ∨
  (lf.stop = .at C.exit.i ∧
    (∀ w b0 b1 b2, Consistent (cAtoms C.w1 C.w2 w b0 b1 b2) lf.conds = true →
      (w && b0 && b1 && b2) = true) ∧
    if C.sameRw then
      edgeOk2 [] C.cell C.exit 2 lf.S [(2, 8, 24)] = true ∧
        (∀ i < 16, findWrite 2 (8 + i) lf.S.mem = some (.lit 0, i % 8))
    else edgeOk2 [] C.cell C.exit 2 lf.S [] = true)

/-- **A leaf of the event** (from `stored`): an own cell, no event; any other's, the events' `Vec`
with room (its length `a38`) or full, `grow_one<Event>` (returning to `ret`). -/
def TLeaf (C : Cuts) (lf : Leaf) : Prop :=
  (lf.stop = .at C.linked.i ∧
    (∀ o f, Consistent (tAtoms o f) lf.conds = true → o = true) ∧
    edgeOk2 [] C.stored C.linked 2 lf.S [] = true ∧
    C.stored.dirty.all (covered [] [] C.stored C.linked) = true) ∨
  (lf.stop = .at C.grow.i ∧
    (∀ o f, Consistent (tAtoms o f) lf.conds = true → (!o && !f) = true) ∧
    ∃ a38, a38 = .load 1 16 8 ∧ edgeOk2 [(38, a38)] C.stored C.grow 2 lf.S [] = true ∧
      C.stored.dirty.all (covered [(38, a38)] [] C.stored C.grow) = true) ∨
  (lf.stop = .call ProverAsm.Statement.RawVec.eventGrowOneSym C.ret.i ∧
    (∀ o f, Consistent (tAtoms o f) lf.conds = true → (!o && f) = true) ∧
    ∃ a38, a38 = .load 1 16 8 ∧
      callOk2 [(38, a38)] [] [] C.stored C.ret 2 lf.S limCall climSeg [] = true ∧
      writesWithin lf.S limCall = true ∧
      (C.stored.dirty ++ limCall ++ climSeg).all (covered [(38, a38)] [] C.stored C.ret) = true ∧
      lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 1 0))

/-- **Back from `grow_one`** at a cut of its own: to `grow`. -/
def RLeaf (C : Cuts) (lf : Leaf) : Prop :=
  lf.stop = .at C.grow.i ∧ edgeOk2 [] C.ret C.grow 2 lf.S [] = true ∧
    C.ret.dirty.all (covered [] [] C.ret C.grow) = true

/-- **The new event's place** (from `grow`): the events' pointer `a39`, `32 len` (`aof`). -/
def GLeaf (C : Cuts) (lf : Leaf) : Prop :=
  lf.stop = .at C.evSlot.i ∧ ∃ a39 aof, a39 = .load 1 8 8 ∧
    aof = .bin .shl .W64 (.var 38) (.lit 5) ∧
    edgeOk2 [(23, mkAdd64 a39 aof), (39, a39)] C.grow C.evSlot 2 lf.S [] = true ∧
    C.grow.dirty.all (covered [(23, mkAdd64 a39 aof), (39, a39)] [] C.grow C.evSlot) = true

/-- **The push** (from `evSlot`): the length plus one, the event `Put(t, v)`. -/
def VLeaf (C : Cuts) (lf : Leaf) : Prop :=
  lf.stop = .at C.linked.i ∧
    edgeOk2 [] C.evSlot C.linked 2 lf.S [(1, 16, 24), (2, 0, 32)] = true ∧
    (C.evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] C.evSlot C.linked) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) lf.S.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) lf.S.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) lf.S.mem = some (.un .trunc .W32 (.var 33), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) lf.S.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) lf.S.mem = some (C.w1, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) lf.S.mem = some (C.w2, i))

/-- **A leaf of the old state's test** (from `linked`): a linked cell's `Segment::spread` (the
word at `vo + 8` in RDX), else `put` done. -/
def LLeaf (C : Cuts) (lf : Leaf) : Prop :=
  (lf.stop = .call spreadLabel C.afterSpread.i ∧
    (∀ l, Consistent (lAtoms l) lf.conds = true → l = true) ∧
    callOk2 [] [] [] C.linked C.afterSpread 2 lf.S limCall climSeg [] = true ∧
    writesWithin lf.S limCall = true ∧
    (C.linked.dirty ++ limCall ++ climSeg).all (covered [] [] C.linked C.afterSpread) = true ∧
    lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .rdi = some (.ptr 1 0) ∧
    lf.S.reg .rsi = some (.un .trunc .W32 (.var 33)) ∧
    lf.S.reg .rdx = some (.ptr 0 ((C.vo : Int) + 8))) ∨
  (lf.stop = .at C.exit.i ∧
    (∀ l, Consistent (lAtoms l) lf.conds = true → l = false) ∧
    edgeOk2 [] C.linked C.exit 2 lf.S [] = true ∧
    C.linked.dirty.all (covered [] [] C.linked C.exit) = true)

/-- **After `spread`**: to `exit`. -/
def ALeaf (C : Cuts) (lf : Leaf) : Prop :=
  lf.stop = .at C.exit.i ∧ edgeOk2 [] C.afterSpread C.exit 2 lf.S [] = true ∧
    C.afterSpread.dirty.all (covered [] [] C.afterSpread C.exit) = true

/-- **A walk from `A`**, its leaves each of the kind `K`. -/
def WalkOf (jt : List (Nat × Nat)) (A : Cut2) (K : Leaf → Prop) : Prop :=
  ∃ cs lv, run code jt cs A.i A.S = some lv ∧ ∀ lf ∈ lv, K lf

/-- **A copy's walks**, `jt` their jumps; `grow_one` returns to `grow` or to a cut of its own. -/
structure Walks (C : Cuts) (jt : List (Nat × Nat)) : Prop where
  n : WalkOf jt C.ens (NLeaf C)
  p : WalkOf jt C.pgSlot (PLeaf C)
  c : WalkOf jt C.cell (CLeaf C)
  t : WalkOf jt C.stored (TLeaf C)
  r : C.ret = C.grow ∨ WalkOf jt C.ret (RLeaf C)
  g : WalkOf jt C.grow (GLeaf C)
  v : WalkOf jt C.evSlot (VLeaf C)
  l : WalkOf jt C.linked (LLeaf C)
  a : WalkOf jt C.afterSpread (ALeaf C)

end

public section

/-- A walk, its leaves each of the kind `K`. -/
theorem WalkOf.of {jt : List (Nat × Nat)} {A : Cut2} {K : Leaf → Prop} {cs : List Nat}
    {lv : List Leaf} (hw : run code jt cs A.i A.S = some lv) (hl : AllOf K lv) : WalkOf jt A K :=
  ⟨cs, lv, hw, fun _ h ↦ allOf_mem hl h⟩

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {C : Cuts}
  {jt : List (Nat × Nat)}

/-- A call leaf's return: the cut's. -/
theorem retOk_of {A : Cut2} {i : Nat} (h : A.ret = i) {g : Nat → BitVec 64} {d : MachineData} :
    (A.envAt k g d).ret = (Host.addrOf (k + i)).toBitVec := by
  rw [← h]; rfl

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry (the page table's bound, `over`). -/
theorem ens_next (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S) (H : LPre X fr os)
    (hC : C.Ok os) (hnl : NlimIn C fr) (W : WalkOf jt C.ens (NLeaf C)) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.ens (PN X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X C.pgSlot (PP X fr) st' ∨ AtP k X C.cell (PC X fr) st' ∨ AtStop st')
      st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (C.ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨eA, eB, eC, eI⟩ := own_evals H (env := C.ens.envAt k g st.data) hg (.reg .rsi)
    (.reg .rdx)
  have fl : ∀ R : Sym, low .W8 ((flagT R).eval (C.ens.envAt k g st.data)) =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8
      else 1#8 := fun R ↦
    outFlag_low R (.reg .rcx) h33 hg.own2 hg.own3 (by omega) ho2 ho3
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · exact retOk_of hC.ensR
    · trivial
    · trivial
  have hk := consistent_of (as := nAtoms _ _ _ _) ⟨eA, eB, eC, eI, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, R, a34, rfl, hok, hlim, hcov, hrsp, hrdi, hrsi⟩ | ⟨hs, hrsp⟩ |
    ⟨hs, a34, a36, a37, hfl, rfl, rfl, hok, hcov⟩ <;> rw [hs] at hpc
  · have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have h2 : ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) := h.2
    have hfl : ((flagT R).eval (C.ens.envAt k g st.data)).setWidth 8 = 1#8 := by
      refine (fl R).trans ?_
      by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t
      · have h2' : ¬ X.t < X.d.s.seg.own.2.2 := fun h2' ↦ h2 ⟨h1, h2'⟩
        simp [h2']
      · simp [h1]
    exact (over_leafW hO H hC.ens hC.ensB hC.cell hC.cellA hC.cellB hA rfl (own_false h.1 h2) hok
      hlim hnl hcov hrsp hrdi hrsi hfl hm hpc).mono
      fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  · exact panic_leaf hp H.toHFrame hC.ens.rs hA hg hrsp hm hpc fun _ h ↦ .inr (.inr h)
  · have hoff := offT_eval (env := C.ens.envAt k g st.data) h33 (by omega)
    have hidx := idxT_eval (env := C.ens.envAt k g st.data) h33 (by omega)
    rcases hfl with ⟨hb, R, rfl⟩ | ⟨hb, rfl⟩
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_not] at h
      have h0 : ((flagT R).eval (C.ens.envAt k g st.data)).setWidth 8 = 0#8 :=
        (fl R).trans (by simp [h.1.1, h.1.2])
      exact .done _ (.inl (pg_leafW H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hnl hoff hidx h0
        (own_true2 h.1) h.2 hm hpc))
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_lt,
        not_le] at h
      exact .done _ (.inl (pg_leafW H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hnl hoff hidx rfl
        (own_true1 ⟨h.1.1, h.1.2⟩) h.2 hm hpc))

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.pgSlot (PLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.pgSlot (PP X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X C.cell (PC X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, a22, rfl, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (pgCell_leaf H hC.pg hC.cell hC.cellA hC.cellB hA rfl hok hcov rfl hm hpc)

/-- **A lane's symbol evaluates to the lane** under the kit's ghosts. -/
theorem LaneSym.eval_eq {x : UInt64} {l : Sym} (h : LaneSym X x l) {env : Env}
    (hg : Gh X env.vars) : l.eval env = x.toBitVec := by
  have e := h env hg
  rw [show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num, Nat.mod_eq_of_lt (l.eval env).isLt] at e
  exact BitVec.eq_of_toNat_eq e

/-- **Written, the same word, nothing written**: `put` done, the machine after the slot (the
model's `put_same'`). -/
theorem same_leaf0 (H : LPre X fr os) {A B : Cut2} (SA : Shape A [(22, 32)] os)
    (hAb : A.born = [2]) {D : List (Nat × Nat × Nat)} (hAd : A.dirty = D ++ [(2, 0, 32)])
    (SB : Shape B [] os) (hBa : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PC X fr) g st) (hw : (cx X).state = .written)
    (heq : (cx X).word = X.v) {S : SState}
    (hok : edgeOk2 [] A B 2 S [] = true) (hcov : D.all (covered [] [] A B) = true)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) : AtP k X B (PX X fr) st' := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -, -, -⟩ := hA.p
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun ⟨_, hq, _⟩ ↦ by cases hq
  have hput : X.d.s.put X.t X.v = s1 X :=
    ProverAsm.Model.Segments.SegMem.put_same' s1_slot hw heq
  have hstep : Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data := by
    rw [hput]
    exact stepped_keep H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (SA.rsp_at hA hg) hk hsame s1_seg_own fun _ _ ↦ trivial
  have hg' : Gh X (gOf [] (A.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := []) rfl (by decide))
  exact ⟨_, Arith.Put.at2_nextO (B := B) (P' := PX X fr) (H' := NoH) hA hm hpc hok SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd H hg')
    (cell_cov SA hAb (L := D) (lim := []) hcov hA fun a ha ↦ by
      rw [List.append_nil, hAd] at ha
      rcases inLim_append.1 ha with h | h
      · exact .inl h
      · exact .inr h)
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (hl1 : LaneSym X X.v.c1.lane C.w1) (hl2 : LaneSym X X.v.c2.lane C.w2)
    (hz : C.sameRw = true → X.v.c1.lane.toNat = 0 ∧ X.v.c2.lane.toNat = 0)
    (W : WalkOf jt C.cell (CLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.cell (PC X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X C.stored (PT X fr) st' ∨ AtP k X C.exit (PX X fr) st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hcell : CellAt st.data.dmem (g 22) (cx X) := hcell
  have hb2 : (C.cell.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [cell_regions hC.cell hg]; rfl)
  have eS : stAtom.eval (C.cell.envAt k g st.data) = decide ((cx X).state = .written) := by
    have h : (!stAtom.eval (C.cell.envAt k g st.data)) = decide ((cx X).state ≠ .written) :=
      state_eval hb2 hcell
    rw [← Bool.not_not (stAtom.eval _), h]
    simp
  have eL : ∀ (o : Nat) (s : Sym) (x y : UInt64),
      WordAt st.data.dmem (g 22 + BitVec.ofNat 64 o) 8 x.toNat →
      s.eval (C.cell.envAt k g st.data) = y.toBitVec →
      (SBool.cmp .eq .W64 (.load 2 o 8) s).eval (C.cell.envAt k g st.data) =
        decide (x.toBitVec = y.toBitVec) := fun o s x y hx hy ↦ by
    show CmpOp.apply .eq .W64 ((Sym.load 2 o 8).eval _) (s.eval _) = _
    rw [load_word hb2 hx, hy, lane_eval, eq64_eval]
  have hc0 : WordAt st.data.dmem (g 22 + BitVec.ofNat 64 0) 8 (cx X).word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  have e0 := eL 0 (.var 30) _ _ hc0 hg.v0
  have e1 := eL 8 C.w1 _ _ hcell.c1 (hl1.eval_eq hg)
  have e2 := eL 16 C.w2 _ _ hcell.c2 (hl2.eval_eq hg)
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  have hk := consistent_of (as := cAtoms C.w1 C.w2 _ _ _ _) ⟨eS, e0, e1, e2, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, a48, rfl, hok, hcov, c0, c1, c2, c3, ckeep⟩ |
    ⟨hs, hb, hok, hab⟩ | ⟨hs, hb, hrw⟩ <;> rw [hs] at hpc
  · have hnw : (cx X).state ≠ .written := by simpa using hb _ _ _ _ hk
    exact .done _ (.inl (store_leaf H hC.cell hC.cellB hC.cellD hC.stored hC.storedA hA hnw rfl
      hok hcov c0 c1 c2 c3 ckeep LaneSym.v0 hl1 hl2 hm hpc))
  · have h := hb _ _ _ _ hk
    have hwr : (cx X).state = .written := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hne : (cx X).word ≠ X.v := fun he ↦ by
      obtain ⟨q0, q1, q2⟩ := word_eq_iff.1 he
      simp [q0, q1, q2] at h
    exact .done _ (.inr (conflict_leaf H hC.cell hC.cellB hC.cellD hC.exit hC.exitA hA hwr hne
      hok hC.covConf hab hm hpc))
  · have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hweq := word_eq_iff.2 ⟨h.1.1.2, h.1.2, h.2⟩
    split at hrw
    · next hR =>
      obtain ⟨hok, hsame⟩ := hrw
      obtain ⟨hv1, hv2⟩ := hz hR
      exact .done _ (.inr (same_leaf H hC.cell hC.cellB hC.cellD hC.exit hC.exitA hA h.1.1.1
        hweq hok hC.covSame
        (fun i hi ↦ by have := hsame i (by omega); rwa [Nat.mod_eq_of_lt hi] at this)
        (fun i hi ↦ by
          have := hsame (8 + i) (by omega)
          rwa [show 8 + (8 + i) = 16 + i by omega, show (8 + i) % 8 = i by omega] at this)
        (LaneSym.zero hv1) (LaneSym.zero hv2) hm hpc))
    · exact .done _ (.inr (same_leaf0 H hC.cell hC.cellB hC.cellD hC.exit hC.exitA hA h.1.1.1
        hweq hrw hC.covSame hm hpc))

/-- **Back from `grow_one<Event>`** at a cut of its own: to `grow`, nothing written. -/
theorem ret_grow (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.ret (RLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.ret (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X C.grow (PG X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (gret_leaf H hC.ret hC.grow hC.growA hA hok hcov hm hpc)

/-- **The event's place**: from `grow`, the new event's 32 bytes in the events' block
(`evSlot`). -/
theorem grow_next (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.grow (GLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.grow (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X C.evSlot (PV X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, a39, aof, h39, hof, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (evSlot_leaf H hC.grow hC.ev hC.evA hC.evB hA h39 hof hok hcov hm hpc)

/-- **The event pushed**: from `evSlot`, the event `Put(t, v)` and the length plus one written,
to `linked`. -/
theorem ev_next (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (hl1 : LaneSym X X.v.c1.lane C.w1) (hl2 : LaneSym X X.v.c2.lane C.w2)
    (W : WalkOf jt C.evSlot (VLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.evSlot (PV X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X C.linked (PL X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov, p0, p1, p2, p3, p4, p5⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (push_leaf H hC.ev hC.evB hC.linked hC.linkedA hA hok hcov p0 p1 p2 p3 p4 p5
    LaneSym.v0 hl1 hl2 hm hpc)

/-- **The event `Put`**: from the cell stored, an own cell to `linked`; any other's event pushed
(through `grow_one<Event>` if the events' `Vec` is full, back at `ret`), then `linked`; or a stop
entry in `grow_one`. -/
theorem stored_next (hp : Placed code k)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (H : LPre X fr os) (hC : C.Ok os) (W : WalkOf jt C.stored (TLeaf C))
    (fromRet : ∀ st', AtP k X C.ret (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ AtStop st') st')
    (fromGrow : ∀ st', AtP k X C.grow (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ AtStop st') st')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.stored (PT X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ AtStop st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hfl : Flag X (C.stored.envAt k g st.data).vars :=
    hA.p.2.2.choose_spec.choose_spec.choose_spec.2.2.2
  have eF := flag_eval hfl
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · trivial
    · trivial
    · exact retOk_of hC.storedR
  have hk := consistent_of (as := tAtoms _ _) ⟨eF, rfl, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, hok, hcov⟩ | ⟨hs, hb, a38, h38, hok, hcov⟩ |
    ⟨hs, hb, a38, h38, hok, hlim, hcov, hrsp, hrdi⟩ <;> rw [hs] at hpc
  · exact .done _ (.inl (own_leaf H hC.stored hC.linked hC.linkedA hA (hb _ _ hk) hok hcov hm
      hpc))
  · have h := hb _ _ hk
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact fromGrow st' (room_leaf H hC.stored hC.grow hC.growA hA h.1 h38 hok hcov hm h.2 hpc)
  · have h := hb _ _ hk
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact (grow_leaf hG H hC.stored hC.storedB hC.ret hC.retA hA h.1 h38 hok hlim hcov hrsp hrdi
      hm hpc).bind fun st'' h ↦ h.elim (fromRet st'') fun h ↦ .done _ (.inr h)

/-- **After `spread`**: to `exit`. -/
theorem spread_exit (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.afterSpread (ALeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.afterSpread (PX X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X C.exit (PX X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (keep_leaf H hC.after hC.exit hC.exitA rfl
    (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 hA id hok hcov hm hpc)

/-- **`spread` if the cell was linked**: from `linked`, `put` done at `exit` (through
`Segment::spread` for a linked cell), or a stop entry in `spread`. -/
theorem linked_next (hp : Placed code k) (hSp : SpreadSpec X.d.rt X.d.S) (H : LPre X fr os)
    (hC : C.Ok os) (W : WalkOf jt C.linked (LLeaf C)) (WA : WalkOf jt C.afterSpread (ALeaf C))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.linked (PL X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ AtStop st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  obtain ⟨hg, -, -, -, -, -, hw3, h48⟩ := hA.p
  have eL := linked_eval (E := C.linked.envAt k g st.data) h48
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · exact retOk_of hC.linkedR
    · trivial
  have hk := consistent_of (as := lAtoms _) ⟨eL, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ |
    ⟨hs, hb, hok, hcov⟩ <;> rw [hs] at hpc
  · refine (spread_leaf hSp H hC.linked hC.linkedB hC.after hC.afterA hC.vo hC.val hA
      (by simpa using hb _ hk) hok hlim hcov hrsp hrdi hrsi hrdx hm hpc).bind fun st'' h ↦ ?_
    rcases h with ⟨_, hS⟩ | h
    · exact (spread_exit hp H hC WA hS).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · have hput : X.d.s.put X.t X.v = s3 X := by
      have hne : (cx X).state ≠ .linked := by simpa using hb _ hk
      rw [put_s3 hw3]; simp [hne]
    exact .done _ (.inl (keep_leaf H hC.linked hC.exit hC.exitA hput s3_seg_own hA
      (fun ⟨hg, hdf, σ2, h2, tb2, hs, _⟩ ↦ ⟨hg, hdf, σ2, h2, tb2, hs, trivial⟩) hok hcov hm hpc))

/-- **A copy's run**: from `ens` (after `ensure(t)`), `put(t, v)` done at `exit`, or a stop
entry. -/
theorem run_ens (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadSpec X.d.rt X.d.S) (H : LPre X fr os) (hC : C.Ok os)
    (W : Walks C jt) (hl1 : LaneSym X X.v.c1.lane C.w1) (hl2 : LaneSym X X.v.c2.lane C.w2)
    (hz : C.sameRw = true → X.v.c1.lane.toNat = 0 ∧ X.v.c2.lane.toNat = 0)
    {st : MachineState} (hE : AtP k X C.ens (PN X fr) st)
    (hnl : NlimIn C fr := by intro _ h; cases h) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ AtStop st') st := by
  have fromGrow : ∀ st', AtP k X C.grow (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ AtStop st') st' :=
    fun _ ⟨_, hG'⟩ ↦ ((grow_next hp H hC W.g hG').bind fun _ ⟨_, hV⟩ ↦
      ev_next hp H hC hl1 hl2 W.v hV).mono fun _ h ↦ .inl h
  have fromRet : ∀ st', AtP k X C.ret (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ AtStop st') st' := by
    rcases W.r with hr | hr
    · rw [hr]; exact fromGrow
    · exact fun _ ⟨_, hR⟩ ↦ (ret_grow hp H hC hr hR).bind fromGrow
  have fromCell : ∀ st', AtP k X C.cell (PC X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ AtStop st') st' :=
    fun _ ⟨_, hc⟩ ↦ (cell_next hp H hC hl1 hl2 hz W.c hc).bind fun _ h ↦ h.elim
      (fun ⟨_, hT⟩ ↦ (stored_next hp hG H hC W.t fromRet fromGrow hT).bind fun _ h ↦ h.elim
        (fun ⟨_, hL⟩ ↦ linked_next hp hSp H hC W.l W.a hL) fun h ↦ .done _ (.inr h))
      fun h ↦ .done _ (.inl h)
  obtain ⟨_, hN⟩ := hE
  refine (ens_next hp hO H hC hnl W.n hN).bind fun st' h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cell hp H hC W.p hP).bind fromCell
  · exact fromCell st' h
  · exact .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
