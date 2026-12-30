module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a copy's cuts, its leaves' kinds, steps

A copy of `put` (`PutKit.Setup`) has the same blocks as any other, in its own order, with its own
registers (the not-own flag, the events' length) and its own cuts. A copy runs from its cut after
`ensure(t)` to its cut after `put` (`PutKit.RunW`, `PutKit.Run`), given its cuts (`Cuts`,
`Cuts.Ok`) and its walks (`Walks`): each walk's leaves, in any order, each of a kind the run
dispatches (`NLeaf`, `PLeaf`, `CLeaf`, `TLeaf`, `RLeaf`, `GLeaf`, `VLeaf`, `LLeaf`, `ALeaf`).

A leaf's kind names what its conditions decide through their atoms (`Consistent`): the walk's
branch conditions are the copy's, in its block order, over atoms every copy shares (the own
ranges' tests `nAtoms`, the store's `cAtoms`, the event's `tAtoms`, the old state's `lAtoms`). A
copy proves each leaf's kind from its walks' checks (`edgeOk2`, `callOk2`, the leaves' values, by
`decide +kernel` in its walks' module) and the kind's conditions by `decide +kernel` over the
atoms' values.

The steps every copy shares (`PutKit.StepsL` and `PutKit.RunW` have the others):

- `stored_next`: the event, through `grow_one<Event>` (`ret_grow` when it returns to a cut of its
  own); `grow_next`: the new event's place;
- `spread_exit`: after `Segment::spread`.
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
  /-- The page table is only read. -/
  pgRo : 2 ∈ C.pgSlot.ro := by decide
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
(the not-own flag `a34`); the bounds panic for an own cell, its page past the table (dead:
`ownPaged_page_lt`); the page's slot for a cell in the second range (the flag `a34`) or the first
(the flag zero), its page in the table; each walk also writing the copy's `nlim`. -/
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
  (lf.stop = .at 9665 ∧
    ∀ a b c d, Consistent (nAtoms a b c d) lf.conds = true → ((!c || (!a && !b)) && d) = true) ∨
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

/-- **Back from `grow_one<Event>`** at a cut of its own: to `grow`, nothing written. -/
theorem ret_grow {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.ret (RLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.ret (PG X fr) g st) :
    Eventually E.tr (AtP k X C.grow (PG X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine At2.walkE hR hp hA (cut0 hR hI hC.ret hA.p.1 _) hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (gret_leaf H hC.ret hC.grow hC.growA hA hok hcov hm hpc)

/-- **The event's place**: from `grow`, the new event's 32 bytes in the events' block
(`evSlot`). -/
theorem grow_next {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.grow (GLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.grow (PG X fr) g st) :
    Eventually E.tr (AtP k X C.evSlot (PV X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine At2.walkE hR hp hA (cut0 hR hI hC.grow hA.p.1 _) hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, a39, aof, h39, hof, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (evSlot_leaf H hC.grow hC.ev hC.evA hC.evB hA h39 hof hok hcov hm hpc)

/-- **The event `Put`**: from the cell stored, an own cell to `linked`; any other's event pushed
(through `grow_one<Event>` if the events' `Vec` is full, back at `ret`), then `linked`; or a stop
entry in `grow_one`. -/
theorem stored_next {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (H : LPre X fr os) (hC : C.Ok os) (W : WalkOf jt C.stored (TLeaf C))
    (fromRet : ∀ st', AtP k X C.ret (PG X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ E.Stp st') st')
    (fromGrow : ∀ st', AtP k X C.grow (PG X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ E.Stp st') st')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.stored (PT X fr) g st) :
    Eventually E.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ E.Stp st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hfl : Flag X (C.stored.envAt k g st.data).vars :=
    hA.p.2.2.choose_spec.choose_spec.choose_spec.2.2.2
  have eF := flag_eval hfl
  refine At2.walkE hR hp hA (cut0 hR hI hC.stored hA.p.1 _) hw (allOf_of_forall fun lf hlf ↦ ?_)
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
    exact (grow_leaf hF hI hG H hC.stored hC.storedB hC.ret hC.retA hA h.1 h38 hok hlim hcov hrsp hrdi
      hm h.2 hpc).bindR fun st'' h ↦ h.elim (fromRet st'') fun h ↦ .done _ (.inr h)

/-- **After `spread`**: to `exit`. -/
theorem spread_exit {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.afterSpread (ALeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.afterSpread (PX X fr) g st) :
    Eventually E.tr (AtP k X C.exit (PX X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine At2.walkE hR hp hA (cut0 hR hI hC.after hA.p.1 _) hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (keep_leaf H hC.after hC.exit hC.exitA rfl
    (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 hA id hok hcov hm hpc)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
