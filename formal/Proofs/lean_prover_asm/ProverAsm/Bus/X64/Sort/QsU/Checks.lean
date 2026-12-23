module

public import ProverAsm.Bus.X64.Sort.QsU.Cuts
public import ProverAsm.Bus.X64.Sort.QsL.Code

/-!
# `quicksort<usize>`'s leaves' checks

The checks `QsU.Walks` decides on each walk's leaves, by the kernel. A turn's cut `tc eq t s` of the equal partition
(`eq`), its kind `t` (the step's first or second turn, the odd element's, the last on the copy), the count at the gap
(`s`); a turn's leaf into `B` (`tLeaf`): its edge's check, its writes (`tuW`: the count's element to the gap, the
turn's element `xS` to the count), the count after it (`cntS`); into the next turn the ghosts it moves (`tNx`); each
leaf of a turn's walk (`tOk`).
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open QsL (σOf limOf substG keeps condB)

@[expose] public section

/-- A turn's kind: the unrolled step's first or second, the odd element's, the last (on the copy). -/
inductive TK
  | t1
  | t2
  | ta
  | en
  deriving DecidableEq

/-- A turn's cut. -/
def tc : Bool → TK → Bool → Cut2
  | true, .t1 => te1
  | true, .t2 => te2
  | true, .ta => taE
  | true, .en => enE
  | false, .t1 => tl1
  | false, .t2 => tl2
  | false, .ta => taL
  | false, .en => enL

/-- Region 2's size: the gap and the turn's element, or the gap alone at the last turn. -/
def tw (t : TK) : Nat := if t = .en then 8 else 16

/-- The turn's element as the walk reads it: region 2 from `8`, or the copy (ghost 37). -/
def xS (t : TK) : Sym := if t = .en then .var 37 else .load 2 8 8

/-- The count after a turn, as the walk computes it. -/
def cntS : Bool → TK → Sym
  | true, t => .bin .sub .W64 (.bin .sub .W64 (.var 30) (.lit (2 ^ 64 - 1)))
      (.ite (.cmp .ult .W64 (.var 33) (xS t)) (.lit 1) (.lit 0))
  | false, .t1 => .bin .add .W64 (.var 30)
      (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (xS .t1) (.var 33)) (.lit 1) (.lit 0)))
  | false, .t2 => .bin .add .W64 (.bin .add .W64 (.var 47) (.var 46))
      (.ite (.cmp .ult .W64 (xS .t2) (.var 33)) (.lit 1) (.lit 0))
  | false, t => .bin .add .W64 (.var 30) (.ite (.cmp .ult .W64 (xS t) (.var 33)) (.lit 1) (.lit 0))

/-- A turn's writes: the turn's element after the gap unwritten (but at the last turn); the gap takes the count's
element and the count `x`, or the gap `x`. -/
def tuW (t : TK) (s : Bool) (ws : List Write) : Bool :=
  (List.range 8).all fun i =>
    (t == .en || findWrite 2 (8 + i) ws == none) &&
      (if s then findWrite 2 i ws == some (xS t, i)
      else findWrite 2 i ws == some (.load 3 0 8, i) && findWrite 3 i ws == some (xS t, i))

/-- **A turn's leaf** into `B`: its check (frame and GOT slot kept), `v`, `n`, the limit, the ancestor pivot kept,
the writes, the count; the count's element where `B` has it. -/
def tLeaf (eq : Bool) (t : TK) (s : Bool) (B : Cut2) (S : SState) : Bool :=
  let A := tc eq t s
  let σ := σOf B S
  edgeOk2 σ A B 2 S (limOf A) && keeps σ [20, 21, 22, 23] && tuW t s S.mem && sv σ 30 == cntS eq t &&
    (!(B.rs.any (·.1 == 36)) || sv σ 36 == substG σ leftA && sv σ 34 == .var 34) &&
    (!(B.rs.any (·.1 == 40)) || sv σ 40 == substG σ cntA)

/-- The pivot's swap back after a partition. -/
def bkc (eq z : Bool) : Cut2 := if eq then bkE z else bkL z

/-- The next pair's test: its second element before the step's end. -/
def c35 : SBool := .cmp .ult .W64 (.bin .add .W64 (.lit 16) (.var 31)) (.var 35)

/-- The pairs' end: the slice's end, no element left but the last turn's. -/
def cEnd : SBool :=
  .cmp .eq .W64 (.bin .add .W64 (.lit 16) (.var 31)) (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8)))

/-- The odd elements' end. -/
def cTa : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 44) (.lit 8)) (.var 32)

/-- `-8`. -/
def m8 : Nat := 2 ^ 64 - 8

/-- Into the next turn `t'` from a turn `t`, but the pivot, the base and the copy, which it keeps (`tNx`): the gap and
the turn's element moved on; the step's end, or the slice's end, as each cut has it; into the other partition's second
turn, the count the step's first's plus its bit. -/
def tMv (eq : Bool) : TK → TK → List (Nat × Sym) → Bool
  | .t1, .t2, σ => keeps σ [35] && sv σ 31 == .var 44 &&
      (eq || sv σ 46 == .var 30 && sv σ 30 == .bin .add .W64 (sv σ 46) (sv σ 47))
  | .t2, .t1, σ => keeps σ [35] && sv σ 44 == .bin .add .W64 (.lit 16) (.var 31) &&
      sv σ 31 == .bin .add .W64 (sv σ 44) (.lit m8)
  | .t2, .ta, σ => sv σ 44 == .bin .add .W64 (.lit 16) (.var 31) && sv σ 31 == .bin .add .W64 (sv σ 44) (.lit m8) &&
      sv σ 32 == .bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8))
  | .t2, .en, σ => sv σ 31 == .bin .add .W64 (.bin .add .W64 (.lit 16) (.var 31)) (.lit m8)
  | .ta, .ta, σ => keeps σ [32] && sv σ 31 == .var 44 && sv σ 44 == .bin .add .W64 (.var 44) (.lit 8)
  | .ta, .en, σ => sv σ 31 == .bin .add .W64 (.var 44) (.lit 0)
  | _, _, _ => false

/-- Into the next turn: the pivot, the base and the copy kept; the rest moved on (`tMv`). -/
def tNx (eq : Bool) (t t' : TK) (σ : List (Nat × Sym)) : Bool := keeps σ [33, 34, 37] && tMv eq t t' σ

/-- **A leaf of a turn's walk**: into the next turn's cut (both counts' places) under the walk's test, or after the
last turn into the pivot's swap back (both). -/
def tOk (eq : Bool) (t : TK) (s : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    let go := fun t' : TK => i == (tc eq t' true).i &&
      [true, false].all fun s' => tLeaf eq t s (tc eq t' s') lf.S && tNx eq t t' (σOf (tc eq t' s') lf.S)
    match t with
    | .t1 => go .t2
    | .t2 => (condB c35 true lf && go .t1) || (condB c35 false lf && condB cEnd false lf && go .ta) ||
        (condB c35 false lf && condB cEnd true lf && go .en)
    | .ta => (condB cTa false lf && go .ta) || (condB cTa true lf && go .en)
    | .en => i == (bkc eq true).i && [true, false].all fun z => tLeaf eq t s (bkc eq z) lf.S
  | _ => false

/-! ## The pivot's swap and the partition's start -/

/-- A swap's writes: region `ra`'s word region `rb`'s, and back (one region written with itself when `ra = rb`). -/
def swW (ra rb : Nat) (ws : List Write) : Bool :=
  (List.range 8).all fun t => findWrite ra t ws == some (.load rb (8 * (t / 8)) 8, t % 8) &&
    findWrite rb t ws == some (.load ra (8 * (t / 8)) 8, t % 8)

/-- The pivot's region: region 3, or `v[0]` (region 2) when `z`. -/
def rpv (z : Bool) : Nat := if z then 2 else 3

/-- The ancestor pivot's region at the ancestor test. -/
def ranc (z : Bool) : Nat := if z then 3 else 4

/-- An edge from the pivot's swap into a partition's start `B`: its check, `v`, `n`, the limit, the ancestor pivot
kept, the swap's writes. -/
def swEdge (A B : Cut2) (rp : Nat) (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 2 lf.S (limOf A) && keeps (σOf B lf.S) [20, 21, 22, 23] && swW 2 rp lf.S.mem

/-- The ancestor test: the ancestor pivot below the pivot, the partition by `<`; else the equal partition. -/
def ancC (z : Bool) : SBool := .cmp .ult .W64 (.load (ranc z) 0 8) (.load (rpv z) 0 8)

/-- **A leaf of the ancestor test's walk**: into the partitions' starts. -/
def anOk (b z : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => (i == psl.i && condB (ancC z) true lf && swEdge (an b z) psl (rpv z) lf) ||
      (i == pse.i && condB (ancC z) false lf && swEdge (an b z) pse (rpv z) lf)
  | _ => false

/-- **A leaf of the pivot's swap without an ancestor pivot**: into the partition by `<`. -/
def pzOk (z : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => i == psl.i && swEdge (pz z) psl (rpv z) lf
  | _ => false

/-- The slice's end less `8`: `v + 8 n - 8`. -/
def end8 : Sym := .bin .add .W64 (.lit m8) (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8)))

/-- A partition's start's test: fewer than `4` elements (`v + 16` not below the end less `8`). -/
def c4 : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (.var 20) (.lit 16)) end8)

/-- A partition's start `ps i` of the equal partition or not. -/
def psc (eq : Bool) : Cut2 := if eq then pse else psl

/-- **A leaf of a partition's start's walk**: into the first turn, the count `0`, the gap `v[1]`, the copy `v[1]`;
or, with fewer than `4` elements, a leaf the loop's state rules out. -/
def psOk (eq : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    let B := tc eq .t1 true
    let σ := σOf B lf.S
    condB c4 true lf ||
      (i == B.i && edgeOk2 σ (psc eq) B 2 lf.S (limOf (psc eq)) && keeps σ [20, 21, 22, 23] && sv σ 30 == .lit 0 &&
        sv σ 34 == .bin .add .W64 (.var 20) (.lit 8) && sv σ 33 == .load 2 0 8 && sv σ 37 == .load 2 8 8 &&
        sv σ 44 == .bin .add .W64 (.var 20) (.lit 16) && sv σ 35 == end8 &&
        sv σ 31 == .bin .add .W64 (.bin .add .W64 (.var 20) (.lit 16)) (.lit m8) && lf.S.mem.isEmpty)
  | _ => false

/-! ## The pivot's swap back, the call on the left part, the entry -/

/-- The right part's start, after the pivot. -/
def nextU : Sym := .bin .add .W64 (.lit 8) cntA

/-- The right part's length `n - (k + 1)`, as the equal partition's swap back computes it. -/
def restU : Sym := .bin .sub .W64 (.var 21) (.bin .add .W64 (.var 30) (.lit 1))

/-- The count past `n`, which a bounds check stops on. -/
def cntOut : SBool := .not (.cmp .ult .W64 (.var 30) (.var 21))

/-- The pivot back to the count's region: region 3, or `v[0]` when the count is `0`. -/
def rz (z : Bool) : Nat := if z then 2 else 3

/-- An edge into the loop's head gives `v`, `n`, the limit `l`, the ancestor pivot `a`, the candidates. -/
def σLpU (σ : List (Nat × Sym)) (v n l a : Sym) : Bool :=
  sv σ 20 == v && sv σ 21 == n && sv σ 22 == l && sv σ 23 == a && sv σ 25 == vBOf v n && sv σ 26 == vCOf v n

/-- An edge into the small sort, `v` and `n` given. -/
def σSm (σ : List (Nat × Sym)) (v n : Sym) : Bool := sv σ 20 == v && sv σ 21 == n

/-- **A leaf of the equal partition's swap back** `bkE z`: the count past `n`, ruled out; the small sort on the right
part below `33` elements, else the loop's head on it, no ancestor pivot. -/
def bkEOk (z : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .stuck _ => condB cntOut true lf
  | .at i => swW 2 (rz z) lf.S.mem &&
      ((i == sm.i && condB (.cmp .ult .W64 restU (.lit 33)) true lf &&
          edgeOk2 (σOf sm lf.S) (bkE z) sm 2 lf.S (limOf (bkE z)) && σSm (σOf sm lf.S) nextU restU) ||
        (i == lp.i && condB (.cmp .ult .W64 restU (.lit 33)) false lf &&
          edgeOk2 (σOf lp lf.S) (bkE z) lp 2 lf.S (limOf (bkE z)) && σLpU (σOf lp lf.S) nextU restU (.var 22) (.lit 0)))
  | _ => false

/-- **A leaf of the other partition's swap back** `bkL z`: the count past `n`, ruled out; the call of `quicksort`
(`lQ`) on the left part, back at `rc` with the pivot's address, the right part and its length. -/
def bkLOk (lQ : Label) (z : Bool) (lf : Leaf) : Bool :=
  match lf.stop with
  | .stuck _ => condB cntOut true lf
  | .call l i => l == lQ && i == rc.i && swW 2 (rz z) lf.S.mem &&
      callOk2 (σOf rc lf.S) [] [] (bkL z) rc 2 lf.S (limOf (bkL z)) (if z then [] else [(2, 0, 8)]) [] &&
      sv (σOf rc lf.S) 22 == .var 22 && sv (σOf rc lf.S) 41 == cntA && sv (σOf rc lf.S) 42 == nextU &&
      sv (σOf rc lf.S) 43 == QsL.restN && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some (.var 30) && lf.S.reg .rdx == some (.var 23) &&
      lf.S.reg .rcx == some (.un .trunc .W32 (.var 22))
  | _ => false

/-- **A leaf after the call on the left part**: the small sort on the right part below `33` elements, else the loop's
head on it, the pivot the ancestor. -/
def rcOk (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => (i == sm.i && condB (.cmp .ult .W64 (.var 43) (.lit 33)) true lf &&
        edgeOk2 (σOf sm lf.S) rc sm 2 lf.S (limOf rc) && σSm (σOf sm lf.S) (.var 42) (.var 43)) ||
      (i == lp.i && condB (.cmp .ult .W64 (.var 43) (.lit 33)) false lf &&
        edgeOk2 (σOf lp lf.S) rc lp 2 lf.S (limOf rc) && σLpU (σOf lp lf.S) (.var 42) (.var 43) (.var 22) (.var 41))
  | _ => false

/-- **A leaf of the entry**: the small sort below `33` elements, else the loop's head, the entry's ancestor pivot. -/
def entOk (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => (i == sm.i && condB QsL.c33 false lf && edgeOk2 (σOf sm lf.S) entry sm 2 lf.S (limOf entry) &&
        σSm (σOf sm lf.S) (.var 5) (.var 4)) ||
      (i == lp.i && condB QsL.c33 true lf && edgeOk2 (σOf lp lf.S) entry lp 2 lf.S (limOf entry) &&
        σLpU (σOf lp lf.S) (.var 5) (.var 4) (.un .trunc .W32 (.var 2)) (.var 3))
  | _ => false

end

end ProverAsm.Bus.X64.Sort.QsU
