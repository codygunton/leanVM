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

end

end ProverAsm.Bus.X64.Sort.QsU
