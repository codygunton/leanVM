module

public import ProverAsm.Bus.X64.Sort.QsL.PivStep
public import ProverAsm.Bus.X64.Sort.QsL.Edges
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# A Lomuto `quicksort`'s code, by its walks

`Code s`: a monomorph of shape `s`, its code, jump table, its callees' labels, and its walks from the cuts with their
checks, which its own module decides on its walks. A walk is checked leaf by leaf (`lpOk`, `m3Ok`, `anOk`): its stop,
the conditions the step needs (`condB`), the ghosts the edge gives (`σOf`) and the edge's checks into every cut the
step may take it to.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Commit.X64.Finish (tailOk)

@[expose] public section

/-! ## Conditions -/

/-- The entry's test: `33` elements or more. -/
def c33 : SBool := .not (.cmp .ult .W64 (.var 4) (.lit 33))

/-- The limit's low 32 bits are `0`. -/
def limZ : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 22) (.var 22)) (.lit 0)

/-- The ancestor pivot is none. -/
def ancZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0)

/-- The ancestor test: the ancestor pivot's key (region 2) not below the pivot's (region 1). -/
def anLe (s : Shape) : SBool := .not (.cmp .ult .W64 (.load 2 s.ko 8) (.load 1 s.ko 8))

/-- The leaf's conditions say `c` is `b`, directly or negated. -/
def condB (c : SBool) (b : Bool) (lf : Leaf) : Bool :=
  lf.conds.contains (c, b) || lf.conds.contains (.not c, !b)

/-! ## Ghosts -/

/-- The ghosts `20` to `23` an edge gives: `v`, `n`, the limit, the ancestor pivot. -/
def σHas (σ : List (Nat × Sym)) (v n l a : Sym) : Bool :=
  sv σ 20 == v && sv σ 21 == n && sv σ 22 == l && sv σ 23 == a

/-- The limit kept, as the code computes it: itself or its low 32 bits. -/
def keep22 (x : Sym) : Bool := x == .var 22 || x == .un .trunc .W32 (.var 22)

/-- The limit decremented, as the code computes it. -/
def dec22 (x : Sym) : Bool :=
  x == .bin .sub .W32 (.var 22) (.lit 1) || x == .bin .sub .W32 (.un .trunc .W32 (.var 22)) (.lit 1)

/-- An edge's ghosts after the head's choice of the pivot: `v`, `n`, the ancestor pivot kept, the limit decremented,
the pivot's offset `piv`'s. -/
def σPiv (σ : List (Nat × Sym)) (piv : Sym → Bool) : Bool :=
  sv σ 20 == .var 20 && sv σ 21 == .var 21 && dec22 (sv σ 22) && sv σ 23 == .var 23 && piv (sv σ 24)

/-- An edge into a cut with the pivot's address (ghost 29): it is `v` plus the pivot's offset. -/
def al29 (B : Cut2) (σ : List (Nat × Sym)) : Bool :=
  !(B.rs.any (·.1 == 29)) || sv σ 29 == .bin .add .W64 (sv σ 20) (sv σ 24)

/-! ## The walks' leaves -/

variable (s : Shape)

/-- An edge into `B` from `A` at the leaf `lf` after the pivot's choice: its check, the ghosts `σPiv`. -/
def edgeP (A B : Cut2) (piv : Sym → Bool) (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 1 lf.S limF && σPiv (σOf B lf.S) piv && al29 B (σOf B lf.S)

/-- The edges into the partitions' starts `P r o`, the pivot's offset `piv`'s and the same in each. -/
def edgesPc (A : Cut2) (P : Nat → Int → Cut2) (piv : Sym → Bool) (lf : Leaf) : Bool :=
  edgeP A (P 1 0) piv lf && edgeP A (P 1 s.sz) piv lf && edgeP A (P 2 0) piv lf &&
    sv (σOf (P 1 0) lf.S) 24 == sv (σOf (P 2 0) lf.S) 24 && sv (σOf (P 1 s.sz) lf.S) 24 == sv (σOf (P 2 0) lf.S) 24

/-- The edges into the ancestor test, the pivot's offset `piv`'s and the same in each. -/
def edgesAn (A : Cut2) (piv : Sym → Bool) (lf : Leaf) : Bool :=
  condB ancZ false lf && edgeP A (anC s false) piv lf && edgeP A (anC s true) piv lf &&
    sv (σOf (anC s false) lf.S) 24 == sv (σOf (anC s true) lf.S) 24

/-- A leaf of the loop's head: the tail call of `heapsort` (`lH`) on `v`, `n`; the call of `median3_rec` (`lM`) on
the three runs of `n / 8` at the candidates; or, the limit not spent, the pivot a candidate (`pick3`), to the
ancestor test (an ancestor pivot) or the partition. -/
def lpOk (lH lM : Label) (lf : Leaf) : Bool :=
  match lf.stop with
  | .out l => l == lH && tailOk 96 (lp s).toCut lf.S limF && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some (.var 21)
  | .call l i => l == lM && i == s.iM3 && condB limZ false lf &&
      callOk2 (σOf (m3 s) lf.S [28]) [(.rax, 28)] [] (lp s) (m3 s) 1 lf.S limF [] [] &&
      σHas (σOf (m3 s) lf.S [28]) (.var 20) (.var 21) (sv (σOf (m3 s) lf.S [28]) 22) (.var 23) &&
      keep22 (sv (σOf (m3 s) lf.S [28]) 22) &&
      lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.var 20) &&
      lf.S.reg .rsi == some s.vB && lf.S.reg .rdx == some s.vC && lf.S.reg .rcx == some (q8Of (.var 21))
  | .at i => condB limZ false lf &&
      ((i == s.iAn && edgesAn s (lp s) (pick3 s) lf) || (i == s.iPl && edgesPc s (lp s) (pl s) (pick3 s) lf))
  | _ => false

/-- The pivot's offset after `median3_rec`: its result less `v`. -/
def m3Off (x : Sym) : Bool := x == .bin .sub .W64 (.var 28) (.var 20)

/-- A leaf after `median3_rec`: to the ancestor test (an ancestor pivot) or the partition. -/
def m3Ok (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => (i == s.iAn && edgesAn s (m3 s) m3Off lf) || (i == s.iPl && edgesPc s (m3 s) (pl s) m3Off lf)
  | _ => false

/-- An edge from the ancestor test, its ghosts kept. -/
def edgeK (A B : Cut2) (lf : Leaf) : Bool :=
  edgeOk2 (σOf B lf.S) A B 1 lf.S limF &&
    (sv (σOf B lf.S) 20 == .var 20 && sv (σOf B lf.S) 21 == .var 21 && sv (σOf B lf.S) 22 == .var 22 &&
      sv (σOf B lf.S) 23 == .var 23 && sv (σOf B lf.S) 24 == .var 24) && al29 B (σOf B lf.S)

/-- A leaf of the ancestor test `A`: the pivot at most the ancestor pivot (`anLe`), to the equal partition; else to
the partition. -/
def anOk (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
      (i == s.iPe && condB (anLe s) true lf && edgeK A (pe s 1 0) lf && edgeK A (pe s 1 s.sz) lf &&
          edgeK A (pe s 2 0) lf) ||
        (i == s.iPl && condB (anLe s) false lf && edgeK A (pl s 1 0) lf && edgeK A (pl s 1 s.sz) lf &&
          edgeK A (pl s 2 0) lf)
  | _ => false

/-- **A monomorph of the Lomuto `quicksort`** of shape `s`: its code, jump table, the labels of the small sort,
`heapsort` and `median3_rec`, and its walks with their checks. -/
structure Code (s : Shape) where
  code : List Directive
  jt : List (Nat × Nat)
  smallL : Label
  heapL : Label
  m3L : Label
  /-- The entry: the loop's head from `33` elements, else the small sort's tail call. -/
  wE : ∃ S0 S1, run code jt (cuts s) (entry s).i (entry s).S = some
      [⟨[(c33, true)], S0, .at s.iLp⟩, ⟨[(c33, false)], S1, .out smallL⟩] ∧
    edgeOk2 (σE s) (entry s) (lp s) 1 S0 limF = true ∧ tailOk 96 (entry s).toCut S1 limF = true ∧
    S1.reg .rdi = some (.var 5) ∧ S1.reg .rsi = some (.var 4)
  /-- The loop's head. -/
  wLp : ∃ lv, run code jt (cuts s) (lp s).i (lp s).S = some lv ∧ lv.all (lpOk s heapL m3L) = true
  /-- After `median3_rec`. -/
  wM3 : ∃ lv, run code jt (cuts s) (m3 s).i (m3 s).S = some lv ∧ lv.all (m3Ok s) = true
  /-- The ancestor test. -/
  wAn : ∀ b, ∃ lv, run code jt (cuts s) (anC s b).i (anC s b).S = some lv ∧ lv.all (anOk s (anC s b)) = true

end

end ProverAsm.Bus.X64.Sort.QsL
