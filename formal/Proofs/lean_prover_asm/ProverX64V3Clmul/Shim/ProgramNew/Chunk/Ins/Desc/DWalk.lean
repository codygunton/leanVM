module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.KWalk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.KWalk

/-!
# The descent's walks

From `DC L` (a node of `L` entries, the length a known value, `Match.withKnownBytes`), one walk per
`L ≤ 11`; the search loop unrolls, and each leaf ends at an index `i`:

- `F i`: the key found at `i`, to the entry `PG`;
- `N i`: below the key at `i` in an internal node, to the child's load `DN i`;
- `I`: a non-full leaf's insert at its end (`i = L`), to `PG`, the entry written;
- `M i`: a non-full leaf's insert at `i < L`, its keys' `memmove`, to `LM1 i`;
- `S i`: a full leaf (`L = 11`), `malloc(368)` for its split, to `SA i`.

`leafOk L` decides that a leaf is one of these (its edge's check among them); `walk_ok` checks it
for every leaf of every walk. From `DN i`, one walk per `i`, to `DC`.

Each check is one `decide +kernel` that runs the walk and checks its leaves (`dChk`, `dnChk`, as
`SplitWalk`'s). The leaves are not written down (`sym_walk`): the loop's `seta %dl; sbbb $0, %dl`
puts RDX's value twice into its next value, so a leaf after `i` rounds has `2^i` copies of it as a
literal, and the literals, not the checks, took most of the module's time. The kernel reads RDX's
value only where a check does.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The child's load -/

/-- **The child's load** (`.LBB188_148 + 3`) at index `i`: region `11` the internal node (`464`
bytes), RAX the height left less one. -/
def DN (i : Nat) : Cut2 :=
  mk (label_148Offset + 3) ((.rdi, .ptr 11 0) :: (.rax, .var 83) :: (.r10, .lit i) ::
    (.r14, .var 78) :: keepR) insW (extra := [(80, 464)]) (born := [11])

/-- The descent's cuts' directives (the child's load among them). -/
theorem dcuts_eq : dcuts = cuts ++ [label_148Offset + 3] := rfl

/-- The walk's start at `DC L`: the node's length known. -/
def SD (L : Nat) : SState := (DC L).S.withKnownBytes 11 362 2 (.lit L)

/-! ## The edges -/

/-- The height left is `0` (`RAX - 1` borrows). -/
def hcond : SBool := .cmp .ult .W64 (.var 83) (.lit 1)

/-- `DC → PG`, found at `i`: the entry's index, the node, its `Vec` (`96 + 24 i` in the node). -/
def σF (i : Nat) : List (Nat × Sym) :=
  [(79, .lit i), (80, .ptr 11 0), (85, .ptr 11 ((96 + 24 * i : Nat) : Int))]

/-- `DC → PG`, inserted at `i`: `σF`'s, the length one more. -/
def σI (i : Nat) : List (Nat × Sym) :=
  [(71, .bin .add .W64 (.var 71) (.lit 1)), (79, .lit i), (80, .ptr 11 0),
    (85, .ptr 11 ((96 + 24 * i : Nat) : Int))]

/-- `DC → DN i`: the height left less one. -/
def σN : List (Nat × Sym) := [(83, .bin .sub .W64 (.var 83) (.lit 1))]

/-- `DC → LM1 i`: the keys' bytes moved, the length. -/
def σM (L i : Nat) : List (Nat × Sym) := [(84, .lit (8 * (L - i))), (85, .lit L)]

/-- The insert's writes at the end `L`: the key, the entry's `Vec`, the length; the frame. -/
def limI (L : Nat) : List (Nat × Nat × Nat) :=
  [(0, 0, fsz), (11, 8 + 8 * L, 16 + 8 * L), (11, 96 + 24 * L, 120 + 24 * L), (11, 362, 364)]

/-- The entry written at `i`, the length `len`: the key (`78`), a `Vec` of capacity `0`, buffer `2`, length `0`; the
length `L + 1`. -/
def insWritesS (len : Sym) (i : Nat) (S : SState) : Bool :=
  (List.range 8).all fun t =>
    findWrite 11 (8 + 8 * i + t) S.mem == some (.var 78, t) &&
    findWrite 11 (96 + 24 * i + t) S.mem == some (.lit 0, t) &&
    findWrite 11 (104 + 24 * i + t) S.mem == some (.lit 2, t) &&
    findWrite 11 (112 + 24 * i + t) S.mem == some (.lit 0, t) &&
    (decide (2 ≤ t) || findWrite 11 (362 + t) S.mem == some (len, t))

/-- The entry written at the end `L`, the length `L + 1`. -/
def insWrites (L i : Nat) (S : SState) : Bool := insWritesS (.lit (L + 1)) i S

/-- `memmove`'s arguments: the keys from `i` one slot up, `8 (L - i)` bytes. -/
def mmArgs (L i : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 11 ((16 + 8 * i : Nat) : Int)) &&
    S.reg .rsi == some (.ptr 11 ((8 + 8 * i : Nat) : Int)) &&
    S.reg .rdx == some (.lit (8 * (L - i))) && S.reg .rsp == some (.ptr 0 0)

/-- `malloc`'s arguments: `368` bytes. -/
def mallocArgs (S : SState) : Bool :=
  S.reg .rdi == some (.lit 368) && S.reg .rsp == some (.ptr 0 0)

/-- `memmove`'s range: the keys from `i + 1` on. -/
def climM (L i : Nat) : List (Nat × Nat × Nat) := [(11, 16 + 8 * i, 16 + 8 * L)]

/-- Found at `i`. -/
def okF (L i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at PG.i && decide (i < L) && edgeOk2 (σF i) (DC L) PG 11 lf.S [(0, 0, fsz)] &&
    writesWithin lf.S [(0, 0, fsz)] &&
    ((DC L).dirty ++ [(0, 0, fsz)]).all (covered (σF i) [] (DC L) PG)

/-- Below the key at `i` of an internal node. -/
def okN (L i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at (DN i).i && lf.conds.contains (hcond, false) && decide (i ≤ L) &&
    edgeOk2 σN (DC L) (DN i) 11 lf.S [] && writesWithin lf.S [] &&
    (DC L).dirty.all (covered σN [] (DC L) (DN i))

/-- A leaf's insert at its end. -/
def okI (L : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at PG.i && lf.conds.contains (hcond, true) && decide (L < 11) &&
    edgeOk2 (σI L) (DC L) PG 11 lf.S (limI L) && writesWithin lf.S (limI L) && insWrites L L lf.S &&
    ((DC L).dirty ++ [(0, 0, fsz)]).all (covered (σI L) [] (DC L) PG)

/-- A leaf's insert at `i < L`: the keys' `memmove`. -/
def okM (L i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call "memmove" (LM1 i).i && lf.conds.contains (hcond, true) && decide (i < L) &&
    decide (L < 11) && callOk2 (σM L i) [] [] (DC L) (LM1 i) 12 lf.S [(0, 0, fsz)] (climM L i) [] &&
    writesWithin lf.S [(0, 0, fsz)] &&
    mmArgs L i lf.S && ((DC L).dirty ++ [(0, 0, fsz)]).all (covered (σM L i) [] (DC L) (LM1 i))

/-- A full leaf's split for a key at `i`: `malloc(368)`. -/
def okS (L i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call "malloc" (SA i).i && lf.conds.contains (hcond, true) && decide (L = 11) &&
    decide (i ≤ 11) && callOk2 [] [(.rax, 81)] [] (DC L) (SA i) 12 lf.S [(0, 0, fsz)] [] [] &&
    writesWithin lf.S [(0, 0, fsz)] &&
    mallocArgs lf.S && ((DC L).dirty ++ [(0, 0, fsz)]).all (covered [] [81] (DC L) (SA i))

/-- **A leaf of the descent's walk** at a node of `L` entries. -/
def leafOk (L : Nat) (lf : Leaf) : Bool :=
  okI L lf || (List.range 12).any fun i => okF L i lf || okN L i lf || okM L i lf || okS L i lf

/-! ## The walks and their checks -/

/-- The walk `t` ends, each leaf passing `p`. -/
def allLeaves (t : Option (List Leaf)) (p : Leaf → Bool) : Bool :=
  match t with
  | some lv => lv.all p
  | none => false

/-- A walk that passes `allLeaves` ends, its leaves passing `p`. -/
theorem allLeaves_some {t : Option (List Leaf)} {p : Leaf → Bool} (h : allLeaves t p = true) :
    ∃ lv, t = some lv ∧ lv.all p = true := by
  match t, h with
  | some lv, h => exact ⟨lv, rfl, h⟩

/-- The descent's walk at `L` entries, its leaves checked. -/
def dChk (L : Nat) : Bool := allLeaves (run code jt dcuts (DC L).i (SD L)) (leafOk L)

theorem okD0 : dChk 0 = true := by decide +kernel
theorem okD1 : dChk 1 = true := by decide +kernel
theorem okD2 : dChk 2 = true := by decide +kernel
theorem okD3 : dChk 3 = true := by decide +kernel
theorem okD4 : dChk 4 = true := by decide +kernel
theorem okD5 : dChk 5 = true := by decide +kernel
theorem okD6 : dChk 6 = true := by decide +kernel
theorem okD7 : dChk 7 = true := by decide +kernel
theorem okD8 : dChk 8 = true := by decide +kernel
theorem okD9 : dChk 9 = true := by decide +kernel
theorem okD10 : dChk 10 = true := by decide +kernel
theorem okD11 : dChk 11 = true := by decide +kernel

/-- Each descent's walk passes its check. -/
theorem walk_chk : ∀ L, L ≤ 11 → dChk L = true
  | 0, _ => okD0
  | 1, _ => okD1
  | 2, _ => okD2
  | 3, _ => okD3
  | 4, _ => okD4
  | 5, _ => okD5
  | 6, _ => okD6
  | 7, _ => okD7
  | 8, _ => okD8
  | 9, _ => okD9
  | 10, _ => okD10
  | 11, _ => okD11
  | _ + 12, h => absurd h (by omega)

/-- Each descent's walk runs. -/
theorem walk_some (L : Nat) (hL : L ≤ 11) : ∃ lv, run code jt dcuts (DC L).i (SD L) = some lv :=
  (allLeaves_some (walk_chk L hL)).imp fun _ h => h.1

/-- **Every leaf of the descent's walk at `L` entries** is one of the five kinds. -/
theorem walk_ok (L : Nat) (hL : L ≤ 11) (lv : List Leaf)
    (h : run code jt dcuts (DC L).i (SD L) = some lv) : lv.all (leafOk L) = true := by
  obtain ⟨lv', h', hok⟩ := allLeaves_some (walk_chk L hL)
  obtain rfl := Option.some.inj (h.symm.trans h')
  exact hok

/-- `DN i → DC`: the child's address, edge `i` of the node. -/
def σDN (i : Nat) : List (Nat × Sym) := [(80, .load 11 (368 + 8 * i) 8)]

/-- A leaf of the child's load at `i`. -/
def dnOk (i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at label_143Offset && edgeOk2 (σDN i) (DN i) (DC 0) 11 lf.S [] &&
    edgeOk2 (σDN i) (DN i) (DC 11) 11 lf.S [] && writesWithin lf.S [] &&
    (DN i).dirty.all (covered (σDN i) [] (DN i) (DC 0)) &&
    (DN i).dirty.all (covered (σDN i) [] (DN i) (DC 11))

/-- The child's load's walk at `i`, its leaves checked. -/
def dnChk (i : Nat) : Bool := allLeaves (run code jt dcuts (DN i).i (DN i).S) (dnOk i)

theorem okN0 : dnChk 0 = true := by decide +kernel
theorem okN1 : dnChk 1 = true := by decide +kernel
theorem okN2 : dnChk 2 = true := by decide +kernel
theorem okN3 : dnChk 3 = true := by decide +kernel
theorem okN4 : dnChk 4 = true := by decide +kernel
theorem okN5 : dnChk 5 = true := by decide +kernel
theorem okN6 : dnChk 6 = true := by decide +kernel
theorem okN7 : dnChk 7 = true := by decide +kernel
theorem okN8 : dnChk 8 = true := by decide +kernel
theorem okN9 : dnChk 9 = true := by decide +kernel
theorem okN10 : dnChk 10 = true := by decide +kernel
theorem okN11 : dnChk 11 = true := by decide +kernel

/-- Each child's load's walk passes its check. -/
theorem walkN_chk : ∀ i, i ≤ 11 → dnChk i = true
  | 0, _ => okN0
  | 1, _ => okN1
  | 2, _ => okN2
  | 3, _ => okN3
  | 4, _ => okN4
  | 5, _ => okN5
  | 6, _ => okN6
  | 7, _ => okN7
  | 8, _ => okN8
  | 9, _ => okN9
  | 10, _ => okN10
  | 11, _ => okN11
  | _ + 12, h => absurd h (by omega)

/-- Each child's load's walk runs. -/
theorem walkN_some (i : Nat) (hi : i ≤ 11) :
    ∃ lv, run code jt dcuts (DN i).i (DN i).S = some lv :=
  (allLeaves_some (walkN_chk i hi)).imp fun _ h => h.1

/-- **The child's load at `i`**: each leaf to the descent at the child. -/
theorem walkN_ok (i : Nat) (hi : i ≤ 11) (lv : List Leaf)
    (h : run code jt dcuts (DN i).i (DN i).S = some lv) : lv.all (dnOk i) = true := by
  obtain ⟨lv', h', hok⟩ := allLeaves_some (walkN_chk i hi)
  obtain rfl := Option.some.inj (h.symm.trans h')
  exact hok

/-- `DC L` is `DC 0` below eleven entries, `DC 11` at eleven: only the calls' return differs. -/
theorem DC_lt {L : Nat} (h : L < 11) : DC L = DC 0 := by
  unfold DC dret; simp only [h, (by decide : (0 : Nat) < 11), ↓reduceIte]

theorem DC_ge {L : Nat} (h : 11 ≤ L) : DC L = DC 11 := by
  unfold DC dret; simp only [show ¬L < 11 by omega, (by decide : ¬(11 : Nat) < 11), ↓reduceIte]

theorem baseOk_DC0 : Coll.BaseOk (DC 0) = true := by decide +kernel
theorem baseOk_DC11 : Coll.BaseOk (DC 11) = true := by decide +kernel

theorem baseOk_DC (L : Nat) : Coll.BaseOk (DC L) = true := by
  rcases Nat.lt_or_ge L 11 with h | h
  · rw [DC_lt h]; exact baseOk_DC0
  · rw [DC_ge h]; exact baseOk_DC11

theorem baseOk_DN (i : Nat) : Coll.BaseOk (DN i) = true := by
  have : Coll.BaseOk (DN i) = Coll.BaseOk (DN 0) := rfl
  rw [this]; decide +kernel

theorem rs_DC (L : Nat) : (DC L).rs.take 11 = baseRs := by
  have : (DC L).rs = (DC 0).rs := rfl
  rw [this]; decide +kernel

theorem labels_DC (L : Nat) : (DC L).labels = labsIdx := rfl

/-- The descent's frame is the next cut's: `DC`'s is `dirty0`, as every cut's. -/
theorem dirty_DC (L : Nat) : (DC L).dirty = dirty0 := rfl
theorem dirty_DN (i : Nat) : (DN i).dirty = dirty0 := rfl

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
