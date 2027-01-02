module

public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Got

/-!
# A sort's memory as cells, and what a walk's values mean on them

A sort of pointers works on few kinds of memory words: the slice's, the scratch's, its frame's, and the keys behind the pointers. `Loc` names them. An abstract state `Abs`
has the registers and the value of each cell. `ev` gives a symbolic value of a walk in such a state: a load is the value of the cell, so a proof never speaks of a byte.
`ev_eq`: it is the executor's own meaning (`Sym.eval`) in every environment that the cells describe, for values that pass the check `okS`.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A place in memory: word `i` of the slice, word `i` of the scratch, the word, the four bytes or the byte at offset `o` of the frame, the key's word of the block at `p`,
the word behind the ancestor's pivot, `memcpy`'s GOT slot. -/
inductive Loc
  | v (i : Nat) | b (i : Nat) | f (o : Nat) | f4 (o : Nat) | f1 (o : Nat) | k (p : BitVec 64) | a | g
  deriving DecidableEq

namespace Loc

/-- The bytes of a cell. -/
def sz : Loc → Nat
  | v _ => 8 | b _ => 8 | f _ => 8 | f4 _ => 4 | f1 _ => 1 | k _ => 8 | a => 8 | g => 8

/-- The cell `j` further. -/
def add : Loc → Nat → Loc
  | v i, j => v (i + j) | b i, j => b (i + j) | f o, j => f (o + 8 * j) | f4 o, _ => f4 o | f1 o, j => f1 (o + j) | k p, _ => k p | a, _ => a | g, _ => g

/-- Whether a store may write the cell. -/
def wr : Loc → Bool
  | v _ => true | b _ => true | f _ => true | f4 _ => true | f1 _ => true | k _ => false | a => false | g => false

/-- `c` cells from one place and `c'` from another have none in common. -/
def Apart (l : Loc) (c : Nat) (l' : Loc) (c' : Nat) : Prop :=
  match l with
  | v i => match l' with | v j => i + c ≤ j ∨ j + c' ≤ i | _ => True
  | b i => match l' with | b j => i + c ≤ j ∨ j + c' ≤ i | _ => True
  | f i => match l' with | f j => i + 8 * c ≤ j ∨ j + 8 * c' ≤ i | _ => True
  | f4 _ => match l' with | f4 _ => False | _ => True
  | f1 i => match l' with | f1 j => i + c ≤ j ∨ j + c' ≤ i | _ => True
  | k _ => match l' with | k _ => False | _ => True
  | a => match l' with | a => False | _ => True
  | g => match l' with | g => False | _ => True

end Loc

/-- The registers, the cells, and the address that a call pushes. -/
structure Abs where
  r : Reg64 → BitVec 64
  M : Loc → BitVec 64
  x : BitVec 64 := 0

/-- The low `n` bytes of a word. -/
def lowB (n : Nat) (x : BitVec 64) : BitVec 64 := if n = 8 then x else bytesOf x 0 n

/-- A binary operation, in plain words where it is of the whole register. -/
def bop : BinOp → Width → BitVec 64 → BitVec 64 → BitVec 64
  | .add, .W64, x, y => x + y
  | .sub, .W64, x, y => x - y
  | .and, .W64, x, y => x &&& y
  | .or, .W64, x, y => x ||| y
  | .xor, .W64, x, y => x ^^^ y
  | .mul, .W64, x, y => x * y
  | o, w, x, y => o.apply w x y

/-- A unary operation, in plain words where it is of the whole register. -/
def uop : UnOp → Width → BitVec 64 → BitVec 64
  | .neg, .W64, x => -x
  | .trunc, .W64, x => x
  | o, w, x => o.apply w x

/-- A comparison, in plain words where it is of the whole register. -/
def cop : CmpOp → Width → BitVec 64 → BitVec 64 → Bool
  | .eq, .W64, x, y => decide (x = y)
  | .ult, .W64, x, y => decide (x.toNat < y.toNat)
  | o, w, x, y => o.apply w x y

theorem bop_eq (o : BinOp) (w : Width) (x y : BitVec 64) : bop o w x y = o.apply w x y := by
  cases o <;> cases w <;> first | rfl | simp [bop, BinOp.apply, low, ext]

theorem uop_eq (o : UnOp) (w : Width) (x : BitVec 64) : uop o w x = o.apply w x := by
  cases o <;> cases w <;> first | rfl | simp [uop, UnOp.apply, low, ext]

theorem cop_eq (o : CmpOp) (w : Width) (x y : BitVec 64) : cop o w x y = o.apply w x y := by
  cases o <;> cases w <;> first | rfl | (simp [cop, CmpOp.apply, low, BitVec.ult]; try rfl)

/-- The cell of a region's byte `o`, the regions starting at the cells `ls`. -/
def cell (ls : List Loc) (r o : Nat) : Loc := (ls.getD r .g).add (o / (ls.getD r .g).sz)

mutual

/-- A symbolic value in an abstract state, the walk's regions starting at the cells `ls`. -/
def ev [Kraken.Labels] (A : Abs) (ls : List Loc) : Sym → BitVec 64
  | .lit n => BitVec.ofNat 64 n
  | .reg r => A.r r
  | .label l => (Kraken.Labels.label! l).toBitVec
  | .load r o n => lowB n (A.M (cell ls r o))
  | .retAddr => A.x
  | .bin o w a b => bop o w (ev A ls a) (ev A ls b)
  | .un o w a => uop o w (ev A ls a)
  | .ite c a b => if evB A ls c then ev A ls a else ev A ls b
  | _ => 0

/-- A symbolic boolean in an abstract state. -/
def evB [Kraken.Labels] (A : Abs) (ls : List Loc) : SBool → Bool
  | .lit b => b
  | .not b => !evB A ls b
  | .and b c => evB A ls b && evB A ls c
  | .or b c => evB A ls b || evB A ls c
  | .beq b c => evB A ls b == evB A ls c
  | .ite c a b => if evB A ls c then evB A ls a else evB A ls b
  | .cmp o w a b => cop o w (ev A ls a) (ev A ls b)
  | .msb w a => (low w (ev A ls a)).msb
  | _ => false

end

mutual

/-- The value is one that `ev` knows, each load of it within one cell of the regions (cell size and number). -/
def okS (ss : List (Nat × Nat)) : Sym → Bool
  | .lit _ | .reg _ | .label _ | .retAddr => true
  | .load r o n => match ss[r]? with
    | some (s, c) => o % s == 0 && decide (n ≤ s) && decide (o / s < c) && decide (s ≤ 8)
    | none => false
  | .bin _ _ a b => okS ss a && okS ss b
  | .un _ _ a => okS ss a
  | .ite c a b => okB ss c && okS ss a && okS ss b
  | _ => false

/-- The boolean is one that `evB` knows. -/
def okB (ss : List (Nat × Nat)) : SBool → Bool
  | .lit _ => true
  | .not b => okB ss b
  | .and b c | .or b c | .beq b c => okB ss b && okB ss c
  | .ite c a b => okB ss c && okB ss a && okB ss b
  | .cmp _ _ a b => okS ss a && okS ss b
  | .msb _ a => okS ss a
  | _ => false

end

/-- **The environment of a walk is the abstract state's**: its registers, and each load within a cell. -/
structure Env.Is [Kraken.Labels] (E : Env) (A : Abs) (ls : List Loc) (ss : List (Nat × Nat)) : Prop where
  regs : ∀ r, E.regs r = A.r r
  ret : E.ret = A.x
  load : ∀ r o n s c, ss[r]? = some (s, c) → o % s = 0 → n ≤ s → o / s < c → s ≤ 8 → E.load r o n = lowB n (A.M (cell ls r o))

mutual

theorem ev_eq [Kraken.Labels] {E : Env} {A : Abs} {ls : List Loc} {ss : List (Nat × Nat)} (h : Env.Is E A ls ss) : ∀ s, okS ss s = true → ev A ls s = s.eval E
  | .lit _, _ => by simp only [ev, Sym.eval]
  | .reg r, _ => by simp only [ev, Sym.eval, h.regs]
  | .label _, _ => by simp only [ev, Sym.eval]
  | .retAddr, _ => by simp only [ev, Sym.eval, h.ret]
  | .load r o n, hk => by
    simp only [okS] at hk
    split at hk
    · rename_i s c hs
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
      simp only [ev, Sym.eval, h.load r o n s c hs hk.1.1.1 hk.1.1.2 hk.1.2 hk.2]
    · cases hk
  | .bin o w a b, hk => by
    simp only [okS, Bool.and_eq_true] at hk
    simp only [ev, Sym.eval, ev_eq h a hk.1, ev_eq h b hk.2, bop_eq]
  | .un o w a, hk => by
    simp only [okS] at hk
    simp only [ev, Sym.eval, ev_eq h a hk, uop_eq]
  | .ite c a b, hk => by
    simp only [okS, Bool.and_eq_true] at hk
    simp only [ev, Sym.eval, evB_eq h c hk.1.1, ev_eq h a hk.1.2, ev_eq h b hk.2]
  | .var _, hk | .ptr _ _, hk | .loadx _ _ _ _, hk | .vreg _ _, hk | .tern _ _ _ _ _, hk => by simp only [okS, Bool.false_eq_true] at hk

theorem evB_eq [Kraken.Labels] {E : Env} {A : Abs} {ls : List Loc} {ss : List (Nat × Nat)} (h : Env.Is E A ls ss) : ∀ s, okB ss s = true → evB A ls s = s.eval E
  | .lit _, _ => by simp only [evB, SBool.eval]
  | .not b, hk => by simp only [okB] at hk; simp only [evB, SBool.eval, evB_eq h b hk]
  | .and b c, hk => by simp only [okB, Bool.and_eq_true] at hk; simp only [evB, SBool.eval, evB_eq h b hk.1, evB_eq h c hk.2]
  | .or b c, hk => by simp only [okB, Bool.and_eq_true] at hk; simp only [evB, SBool.eval, evB_eq h b hk.1, evB_eq h c hk.2]
  | .beq b c, hk => by simp only [okB, Bool.and_eq_true] at hk; simp only [evB, SBool.eval, evB_eq h b hk.1, evB_eq h c hk.2]
  | .ite c a b, hk => by
    simp only [okB, Bool.and_eq_true] at hk
    simp only [evB, SBool.eval, evB_eq h c hk.1.1, evB_eq h a hk.1.2, evB_eq h b hk.2]
  | .cmp o w a b, hk => by
    simp only [okB, Bool.and_eq_true] at hk
    simp only [evB, SBool.eval, ev_eq h a hk.1, ev_eq h b hk.2, cop_eq]
  | .msb w a, hk => by simp only [okB] at hk; simp only [evB, SBool.eval, ev_eq h a hk]
  | .flagCF, hk | .flagZF, hk | .flagSF, hk | .flagOF, hk => by simp only [okB, Bool.false_eq_true] at hk

end

/-! ## The state after a walk -/

/-- The cells after the writes `ws`, newest first. -/
def memUpd [Kraken.Labels] (A : Abs) (ls : List Loc) : List Write → Loc → BitVec 64
  | [], l => A.M l
  | w :: ws, l => if l = cell ls w.r w.off then ev A ls w.v else memUpd A ls ws l

/-- A register's value after the walk. -/
def regOf [Kraken.Labels] (A : Abs) (ls : List Loc) (S : SState) (r : Reg64) : BitVec 64 := ((S.reg r).map (ev A ls)).getD 0

/-- **The abstract state after a walk** that ends in `S`. -/
def next [Kraken.Labels] (A : Abs) (ls : List Loc) (S : SState) : Abs := ⟨regOf A ls S, memUpd A ls S.mem, A.x⟩

/-- A walk's region: the size of its cells, their number, whether it is only read, and the values that are addresses in it (each with its offset). -/
structure Rg where
  s : Nat := 8
  c : Nat := 1
  ro : Bool := false
  al : List (Sym × Int)

/-- The aliases of the regions, numbered from `n`. -/
def aliasOf : Nat → List Rg → List (Sym × Nat × Int)
  | _, [] => []
  | n, r :: rs => r.al.map (fun x ↦ (x.1, n, x.2)) ++ aliasOf (n + 1) rs

/-- The read-only regions, numbered from `n`. -/
def roOf : Nat → List Rg → List Nat
  | _, [] => []
  | n, r :: rs => if r.ro then n :: roOf (n + 1) rs else roOf (n + 1) rs

/-- **The state a walk starts from**: every register itself. -/
def S0 (rs : List Rg) : SState := { init (rs.map fun r ↦ r.s * r.c) (aliases := aliasOf 0 rs) with roRegions := roOf 0 rs }

/-- The cell sizes and numbers of the regions. -/
def shape (rs : List Rg) : List (Nat × Nat) := rs.map fun r ↦ (r.s, r.c)

/-- A write is of one whole cell of a region that may be written. -/
def okW (rs : List Rg) (w : Write) : Bool :=
  match rs[w.r]? with
  | some r => !r.ro && w.n == r.s && w.off % r.s == 0 && decide (w.off / r.s < r.c) && decide (0 < r.s) && okS (shape rs) w.v
  | none => false

/-- A leaf that the abstract state describes: each register and condition is known, each write is of a cell. -/
def okLeaf (rs : List Rg) (lf : Leaf) : Bool :=
  lf.S.regs.length == 16 && lf.S.regs.all (fun x ↦ match x with | some v => okS (shape rs) v | none => false) && lf.S.mem.all (okW rs) && lf.conds.all (fun c ↦ okB (shape rs) c.1)
    && (match lf.stop with | .callAt t _ | .jmpAt t | .ret t => okS (shape rs) t | _ => true)

end

end ProverAsm.Bus.X64.Sort.Cells
