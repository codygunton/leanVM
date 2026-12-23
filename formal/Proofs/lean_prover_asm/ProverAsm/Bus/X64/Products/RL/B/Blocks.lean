module

public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.WalkOk

/-!
# `RL`'s scalar message (part b): the blocks a cut holds, from cut to cut

Each cut of part b holds a list of `Vec`s (`SBlk`: an element's bytes, the capacity and the pointer
as terms over the cut's ghosts, `GT`, and a guard while a call's result is unchecked; `bsS k i`). At
ghosts `g` they are blocks (`blks g`, none for a capacity `0` or a failed guard). Each part's facts
are `Owns` of them (`RL.Owns`).

A leaf from `A` at `B` renames the ghosts (`σOf`): `edgeBlk` checks that `B`'s `Vec`s under the
leaf's ghosts (a region's base as its ghost, `normA`) are a sub-multiset of `A`'s (`subOk`), one
dropped when the leaf's branch has its capacity `0` (`zeroBy`), a guard the branch has dropped
(`relax`). A call's (`callBlk`) checks the `Vec`s `B` holds but those the call hands out, which read
none of its results; a `free` or a `realloc` takes the `Vec` RDI points to out of `A`'s (`eraseAt`:
unguarded, its capacity not `0` by the branch). `edgeBlk_owns`, `callBlk_keep` and `callBlk_free`
carry `Owns` along.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- `Owns` of a sub-multiset of the blocks. -/
theorem Owns.subperm {bk : BitVec 64 × Nat → Prop} {T : Nat} {sc : Scratches} {bs bs' : List (BitVec 64 × Nat)}
    {σ : RtState} {d : DataMem} (h : Owns bk T sc bs σ d) (hs : bs'.Subperm bs) : Owns bk T sc bs' σ d := by
  obtain ⟨l, hp, hl⟩ := hs
  exact h.mono (fun b hb => hl.subset (hp.mem_iff.mpr hb)) (hp.nodup_iff.mp (List.Nodup.sublist hl h.nodup))

end

namespace B

@[expose] public section

/-! ## The `Vec`s and the checks -/

/-- A term over the ghosts: a `Vec`'s capacity, pointer or guard. -/
inductive GT
  | lit (n : Nat)
  | var (j : Nat)
  | bin (op : BinOp) (w : Width) (a b : GT)
  | un (op : UnOp) (w : Width) (a : GT)
  deriving DecidableEq

/-- The term with its ghosts by `σ`. -/
def GT.sub (σ : List (Nat × Sym)) : GT → Sym
  | .lit n => .lit n
  | .var j => sv σ j
  | .bin op w a b => .bin op w (a.sub σ) (b.sub σ)
  | .un op w a => .un op w (a.sub σ)

/-- The term as a symbolic value. -/
def GT.toSym : GT → Sym
  | .lit n => .lit n
  | .var j => .var j
  | .bin op w a b => .bin op w a.toSym b.toSym
  | .un op w a => .un op w a.toSym

/-- The term's ghosts. -/
def GT.vars : GT → List Nat
  | .lit _ => []
  | .var j => [j]
  | .bin _ _ a b => a.vars ++ b.vars
  | .un _ _ a => a.vars

/-- **A `Vec` a cut holds**: an element's bytes, the capacity and the pointer over the cut's ghosts;
a guard `(t, w, z)` when the block is there only if `t` at width `w` is `0` exactly when `z` (a call's
result not yet checked: a null pointer, a failed status). -/
structure SBlk where
  sz : Nat
  cap : GT
  ptr : GT
  gd : Option (GT × Width × Bool) := none
  deriving DecidableEq

/-- A `Vec` over symbolic values (of `A`'s environment). -/
structure YBlk where
  sz : Nat
  cap : Sym
  ptr : Sym
  gd : Option (Sym × Width × Bool)
  deriving DecidableEq

/-- `s` with `A`'s regions' bases (`ptr r 0`) as their ghosts. -/
def normA (A : Cut2) : Sym → Sym
  | .ptr r o => match A.rs[r]? with
    | some (u, _) => if o = 0 then .var u else .ptr r o
    | none => .ptr r o
  | .bin op w a b => .bin op w (normA A a) (normA A b)
  | .un op w a => .un op w (normA A a)
  | s => s

/-- `t`, but `t` for `t & t` at width `w` (`test t, t`). -/
def strip (w : Width) : Sym → Sym
  | .bin .and w' t t' => if w' = w ∧ t = t' then t else .bin .and w' t t'
  | t => t

/-- A branch on a term being `0` (`test`, `cmp` with `0`, negated): the term, the width, and whether
it is. -/
def zc : SBool → Bool → Option (Sym × Width × Bool)
  | .cmp .eq w t (.lit 0), b => some (strip w t, w, b)
  | .not c, b => zc c !b
  | _, _ => none

/-- The leaf's branch `cs` has `q`'s term `0` at `q`'s width exactly when `q`'s `Bool`. -/
def holds (A : Cut2) (cs : List (SBool × Bool)) (q : Sym × Width × Bool) : Bool :=
  cs.any fun p => match zc p.1 p.2 with
    | some (t, w, z) => normA A t == q.1 && decide (w = q.2.1) && z == q.2.2
    | none => false

/-- `c` is `0`: a literal, or by the leaf's branch (or `4 ·` a term that is). -/
def zeroBy (A : Cut2) (cs : List (SBool × Bool)) (c : Sym) : Bool :=
  c == .lit 0 || holds A cs (c, .W64, true) ||
    cs.any fun p => match zc p.1 p.2 with
      | some (t, .W64, true) => c == .bin .mul .W64 (normA A t) (.lit 4)
      | _ => false

/-- `y` without its guard when the leaf's branch has it. -/
def relax (A : Cut2) (cs : List (SBool × Bool)) (y : YBlk) : YBlk :=
  match y.gd with
  | some q => if holds A cs q then { y with gd := none } else y
  | none => y

/-- A `Vec` of `B` under the leaf's ghosts `σ`, none when its capacity is `0` by the branch `cs`. -/
def subB (A : Cut2) (σ : List (Nat × Sym)) (cs : List (SBool × Bool)) (b : SBlk) : Option YBlk :=
  let c := normA A (b.cap.sub σ)
  if zeroBy A cs c then none else
    some ⟨b.sz, c, normA A (b.ptr.sub σ), b.gd.map fun q => (normA A (q.1.sub σ), q.2)⟩

/-- A `Vec` of `A` over `A`'s ghosts. -/
def symB (b : SBlk) : YBlk := ⟨b.sz, b.cap.toSym, b.ptr.toSym, b.gd.map fun q => (q.1.toSym, q.2)⟩

/-- `Bs` a sub-multiset of `As`. -/
def subOk (Bs As : List YBlk) : Bool := Bs.all fun b => decide (Bs.count b ≤ As.count b)

/-- `As` but the `Vec` RDI points to, unguarded and its capacity not `0` by the branch `cs` (a
`free`'s or a `realloc`'s block). -/
def eraseAt (A : Cut2) (S : SState) (cs : List (SBool × Bool)) (As : List YBlk) : Option (List YBlk) :=
  match S.reg .rdi with
  | some s => match As.find? (·.ptr == normA A s) with
    | some x => if x.gd.isNone && holds A cs (x.cap, .W64, false) then some (As.erase x) else none
    | none => none
  | none => none

/-! ## Part b's cuts' `Vec`s -/

/-- A `Vec` on ghosts `cap` and `ptr`. -/
def vb (sz cap ptr : Nat) : SBlk := ⟨sz, .var cap, .var ptr, none⟩
/-- Tree `t`'s state's `Vec`s: its values, runs and groups (`stG`). -/
def trB (t : Nat) : List SBlk :=
  [vb 24 (1700 + 10 * t) (1701 + 10 * t), vb 16 (1703 + 10 * t) (1704 + 10 * t), vb 1536 (1707 + 10 * t) (1708 + 10 * t)]
/-- The trees' and the `SplitEq`'s `Vec`s (`liveBlocks`). -/
def LS : List SBlk := trB 0 ++ trB 1 ++ trB 2 ++
  [vb 24 1012 1002, vb 24 1009 1010, ⟨192, .bin .shr .W64 (.var 1000) (.lit 3), .var 1004, none⟩]
/-- The new values (`__rust_alloc` of `96 nq`, 1111), after the null check. -/
def VV : SBlk := ⟨24, .bin .mul .W64 (.var 1110) (.lit 4), .var 1111, none⟩
/-- The new values before the null check. -/
def VVg : SBlk := { VV with gd := some (.var 1111, .W64, false) }
/-- The first and second `coarsen`'s runs (1126 to 1128, 1129 to 1131). -/
def R1 : SBlk := vb 16 1126 1127
def R2 : SBlk := vb 16 1129 1130
/-- A `coarsen`'s `malloc(64)` (1115), before and after the null check. -/
def MMg : SBlk := ⟨16, .lit 4, .var 1115, some (.var 1115, .W64, false)⟩
def MM : SBlk := ⟨16, .lit 4, .var 1115, none⟩
/-- The `Vec` a `coarsen` builds (capacity 1122, pointer 1120). -/
def WW : SBlk := vb 16 1122 1120
/-- Its grown block (capacity 1124, pointer 1123), before the null check. -/
def WWg : SBlk := ⟨16, .var 1124, .var 1123, some (.var 1123, .W64, false)⟩
/-- The slots' `posix_memalign` (1158, `thr` slots), before the status check (1161). -/
def ZTg : SBlk := ⟨128, .bin .add .W64 (.var 1160) (.var 1159), .var 1158, some (.var 1161, .W32, true)⟩
/-- The slots (1158, 1193 of them). -/
def ZZ : SBlk := vb 128 1193 1158

/-- **The `Vec`s tree `k`'s cut at directive `i` holds**: the trees' and the `SplitEq`'s, and from
the new values' `__rust_alloc` (6371) to their store into the state (7035, 7050, the old ones freed)
the new values, the runs, a `coarsen`'s `malloc(64)` and `Vec`, and the slots. -/
def bsS (k i : Nat) : List SBlk :=
  let L := LS
  if i == 6371 || i == 7062 || i == 8474 then L
  else if i == 6394 then VVg :: L
  else if i == 6399 || i == 6413 || i == 6416 || i == 6476 then VV :: L
  else if i == 6431 then MMg :: VV :: L
  else if i == 6433 then MM :: VV :: L
  else if i == 6438 || i == 6441 || i == 6486 then WW :: VV :: L
  else if i == 6475 || i == 6480 then WWg :: VV :: L
  else if i == 6498 || i == 6504 || i == 6507 || i == 6567 then R1 :: VV :: L
  else if i == 6522 then MMg :: R1 :: VV :: L
  else if i == 6524 then MM :: R1 :: VV :: L
  else if i == 6529 || i == 6532 || i == 6577 then WW :: R1 :: VV :: L
  else if i == 6566 || i == 6571 then WWg :: R1 :: VV :: L
  else if i == 6589 || i == 6662 || i == 6686 || i == 6692 || i == 7107 || i == 6632 || i == 7025 then R2 :: R1 :: VV :: L
  else if i == 6658 then ZTg :: R2 :: R1 :: VV :: L
  else if i == 7035 then R2 :: R1 :: VV :: L.erase (vb 24 (1700 + 10 * k) (1701 + 10 * k))
  else if i == 7050 then R2 :: R1 :: (L.erase (vb 16 (1703 + 10 * k) (1704 + 10 * k)))
  else ZZ :: R2 :: R1 :: VV :: L

/-- The `Vec`s a call returning to `n` hands out: the first `nNew n` of the cut's (the new values,
a `coarsen`'s `malloc(64)` and grown `Vec`, the slots). -/
def nNew (n : Nat) : Nat :=
  if n == 6394 || n == 6431 || n == 6522 || n == 6475 || n == 6566 || n == 6480 || n == 6571 ||
    n == 6658 then 1 else 0

/-! ## Reading the checks -/

section
variable [Kraken.Labels]


/-- The term's value at ghosts `g`. -/
def GT.eval (g : Nat → BitVec 64) : GT → BitVec 64
  | .lit n => BitVec.ofNat 64 n
  | .var j => g j
  | .bin op w a b => op.apply w (a.eval g) (b.eval g)
  | .un op w a => op.apply w (a.eval g)

/-- A guard holds at ghosts `g`. -/
def gdG (g : Nat → BitVec 64) : Option (GT × Width × Bool) → Bool
  | some (t, w, z) => CmpOp.apply .eq w (t.eval g) (BitVec.ofNat 64 0) == z
  | none => true

/-- A guard holds in an environment. -/
def gdE (e : Env) : Option (Sym × Width × Bool) → Bool
  | some (t, w, z) => CmpOp.apply .eq w (t.eval e) (BitVec.ofNat 64 0) == z
  | none => true

/-- The `Vec`'s block at ghosts `g`: none when its guard fails or its capacity is `0`. -/
def blk (g : Nat → BitVec 64) (b : SBlk) : List (BitVec 64 × Nat) :=
  if gdG g b.gd then vblk b.sz (b.cap.eval g) (b.ptr.eval g) else []

/-- The blocks of the `Vec`s `bs` at ghosts `g`. -/
def blks (g : Nat → BitVec 64) (bs : List SBlk) : List (BitVec 64 × Nat) := bs.flatMap (blk g)

/-- A symbolic `Vec`'s block in an environment. -/
def sem (e : Env) (y : YBlk) : List (BitVec 64 × Nat) :=
  if gdE e y.gd then vblk y.sz (y.cap.eval e) (y.ptr.eval e) else []

theorem GT.eval_sub (σ : List (Nat × Sym)) (e : Env) : ∀ t : GT, (t.sub σ).eval e = t.eval (gOf σ e)
  | .lit _ => rfl
  | .var _ => rfl
  | .bin op w a b => by simp only [GT.sub, Sym.eval, GT.eval, GT.eval_sub σ e a, GT.eval_sub σ e b]
  | .un op w a => by simp only [GT.sub, Sym.eval, GT.eval, GT.eval_sub σ e a]

theorem GT.eval_toSym (e : Env) : ∀ t : GT, t.toSym.eval e = t.eval e.vars
  | .lit _ => rfl
  | .var _ => rfl
  | .bin op w a b => by simp only [GT.toSym, Sym.eval, GT.eval, GT.eval_toSym e a, GT.eval_toSym e b]
  | .un op w a => by simp only [GT.toSym, Sym.eval, GT.eval, GT.eval_toSym e a]

omit [Kraken.Labels] in
theorem GT.eval_congr {g g' : Nat → BitVec 64} : ∀ t : GT, (∀ j ∈ t.vars, g' j = g j) → t.eval g' = t.eval g
  | .lit _, _ => rfl
  | .var j, h => h j (List.mem_singleton_self j)
  | .bin op w a b, h => by
    simp only [GT.eval, GT.eval_congr a fun j hj => h j (List.mem_append_left _ hj),
      GT.eval_congr b fun j hj => h j (List.mem_append_right _ hj)]
  | .un op w a, h => by simp only [GT.eval, GT.eval_congr a h]

/-- An environment whose regions' bases are `A`'s ghosts. -/
def BasesOf (A : Cut2) (e : Env) : Prop := ∀ r u n, A.rs[r]? = some (u, n) → e.base r = e.vars u

theorem normA_eval {A : Cut2} {e : Env} (hb : BasesOf A e) : ∀ s, (normA A s).eval e = s.eval e
  | .ptr r o => by
    unfold normA
    split
    · rename_i u n hr
      split
      · subst o
        show e.vars u = e.base r + BitVec.ofInt 64 0
        rw [hb r u n hr]
        simp
      · rfl
    · rfl
  | .bin op w a b => by simp only [normA, Sym.eval, normA_eval hb a, normA_eval hb b]
  | .un op w a => by simp only [normA, Sym.eval, normA_eval hb a]
  | .lit _ | .reg _ | .var _ | .label _ | .load .. | .loadx .. | .retAddr | .vreg .. | .tern .. | .ite .. => rfl

theorem strip_eq (e : Env) (w : Width) (t : Sym) :
    CmpOp.apply .eq w ((strip w t).eval e) (BitVec.ofNat 64 0) = CmpOp.apply .eq w (t.eval e) (BitVec.ofNat 64 0) := by
  unfold strip
  split
  · split
    · rename_i w' a b h
      obtain ⟨rfl, rfl⟩ := h
      cases w' <;> simp [Sym.eval, BinOp.apply, CmpOp.apply, low, ext, BitVec.setWidth_setWidth_of_le]
    · rfl
  · rfl

theorem zc_spec {e : Env} : ∀ (c : SBool) (b : Bool) {t : Sym} {w : Width} {z : Bool}, zc c b = some (t, w, z) →
    c.eval e = b → (CmpOp.apply .eq w (t.eval e) (BitVec.ofNat 64 0) = z)
  | c, b, t, w, z, h, hc => by
    unfold zc at h
    split at h
    · cases h
      rw [strip_eq]
      exact hc
    · rename_i c'
      exact zc_spec c' (!b) h (by simp only [SBool.eval] at hc; rw [← hc]; simp)
    · cases h

omit [Kraken.Labels] in
theorem cmp_eq64 (x : BitVec 64) : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = true ↔ x = 0 := by
  simp [CmpOp.apply, low]

theorem holds_spec {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    {q : Sym × Width × Bool} (h : holds A cs q = true) :
    CmpOp.apply .eq q.2.1 (q.1.eval e) (BitVec.ofNat 64 0) = q.2.2 := by
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h
  split at hq
  · rename_i t w z hz
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    rw [← h1, ← h2, ← h3, normA_eval hb]
    exact zc_spec p.1 p.2 hz (mem_of_allOf hc hp)
  · cases hq

theorem zeroBy_spec {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    {c : Sym} (h : zeroBy A cs c = true) : c.eval e = 0 := by
  simp only [zeroBy, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | h
  · rfl
  · exact (cmp_eq64 _).mp (holds_spec hb hc h)
  · obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h
    split at hq
    · rename_i t z hz
      rw [beq_iff_eq] at hq
      subst hq
      have h0 := (cmp_eq64 _).mp (zc_spec p.1 p.2 hz (mem_of_allOf hc hp))
      simp only [Sym.eval, normA_eval hb, h0]
      decide
    · cases hq

theorem relax_sem {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    (y : YBlk) : sem e (relax A cs y) = sem e y := by
  unfold relax
  split
  · rename_i q hq
    split
    · rename_i hh
      have := holds_spec hb hc hh
      obtain ⟨t, w, z⟩ := q
      simp only [sem, gdE, hq, this, beq_self_eq_true, ↓reduceIte]
    · rfl
  · rfl

theorem symB_sem {e : Env} (b : SBlk) : sem e (symB b) = blk e.vars b := by
  obtain ⟨sz, c, p, gd⟩ := b
  rcases gd with _ | ⟨t, w, z⟩ <;> simp [sem, blk, symB, gdE, gdG, GT.eval_toSym]

theorem subB_sem {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    (σ : List (Nat × Sym)) (b : SBlk) : ((subB A σ cs b).map (sem e)).getD [] = blk (gOf σ e) b := by
  obtain ⟨sz, c, p, gd⟩ := b
  unfold subB
  dsimp only
  split
  · rename_i h
    have h0 := zeroBy_spec hb hc h
    rw [normA_eval hb, GT.eval_sub] at h0
    unfold blk vblk
    simp [h0]
  · rcases gd with _ | ⟨t, w, z⟩ <;> simp [sem, blk, gdE, gdG, normA_eval hb, GT.eval_sub]

theorem blks_subL {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    (σ : List (Nat × Sym)) (bs : List SBlk) :
    blks (gOf σ e) bs = (bs.filterMap (subB A σ cs)).flatMap (sem e) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h := subB_sem hb hc σ b
    unfold blks at ih ⊢
    rw [List.flatMap_cons, ih, List.filterMap_cons]
    cases hs : subB A σ cs b with
    | none => rw [hs] at h; simp only [Option.map_none, Option.getD_none] at h; rw [← h]; rfl
    | some y => rw [hs] at h; simp only [Option.map_some, Option.getD_some] at h; rw [← h, List.flatMap_cons]

theorem blks_relax {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    (bs : List SBlk) : (bs.map (relax A cs ∘ symB)).flatMap (sem e) = blks e.vars bs := by
  unfold blks
  rw [List.flatMap_map]
  exact List.flatMap_congr fun b _ => by simp only [Function.comp, relax_sem hb hc, symB_sem]

omit [Kraken.Labels] in
theorem subOk_subperm {Ys Xs : List YBlk} (h : subOk Ys Xs = true) : Ys.Subperm Xs :=
  List.subperm_ext_iff.mpr fun y hy => by
    have := List.all_eq_true.mp h y hy
    simpa using this

omit [Kraken.Labels] in
theorem subperm_flatMap {α β : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂) (f : α → List β) :
    (l₁.flatMap f).Subperm (l₂.flatMap f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.flatMap f, hp.flatMap_right f, hs.flatMap f⟩

/-- The check of an edge's blocks: `B`'s `Vec`s under the leaf's ghosts part of `A`'s. -/
def edgeBlk (A : Cut2) (σ : List (Nat × Sym)) (cs : List (SBool × Bool)) (bsA bsB : List SBlk) : Bool :=
  subOk (bsB.filterMap (subB A σ cs)) (bsA.map (relax A cs ∘ symB))

theorem edgeBlk_owns {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    {σ : List (Nat × Sym)} {bsA bsB : List SBlk} (h : edgeBlk A σ cs bsA bsB = true)
    {bk : BitVec 64 × Nat → Prop} {T : Nat} {sc : Scratches} {σr : RtState} {d : DataMem}
    (ho : Owns bk T sc (blks e.vars bsA) σr d) : Owns bk T sc (blks (gOf σ e) bsB) σr d := by
  rw [blks_subL hb hc σ, ← blks_relax hb hc] at *
  exact Owns.subperm ho (subperm_flatMap (subOk_subperm h) _)

/-- A `Vec`'s ghosts. -/
def SBlk.vars (b : SBlk) : List Nat := b.cap.vars ++ b.ptr.vars ++ (b.gd.map (·.1.vars)).getD []

omit [Kraken.Labels] in
theorem blk_congr {g g' : Nat → BitVec 64} {b : SBlk} (h : ∀ j ∈ b.vars, g' j = g j) : blk g' b = blk g b := by
  obtain ⟨sz, c, p, gd⟩ := b
  simp only [SBlk.vars] at h
  have hc := GT.eval_congr c fun j hj => h j (by simp [hj])
  have hp := GT.eval_congr p fun j hj => h j (by simp [hj])
  rcases gd with _ | ⟨t, w, z⟩
  · simp [blk, gdG, hc, hp]
  · have ht := GT.eval_congr t fun j hj => h j (by simp [hj])
    simp [blk, gdG, hc, hp, ht]

/-- A ghost no result of a call sets: `gC`'s is `gOf`'s. -/
theorem gC_gOf {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {e : Env} {d2 : MachineData} {u : Nat} (he : (exOf res resM).contains u = false) :
    gC σ res resM e d2 u = gOf σ e u := by
  have h1 : res.find? (fun q => q.2 == u) = none := List.find?_eq_none.mpr fun q hq hu => by
    rw [exOf, List.contains_iff_mem.mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hu⟩))] at he
    cases he
  have h2 : resM.find? (fun q => q.2.2 == u) = none := List.find?_eq_none.mpr fun q hq hu => by
    rw [exOf, List.contains_iff_mem.mpr (List.mem_append_right _
      (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hu⟩))] at he
    cases he
  simp only [gC, h1, h2]
  rfl

/-- The check of a call's blocks: the `Vec`s `rest` of `B` read no result (`ex`); under the leaf's
ghosts they are part of `A`'s, but the one RDI points to when the call frees it (`er`). -/
def callBlk (A : Cut2) (σ : List (Nat × Sym)) (ex : List Nat) (cs : List (SBool × Bool)) (S : SState)
    (er : Bool) (bsA rest : List SBlk) : Bool :=
  let As := bsA.map (relax A cs ∘ symB)
  rest.all (fun b => b.vars.all fun j => !ex.contains j) &&
  match (if er then eraseAt A S cs As else some As) with
  | some As' => subOk (rest.filterMap (subB A σ cs)) As'
  | none => false

theorem callBlk_rest {A : Cut2} {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {cs : List (SBool × Bool)} {S : SState} {er : Bool} {bsA rest : List SBlk}
    (h : callBlk A σ (exOf res resM) cs S er bsA rest = true) (e : Env) (d2 : MachineData) :
    blks (gC σ res resM e d2) rest = blks (gOf σ e) rest := by
  simp only [callBlk, Bool.and_eq_true] at h
  unfold blks
  exact List.flatMap_congr fun b hb => blk_congr fun j hj => gC_gOf (by
    have := List.all_eq_true.mp (List.all_eq_true.mp h.1 b hb) j hj
    simpa using this)

/-- **A call that keeps the blocks**: `B`'s `Vec`s `rest` after it held, given `A`'s. -/
theorem callBlk_keep {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {S : SState}
    {bsA rest : List SBlk} (h : callBlk A σ (exOf res resM) cs S false bsA rest = true) (d2 : MachineData)
    {bk : BitVec 64 × Nat → Prop} {T : Nat} {sc : Scratches} {σr : RtState} {d : DataMem}
    (ho : Owns bk T sc (blks e.vars bsA) σr d) : Owns bk T sc (blks (gC σ res resM e d2) rest) σr d := by
  rw [callBlk_rest h]
  simp only [callBlk, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h
  rw [blks_subL hb hc σ, ← blks_relax hb hc] at *
  exact Owns.subperm ho (subperm_flatMap (subOk_subperm h.2) _)

/-- **A call that frees the block RDI points to** (`n` bytes): of `A`'s blocks, and `B`'s `Vec`s
`rest` after it held given `A`'s blocks but it. -/
theorem callBlk_free {A : Cut2} {e : Env} (hb : BasesOf A e) {cs : List (SBool × Bool)} (hc : CondsOk e cs)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {S : SState}
    {d1 : MachineData} (hm : Match e S d1)
    {bsA rest : List SBlk} (h : callBlk A σ (exOf res resM) cs S true bsA rest = true) :
    ∃ n, (reg d1 .rdi, n) ∈ blks e.vars bsA ∧ ∀ (d2 : MachineData)
      {bk : BitVec 64 × Nat → Prop} {T : Nat} {sc : Scratches} {σr : RtState} {d : DataMem},
      Owns bk T sc ((blks e.vars bsA).erase (reg d1 .rdi, n)) σr d →
      Owns bk T sc (blks (gC σ res resM e d2) rest) σr d := by
  have hr := callBlk_rest h e
  simp only [callBlk, Bool.and_eq_true, ↓reduceIte] at h
  obtain ⟨-, h⟩ := h
  unfold eraseAt at h
  split at h
  · rename_i As' hAs
    split at hAs
    · rename_i s hs
      split at hAs
      · rename_i x hx
        split at hAs
        · rename_i hz
          cases hAs
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hz
          obtain ⟨hg, hnz⟩ := hz
          have hcap := holds_spec hb hc hnz
          have hxm := List.mem_of_find?_eq_some hx
          have hxp : x.ptr = normA A s := by simpa using List.find?_some hx
          have hrdi : reg d1 .rdi = x.ptr.eval e := by rw [hxp, normA_eval hb]; exact hm.regs .rdi s hs
          have hsx : sem e x = [(reg d1 .rdi, x.sz * (x.cap.eval e).toNat)] := by
            have h0 : x.cap.eval e ≠ 0 := fun h0 => by
              have := hcap; dsimp only at this; rw [h0] at this; simp [CmpOp.apply, low] at this
            simp [sem, gdE, hg, vblk, hrdi]
            exact h0
          have hp : (blks e.vars bsA).Perm ((reg d1 .rdi, x.sz * (x.cap.eval e).toNat) ::
              ((bsA.map (relax A cs ∘ symB)).erase x).flatMap (sem e)) := by
            have e1 : ((reg d1 .rdi, x.sz * (x.cap.eval e).toNat) ::
                ((bsA.map (relax A cs ∘ symB)).erase x).flatMap (sem e)) =
                (x :: (bsA.map (relax A cs ∘ symB)).erase x).flatMap (sem e) := by
              rw [List.flatMap_cons, hsx]; rfl
            rw [← blks_relax hb hc, e1]
            exact (List.perm_cons_erase hxm).flatMap_right _
          refine ⟨_, hp.mem_iff.mpr (List.mem_cons_self ..), fun d2 bk T sc σr d ho => ?_⟩
          rw [hr, blks_subL hb hc σ]
          refine Owns.subperm ho (List.Subperm.trans (subperm_flatMap (subOk_subperm h) _) ?_)
          have := hp.erase (reg d1 .rdi, x.sz * (x.cap.eval e).toNat)
          rw [List.erase_cons_head] at this
          exact this.symm.subperm
        · cases hAs
      · cases hAs
    · cases hAs
  · cases h

omit [Kraken.Labels] in
/-- The trees' and the `SplitEq`'s `Vec`s' blocks are `liveBlocks`. -/
theorem blks_LS (g : Nat → BitVec 64) : blks g LS = liveBlocks g := by
  have h3 : BinOp.apply .shr .W64 (g 1000) (BitVec.ofNat 64 3) = g 1000 >>> 3 := by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  simp [blks, LS, trB, vb, blk, gdG, GT.eval, liveBlocks, List.finRange_succ, stG, h3]

end

section
variable [Host]

/-- A cut's environment has its regions' bases at their ghosts. -/
theorem basesOf_envAt {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} :
    BasesOf A (A.envAt k g d) := fun r u n h => by
  show ((A.regions g)[r]?.map (·.1)).getD 0 = g u
  rw [Cut.regions_get, h]
  rfl

end

end

end B

end ProverAsm.Bus.X64.Products.RL
