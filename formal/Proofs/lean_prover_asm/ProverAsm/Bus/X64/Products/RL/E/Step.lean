module

public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Bus.X64.Products.RL.E.Cuts

/-!
# `gkr::prove_products_with`: `RL`'s part e, from cut to cut

Part e's cuts with no region past the `ProverState` (`RL.Plain`): `sl`, `sf`, the setup, `ti`, the
dispatch's cuts before `POOL`'s load, `j969`, part f's `cutF`. The others (the slots' tags, the
`Pool`, a sleeper, a slot) take `RL.e_step` and `RL.e_call` with their regions. `eOk`: a walk's
check, `walkOk` and `limsOk` with the regions `hsOf` the caller shows in the heap part.

Part e's own facts `XE`: it holds (`Owns`) the `SplitEq`'s tables and the trees' values, runs and
groups' blocks (`eBlocks`; the groups' on part d's ghosts `glKeep`, which part e's walks keep:
`glOk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN RL

@[expose] public section

theorem sl_plain : Plain sl := cutL_plain.withRet _
theorem sf_plain : Plain sf := cutL_plain
theorem ti0_plain : Plain ti0 := cutL_plain
theorem tq_plain : Plain tq := cutL_plain.withRet _
theorem pm_plain : Plain pm := cutL_plain
theorem zs_plain : Plain zs := cutL_plain
theorem zj_plain : Plain zj := cutL_plain.withRet _
theorem ti_plain (i : Nat) : Plain (ti i) := cutL_plain.withRet _
theorem c944_plain : Plain c944 := cutL_plain.withRet _
theorem c967_plain : Plain c967 := cutL_plain.withRet _
theorem c947_plain : Plain c947 := cutL_plain.withRet _
theorem j969_plain : Plain j969 := cutL_plain.withRet _
theorem cutF_plain : Plain (cutF 8350) := cutL_plain

/-- The ghosts of the trees' groups' blocks (`treeE`): tree `t`'s halved groups' count (`1205 + 10 t`) and its groups'
block (`1207 + 10 t`), from part d on. -/
def glKeep (j : Nat) : Bool :=
  j == 1205 || j == 1207 || j == 1215 || j == 1217 || j == 1225 || j == 1227

/-- Tree `t`'s values' and runs' blocks (its state's, `stG`). -/
def vrB (g : Nat → BitVec 64) (t : Nat) : List (BitVec 64 × Nat) :=
  vblk 24 (stG g t 0) (stG g t 1) ++ vblk 16 (stG g t 3) (stG g t 4)

/-- Tree `t`'s groups' block from part d on: none when its halved count (`1205 + 10 t`) is `0`, else
the block at `1207 + 10 t`, `1536` bytes a group, `n` groups. -/
def grpE (g : Nat → BitVec 64) (n t : Nat) : List (BitVec 64 × Nat) :=
  if g (1205 + 10 * t) = 0 then [] else [(g (1207 + 10 * t), 1536 * n)]

/-- The `SplitEq`'s tables' blocks. -/
def seB (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  vblk 24 (g 1012) (g 1002) ++ vblk 24 (g 1009) (g 1010) ++ vblk 192 (g 1000 >>> 3) (g 1004)

/-- Tree `t`'s blocks part e holds, its groups' of `cap t` groups. -/
def treeE (g : Nat → BitVec 64) (cap : Nat → Nat) (t : Nat) : List (BitVec 64 × Nat) :=
  vrB g t ++ grpE g (cap t) t

/-- The blocks part e holds: the trees' (`treeE`) and the `SplitEq`'s tables'. -/
def eBlocks (g : Nat → BitVec 64) (cap : Nat → Nat) : List (BitVec 64 × Nat) :=
  treeE g cap 0 ++ treeE g cap 1 ++ treeE g cap 2 ++ seB g

/-- `vrB` reads only ghosts `rlKeep` keeps. -/
theorem vrB_carry {g g' : Nat → BitVec 64} {t : Nat} (ht : t < 3) (hg : ∀ j, rlKeep j = true → g' j = g j) :
    vrB g' t = vrB g t := by
  have e : ∀ i, i < 10 → stG g' t i = stG g t i := fun i hi => hg _ (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
  unfold vrB
  rw [e 0 (by omega), e 1 (by omega), e 3 (by omega), e 4 (by omega)]

/-- `seB` reads only ghosts `rlKeep` keeps. -/
theorem seB_carry {g g' : Nat → BitVec 64} (hg : ∀ j, rlKeep j = true → g' j = g j) : seB g' = seB g := by
  unfold seB
  rw [hg 1012 (by decide), hg 1002 (by decide), hg 1009 (by decide), hg 1010 (by decide),
    hg 1000 (by decide), hg 1004 (by decide)]

/-- **Part e's own facts**: it holds (`Owns`) the `SplitEq`'s tables and the trees' values, runs and
groups (`eBlocks`), each tree's groups' block of some capacity `cap t` no less than its halved
count. -/
def XE (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧ Owns bk T sc (eBlocks g cap) σ d.dmem

theorem treeE_carry {g g' : Nat → BitVec 64} {cap : Nat → Nat} {t : Nat} (ht : t < 3)
    (hg : ∀ j, rlKeep j = true → g' j = g j) (hgl : ∀ j, glKeep j = true → g' j = g j) :
    treeE g' cap t = treeE g cap t := by
  have e5 : g' (1205 + 10 * t) = g (1205 + 10 * t) := hgl _ (by
    simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)
  have e7 : g' (1207 + 10 * t) = g (1207 + 10 * t) := hgl _ (by
    simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)
  unfold treeE grpE
  rw [vrB_carry ht hg, e5, e7]

/-- `eBlocks` reads only ghosts `rlKeep` or `glKeep` keeps. -/
theorem eBlocks_carry {g g' : Nat → BitVec 64} (cap : Nat → Nat) (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hgl : ∀ j, glKeep j = true → g' j = g j) : eBlocks g' cap = eBlocks g cap := by
  unfold eBlocks
  rw [treeE_carry (by decide) hg hgl, treeE_carry (by decide) hg hgl, treeE_carry (by decide) hg hgl,
    seB_carry hg]

/-- The capacities' bounds of `XE` across a change of ghosts that keeps `glKeep`'s. -/
theorem caps_carry {g g' : Nat → BitVec 64} {cap : Nat → Nat} (hgl : ∀ j, glKeep j = true → g' j = g j)
    (hcap : ∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) : ∀ t < 3, (g' (1205 + 10 * t)).toNat ≤ cap t :=
  fun t ht => by
    rw [hgl _ (by simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)]
    exact hcap t ht

/-- `XE` across a change of ghosts that keeps `rlKeep`'s and `glKeep`'s and of memory that keeps the
scratches' cells, the runtime keeping the live blocks live. -/
theorem xe_carry {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hgl : ∀ j, glKeep j = true → g' j = g j) (hc : CellsKept T sc d.dmem d'.dmem) (hkl : KeepsLive σ σ')
    (h : XE T sc bk σ g d) : XE T sc bk σ' g' d' := by
  obtain ⟨cap, hcap, ho⟩ := h
  exact ⟨cap, caps_carry hgl hcap, by rw [eBlocks_carry cap hg hgl]; exact ho.keep hc hkl⟩

/-- **A walk from `A` keeps `glKeep`'s ghosts**: no edge to a cut of `Bs` sets one, nor a call
returning to a cut of `Cs` (`callee`), by its leaf or its results. -/
def glOk (A : Cut2) (Bs Cs : List Cut2) (callee : Cut2 → Callee) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => Bs.all fun B => B.i != n || (σOf [] A B l.S).all fun q => !glKeep q.1
    | .call _ n => Cs.all fun C => C.i != n ||
        let ex := exOf (callee C).res (callee C).resM
        (σOf ex A C l.S).all (fun q => !glKeep q.1) && !ex.any glKeep
    | _ => true
  | none => false

theorem lookup_none_of_all {p : Nat → Bool} {σ : List (Nat × Sym)} (h : σ.all (fun q => !p q.1) = true)
    {j : Nat} (hj : p j = true) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨u, s⟩ := q
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have : (j == u) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [hj] at h; exact absurd h.1 (by decide)
    simp only [List.lookup_cons, this]
    exact ih h.2

/-- An edge of a walk `glOk` checks sets none of `glKeep`'s ghosts. -/
theorem glOk_at {A : Cut2} {Bs Cs : List Cut2} {callee : Cut2 → Callee} {lv : List Leaf}
    (h : glOk A Bs Cs callee (some lv) = true) {l : Leaf} (hl : l ∈ lv) {B : Cut2} (hB : B ∈ Bs)
    (hs : l.stop = .at B.i) {j : Nat} (hj : glKeep j = true) : (σOf [] A B l.S).lookup j = none := by
  have h0 := List.all_eq_true.mp h l hl
  simp only [hs] at h0
  have h' := List.all_eq_true.mp h0 B hB
  simp only [bne_self_eq_false, Bool.false_or] at h'
  exact lookup_none_of_all h' hj

/-- A call of a walk `glOk` checks sets none of `glKeep`'s ghosts, by its leaf or its results. -/
theorem glOk_call {A : Cut2} {Bs Cs : List Cut2} {callee : Cut2 → Callee} {lv : List Leaf}
    (h : glOk A Bs Cs callee (some lv) = true) {l : Leaf} (hl : l ∈ lv) {C : Cut2} (hC : C ∈ Cs)
    {lb : Label} (hs : l.stop = .call lb C.i) {j : Nat} (hj : glKeep j = true) :
    (σOf (exOf (callee C).res (callee C).resM) A C l.S).lookup j = none ∧
      (exOf (callee C).res (callee C).resM).contains j = false := by
  have h0 := List.all_eq_true.mp h l hl
  simp only [hs] at h0
  have h' := List.all_eq_true.mp h0 C hC
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h'
  refine ⟨lookup_none_of_all h'.1 hj, Bool.eq_false_iff.mpr fun hc => ?_⟩
  have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp hc, hj⟩
  rw [h'.2] at this
  cases this

/-- The regions of a cut of part e whose bytes a leaf from it writes or leaves dirty past the next
cut: the slots' tags (`z4`, `z1`: the slots' block, from `posix_memalign`), the `Pool` (`c965`,
`fw2`: the mutex released, into `j969`), a sleeper's thread (`sk`: its futex word). -/
def hsOf : Nat → List Nat
  | 7971 | 7989 | 8113 | 8588 => [own 1]
  | 8508 => [own 3]
  | _ => []

/-- A walk of part e from `A`: `walkOk`, and its leaves' ranges `limsOk` with `hsOf`. -/
def eOk (A : Cut2) (w : Option (List Leaf)) : Bool :=
  walkOk callee eStops A eTgts w && limsOk callee A eTgts (hsOf A.i) w

theorem eOk.walk {A : Cut2} {w : Option (List Leaf)} (h : eOk A w = true) :
    walkOk callee eStops A eTgts w = true :=
  (Bool.and_eq_true _ _ ▸ h).1

theorem eOk.lims {A : Cut2} {w : Option (List Leaf)} (h : eOk A w = true) :
    limsOk callee A eTgts (hsOf A.i) w = true :=
  (Bool.and_eq_true _ _ ▸ h).2

end

end ProverAsm.Bus.X64.Products.RL.E
