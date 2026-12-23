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
theorem c975_plain : Plain c975 := cutL_plain.withRet _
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

theorem eBlocks_carry {g g' : Nat → BitVec 64} {cap : Nat → Nat} (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hgl : ∀ j, glKeep j = true → g' j = g j) : eBlocks g' cap = eBlocks g cap := by
  unfold eBlocks
  rw [treeE_carry (by decide) hg hgl, treeE_carry (by decide) hg hgl, treeE_carry (by decide) hg hgl,
    seB_carry hg]

theorem caps_carry {g g' : Nat → BitVec 64} {cap : Nat → Nat} (hgl : ∀ j, glKeep j = true → g' j = g j)
    (h : ∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) : ∀ t < 3, (g' (1205 + 10 * t)).toNat ≤ cap t :=
  fun t ht => by
    rw [hgl _ (by simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)]
    exact h t ht

/-- `XE` across a change of ghosts that keeps `rlKeep`'s and `glKeep`'s and of memory that keeps the
scratches' cells, the runtime keeping the live blocks live. -/
theorem xe_carry {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hgl : ∀ j, glKeep j = true → g' j = g j) (hc : CellsKept T sc d.dmem d'.dmem) (hkl : KeepsLive σ σ')
    (h : XE T sc bk σ g d) : XE T sc bk σ' g' d' := by
  obtain ⟨cap, hcap, ho⟩ := h
  exact ⟨cap, caps_carry hgl hcap, by rw [eBlocks_carry hg hgl]; exact ho.keep hc hkl⟩

/-- **A walk from `A` keeps `p`'s ghosts**: no edge to a cut of `Bs` sets one, nor a call
returning to a cut of `Cs` (`callee`), by its leaf or its results. -/
def glOk (p : Nat → Bool) (A : Cut2) (Bs Cs : List Cut2) (callee : Cut2 → Callee) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => Bs.all fun B => B.i != n || (σOf [] A B l.S).all fun q => !p q.1
    | .call _ n => Cs.all fun C => C.i != n ||
        let ex := exOf (callee C).res (callee C).resM
        (σOf ex A C l.S).all (fun q => !p q.1) && !ex.any p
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

/-- An edge of a walk `glOk p` checks sets none of `p`'s ghosts. -/
theorem glOk_at {p : Nat → Bool} {A : Cut2} {Bs Cs : List Cut2} {callee : Cut2 → Callee} {lv : List Leaf}
    (h : glOk p A Bs Cs callee (some lv) = true) {l : Leaf} (hl : l ∈ lv) {B : Cut2} (hB : B ∈ Bs)
    (hs : l.stop = .at B.i) {j : Nat} (hj : p j = true) : (σOf [] A B l.S).lookup j = none := by
  have h0 := List.all_eq_true.mp h l hl
  simp only [hs] at h0
  have h' := List.all_eq_true.mp h0 B hB
  simp only [bne_self_eq_false, Bool.false_or] at h'
  exact lookup_none_of_all h' hj

/-- A call of a walk `glOk p` checks sets none of `p`'s ghosts, by its leaf or its results. -/
theorem glOk_call {p : Nat → Bool} {A : Cut2} {Bs Cs : List Cut2} {callee : Cut2 → Callee} {lv : List Leaf}
    (h : glOk p A Bs Cs callee (some lv) = true) {l : Leaf} (hl : l ∈ lv) {C : Cut2} (hC : C ∈ Cs)
    {lb : Label} (hs : l.stop = .call lb C.i) {j : Nat} (hj : p j = true) :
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

/-! ### The slots' block (`posix_memalign` at 7714, `free` at 8349) -/

/-- The most slots (`TOPOLOGY`'s two counts' sum; above it the overflow's stop `.LBB384_1090`):
`384` bytes a slot fit in 63 bits. -/
def slotsMax : Nat := 24019198012642645

/-- The slots' count, `TOPOLOGY`'s two counts' sum (`tq`'s walk; ghost 1403 from `pm` on). -/
def sN : Sym := .bin .add .W64 (.load 21 8 8) (.load 21 0 8)

/-- `384 s` as the code computes it, `(s << 7) + 2 (s << 7)` (`posix_memalign`'s size, RDX). -/
def r384 (s : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W64 s (.lit 7)) (.bin .mul .W64 (.bin .shl .W64 s (.lit 7)) (.lit 2))

/-- `s` above `slotsMax`. -/
def cMax (s : Sym) : SBool :=
  .and (.not (.cmp .ult .W64 s (.lit slotsMax))) (.not (.cmp .eq .W64 s (.lit slotsMax)))

/-- `384 s` zero: no slot. -/
def cZero (s : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 (r384 s) (r384 s)) (.lit 0)

/-- `posix_memalign`'s status (EAX, ghost 1406) not `0`. -/
def cSt : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (v 1406) (v 1406)) (.lit 0))

/-- The slots' capacity (ghost 1408, at 96) zero: no block to free. -/
def cCap : SBool := .cmp .eq .W64 (v 1408) (.lit 0)

/-- The ghosts of the slots: their count (1403), `TOPOLOGY`'s two counts (1404, 1405), the block
(1407) and its capacity (1408). -/
def slKeep (j : Nat) : Bool := j == 1403 || j == 1404 || j == 1405 || j == 1407 || j == 1408

theorem vblk_zero {sz : Nat} {cap ptr : BitVec 64} (h : cap = 0) : vblk sz cap ptr = [] := by
  subst h; rfl

theorem vblk_ne {sz : Nat} {cap ptr : BitVec 64} (h : cap ≠ 0) : vblk sz cap ptr = [(ptr, sz * cap.toNat)] := by
  unfold vblk
  split
  · exact absurd ‹_› h
  · rfl

/-- At `pm`: when `posix_memalign` succeeded (EAX, ghost 1406), the slots' block (1407) of `384`
bytes a slot (the count, 1403). -/
def pBlk (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  if (g 1406).setWidth 32 = 0 then [(g 1407, 384 * (g 1403).toNat)] else []

/-- **Part e's facts at `pm`**: `XE`'s blocks and the slots' block `posix_memalign` handed out
(`pBlk`). -/
def XP (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧
    Owns bk T sc (pBlk g ++ eBlocks g cap) σ d.dmem

/-- At `pm` and from the slots' block on: the slots' count (1403) the sum of `TOPOLOGY`'s two (1404,
1405), which the tags' setup tests and the reduction's end counts. -/
def ZS (g : Nat → BitVec 64) : Prop := g 1403 = g 1405 + g 1404

/-- **Part e's facts from the slots' block on** (`zs` to `c975`): `XE`'s blocks and the slots' block
(1407) of its capacity (1408, the count 1403, `ZS`, the workers' count `T`), `384` bytes a slot. -/
def XS (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧ g 1408 = g 1403 ∧ ZS g ∧
    (g 1403).toNat = T ∧ Owns bk T sc (vblk 384 (g 1408) (g 1407) ++ eBlocks g cap) σ d.dmem

/-- `XS` across a change of ghosts that keeps `rlKeep`'s, `glKeep`'s and `slKeep`'s and of memory
that keeps the scratches' cells, the runtime keeping the live blocks live. -/
theorem xs_carry {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hgl : ∀ j, glKeep j = true → g' j = g j) (hsl : ∀ j, slKeep j = true → g' j = g j)
    (hc : CellsKept T sc d.dmem d'.dmem) (hkl : KeepsLive σ σ') (h : XS T sc bk σ g d) :
    XS T sc bk σ' g' d' := by
  obtain ⟨cap, hcap, h8, hzs, hT, ho⟩ := h
  rw [← hsl 1408 rfl, ← hsl 1407 rfl, ← eBlocks_carry (cap := cap) hg hgl] at ho
  exact ⟨cap, caps_carry hgl hcap, by rw [hsl 1408 rfl, hsl 1403 rfl, h8],
    by unfold ZS; rw [hsl 1403 rfl, hsl 1404 rfl, hsl 1405 rfl]; exact hzs, by rw [hsl 1403 rfl]; exact hT,
    ho.keep hc hkl⟩

/-- `XS` with no slot: `XE`. -/
theorem xs_of_xe {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h8 : g 1408 = 0) (h3 : g 1403 = 0) (hzs : ZS g)
    (hT : (g 1403).toNat = T) (h : XE T sc bk σ g d) : XS T sc bk σ g d := by
  obtain ⟨cap, hcap, ho⟩ := h
  exact ⟨cap, hcap, h8.trans h3.symm, hzs, hT, by rw [h8]; exact ho⟩

/-- The ghosts part e's walks keep besides `rlKeep`'s: the trees' groups' (`glKeep`) and the
slots' (`slKeep`). -/
def eKeep (j : Nat) : Bool := glKeep j || slKeep j

theorem eKeep_gl {j : Nat} (h : glKeep j = true) : eKeep j = true := by simp [eKeep, h]

theorem eKeep_sl {j : Nat} (h : slKeep j = true) : eKeep j = true := by simp [eKeep, h]

/-- The cuts with the slots' block (`XS`): from the tags' setup (`zs`, 7952) to its `free` (`c975`,
8344), and the dispatch's out-of-line cuts past the teardown but `ti0` (8531). -/
def slotCut (i : Nat) : Bool := (7952 ≤ i && i ≤ 8344) || (8500 ≤ i && i != 8531)

/-- In the loop that clears four tags at once (`z4`): the slots done (1409) and to do so (1410),
multiples of four, at least four to go; those and the slots left over (1411, fewer than four) the
count (1403); the tags' window (1412) at the next slot. -/
def Z4 (g : Nat → BitVec 64) : Prop :=
  (g 1409).toNat % 4 = 0 ∧ (g 1409).toNat + 4 ≤ (g 1410).toNat ∧ (g 1410).toNat % 4 = 0 ∧
    (g 1410).toNat + (g 1411).toNat = (g 1403).toNat ∧ (g 1411).toNat < 4 ∧
    g 1412 = g 1407 + BitVec.ofNat 64 (384 * (g 1409).toNat)

/-- In the loop that clears one tag at a time (`z1`): from the slot `c` (1413) the slots left over's
bytes (1411, slots of 384 bytes, within the count's), the offset (1414) at one of them; the tag's
window (1412) at the slot. -/
def Z1 (g : Nat → BitVec 64) : Prop :=
  ∃ c : Nat, g 1413 = g 1407 + BitVec.ofNat 64 (384 * c) ∧ 384 * c + (g 1411).toNat ≤ 384 * (g 1403).toNat ∧
    (g 1411).toNat % 384 = 0 ∧ (g 1414).toNat % 384 = 0 ∧ (g 1414).toNat < (g 1411).toNat ∧
    g 1412 = g 1413 + g 1414

/-- In the reduction (`rd`): the end (1427) the count's bytes, the slot's offset (1426) one of them
below it, the slot's window (1429) at it. -/
def RD (g : Nat → BitVec 64) : Prop :=
  (g 1427).toNat = 384 * (g 1403).toNat ∧ (g 1426).toNat % 384 = 0 ∧ (g 1426).toNat < (g 1427).toNat ∧
    g 1429 = g 1407 + g 1426

/-- The cuts of the tags' setup and loops and of the reduction. -/
def zFree (i : Nat) : Bool := i != 7952 && i != 7971 && i != 7989 && i != 8184

/-- The tags' and the reduction's facts at cut `i` (`ZS`, `Z4`, `Z1`, `RD`; none elsewhere). -/
def zInv (i : Nat) (g : Nat → BitVec 64) : Prop :=
  if i = 7952 then ZS g else if i = 7971 then Z4 g else if i = 7989 then Z1 g else if i = 8184 then RD g
  else True

theorem zInv_free {i : Nat} (h : zFree i = true) (g : Nat → BitVec 64) : zInv i g := by
  simp only [zFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  simp [zInv, h.1.1.1, h.1.1.2, h.1.2, h.2]

theorem zInv_zs {g : Nat → BitVec 64} : zInv 7952 g ↔ ZS g := by simp [zInv]

theorem zInv_z4 {g : Nat → BitVec 64} : zInv 7971 g ↔ Z4 g := by simp [zInv]

theorem zInv_z1 {g : Nat → BitVec 64} : zInv 7989 g ↔ Z1 g := by simp [zInv]

theorem zInv_rd {g : Nat → BitVec 64} : zInv 8184 g ↔ RD g := by simp [zInv]

/-- `ZS` from the edge's ghosts: the count `sN`, `TOPOLOGY`'s two counts. -/
theorem zs_of [Kraken.Labels] {env : Env} {g : Nat → BitVec 64} (h3 : g 1403 = sN.eval env)
    (h4 : g 1404 = (Sym.load 21 0 8).eval env) (h5 : g 1405 = (Sym.load 21 8 8).eval env) : ZS g := by
  unfold ZS
  rw [h3, h4, h5]
  simp [sN, Sym.eval, BinOp.apply]

/-- **Part e's facts at its cut `i`**: `XP` at `pm` (7714) with the slots' count (`ZS`, the workers'
`T`), `XS` and the
tags' facts (`zInv`) at a cut with the slots' block, else `XE`. -/
def xeAt (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) :
    RtState → (Nat → BitVec 64) → MachineData → Prop :=
  if i = 7714 then fun σ g d => XP T sc bk σ g d ∧ ZS g ∧ (g 1403).toNat = T
  else if slotCut i then fun σ g d => XS T sc bk σ g d ∧ zInv i g else XE T sc bk

theorem xeAt_P {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} (h : i = 7714) :
    xeAt T sc bk i = fun σ g d => XP T sc bk σ g d ∧ ZS g ∧ (g 1403).toNat = T := by
  simp [xeAt, h]

theorem xeAt_S {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} (h : i ≠ 7714)
    (hs : slotCut i = true) : xeAt T sc bk i = fun σ g d => XS T sc bk σ g d ∧ zInv i g := by
  simp [xeAt, h, hs]

/-- At a cut with the slots' block but the tags': `XS`. -/
theorem xeAt_S0 {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} (h : i ≠ 7714)
    (hs : slotCut i = true) (hz : zFree i = true) : xeAt T sc bk i = XS T sc bk := by
  rw [xeAt_S h hs]
  funext σ g d
  exact propext ⟨And.left, fun hx => ⟨hx, zInv_free hz g⟩⟩

theorem xeAt_E {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} (h : i ≠ 7714)
    (hs : slotCut i = false) : xeAt T sc bk i = XE T sc bk := by
  simp [xeAt, h, hs]

/-- `xeAt` across a change of ghosts that keeps `rlKeep`'s and `eKeep`'s and of memory that keeps the
scratches' cells, the runtime keeping the live blocks live, between two cuts both with the slots'
block or both without, neither `pm` and the second none of the tags'. -/
theorem xeAt_carry {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i i' : Nat} (hi : i ≠ 7714)
    (hi' : i' ≠ 7714) (hs : slotCut i' = slotCut i) (hz : zFree i' = true) {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hg : ∀ j, rlKeep j = true → g' j = g j)
    (he : ∀ j, eKeep j = true → g' j = g j) (hc : CellsKept T sc d.dmem d'.dmem) (hkl : KeepsLive σ σ')
    (h : xeAt T sc bk i σ g d) : xeAt T sc bk i' σ' g' d' := by
  cases hsi : slotCut i
  · rw [xeAt_E hi hsi] at h
    rw [xeAt_E hi' (hs.trans hsi)]
    exact xe_carry hg (fun j hj => he j (eKeep_gl hj)) hc hkl h
  · rw [xeAt_S hi hsi] at h
    rw [xeAt_S0 hi' (hs.trans hsi) hz]
    exact xs_carry hg (fun j hj => he j (eKeep_gl hj)) (fun j hj => he j (eKeep_sl hj)) hc hkl h.1

/-- `384 x` as the code computes it, `x` at most `slotsMax`. -/
theorem r384_toNat {x : BitVec 64} (h : x.toNat ≤ slotsMax) :
    (BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 7))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2))).toNat =
      384 * x.toNat := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hm : slotsMax = 24019198012642645 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, h7]
  have e1 : (x <<< 7).toNat = x.toNat * 128 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h64]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_mul, e1, e2, h64]
  omega

section
variable [Kraken.Labels]

/-- `s` not above `slotsMax`. -/
theorem cMax_false {env : Env} {s : Sym} (h : (cMax s).eval env = false) : (s.eval env).toNat ≤ slotsMax := by
  have hb : (BitVec.ofNat 64 slotsMax).toNat = slotsMax := rfl
  simp only [cMax, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.and_eq_false_iff, Bool.not_eq_false',
    BitVec.ult, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | h
  · rw [hb] at h; omega
  · rw [h, hb]

/-- `384 s` as the code computes it (`r384`), `s` not above `slotsMax`. -/
theorem r384_eval {env : Env} {s : Sym} (h : (cMax s).eval env = false) :
    ((r384 s).eval env).toNat = 384 * (s.eval env).toNat :=
  r384_toNat (cMax_false h)

/-- `384 s` zero: `s` zero. -/
theorem cZero_true {env : Env} {s : Sym} (h : (cZero s).eval env = true) (hm : (cMax s).eval env = false) :
    s.eval env = 0 := by
  have e := r384_eval hm
  simp only [cZero, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq,
    Sym.eval] at h
  have h0 : ((r384 s).eval env).toNat = 0 := by
    show (Sym.eval env (r384 s)).toNat = 0
    rw [show Sym.eval env (r384 s) = BitVec.ofNat 64 0 from h]; rfl
  have h1 : (s.eval env).toNat = 0 := by omega
  exact BitVec.eq_of_toNat_eq (by simpa using h1)

/-- `384 s` not zero: `s` not zero. -/
theorem cZero_false {env : Env} {s : Sym} (h : (cZero s).eval env = false) (hm : (cMax s).eval env = false) :
    0 < (s.eval env).toNat := by
  have e := r384_eval hm
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hz : Sym.eval env (r384 s) = BitVec.ofNat 64 0 := BitVec.eq_of_toNat_eq (by rw [e, h0]; rfl)
  simp [cZero, SBool.eval, CmpOp.apply, BinOp.apply, Sym.eval, hz] at h

/-- `posix_memalign`'s status `0`. -/
theorem cSt_false {env : Env} (h : cSt.eval env = false) : (env.vars 1406).setWidth 32 = 0 := by
  simp only [cSt, SBool.eval, CmpOp.apply, BinOp.apply, Sym.eval, Bool.not_eq_false', beq_iff_eq, v] at h
  simp only [low, ext] at h
  simpa [Width.bits, BitVec.and_self] using h

/-- The slots' capacity `0`. -/
theorem cCap_true {env : Env} (h : cCap.eval env = true) : env.vars 1408 = 0 := by
  simpa [cCap, SBool.eval, CmpOp.apply, Sym.eval, v] using h

/-- The slots' capacity not `0`. -/
theorem cCap_false {env : Env} (h : cCap.eval env = false) : env.vars 1408 ≠ 0 := by
  simpa [cCap, SBool.eval, CmpOp.apply, Sym.eval, v] using h

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **The slots' count is the workers'**: at a cut with `PR`, `TOPOLOGY`'s two counts (`sN`, constant
region 21) sum to `T` (`PoolReady`'s `TopologyAt`; `T` below `2 ^ 64`, the workers' array not
wrapping around). -/
theorem sN_T {A : Cut2} (hAs : Std A) {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st) :
    (sN.eval (A.envAt k g st.data)).toNat = T := by
  obtain ⟨σ, -, -, ⟨lines, ⟨⟨perf, eff, hp, he, -, hT, -⟩, ⟨-, -, -, -, -, -, -, -, -, -, hnw, -⟩, -⟩, -⟩, -⟩ :=
    hA.p.2.rt
  have hb := hAs.const_base rfl hA.m 11 (by decide)
  have e0 : (A.envAt k g st.data).load 21 0 8 = BitVec.ofNat 64 perf :=
    ProverAsm.Transcript.X64Tier.load_of_wordAt (by
      rw [show (21 : Nat) = 10 + 11 from rfl, hb,
        show addrOf consts[11].1 + BitVec.ofNat 64 0 = addrOf consts[11].1 from BitVec.add_zero _]
      exact hp)
  have e8 : (A.envAt k g st.data).load 21 8 8 = BitVec.ofNat 64 eff :=
    ProverAsm.Transcript.X64Tier.load_of_wordAt (by rw [show (21 : Nat) = 10 + 11 from rfl, hb]; exact he)
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hw : workerBytes = 24 := rfl
  unfold NoWrap at hnw
  rw [hw, h64] at hnw
  simp only [sN, Sym.eval, BinOp.apply, low_W64, ext_W64, e0, e8]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64]
  omega

end

/-- A leaf at directive `n`. -/
def atN (n : Nat) : Stop → Bool
  | .at m => m == n
  | _ => false

/-- A leaf at a call returning to directive `n`. -/
def callN (n : Nat) : Stop → Bool
  | .call _ m => m == n
  | _ => false

/-- The ghosts of the leaves of a walk at a stop `p` takes: the edge's (`σf`) sets ghost `j` to `s`
(`none`: keeps it). -/
def lkOk (p : Stop → Bool) (σf : Leaf → List (Nat × Sym)) (j : Nat) (s : Option Sym) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => !p l.stop || (σf l).lookup j == s
  | none => false

/-- The leaves of a walk at a stop `p` takes write only the ranges `qs` (`limOf`). -/
def limIn (p : Stop → Bool) (qs : List (Nat × Nat × Nat)) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => !p l.stop || (limOf l.S).all (qs.contains ·)
  | none => false

theorem limIn_leaf {p : Stop → Bool} {qs : List (Nat × Nat × Nat)} {lv : List Leaf}
    (h : limIn p qs (some lv) = true) {l : Leaf} (hl : l ∈ lv) (hp : p l.stop = true) :
    ∀ q ∈ limOf l.S, q ∈ qs := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hp, Bool.not_true, Bool.false_or, List.all_eq_true, List.contains_iff_mem] at h'
  exact h'

/-- The leaves of a walk at a stop `p` takes hold `c`. -/
def cdOk (p : Stop → Bool) (c : SBool × Bool) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => !p l.stop || l.conds.contains c
  | none => false

theorem lkOk_leaf {p : Stop → Bool} {σf : Leaf → List (Nat × Sym)} {j : Nat} {s : Option Sym}
    {lv : List Leaf} (h : lkOk p σf j s (some lv) = true) {l : Leaf} (hl : l ∈ lv) (hp : p l.stop = true) :
    (σf l).lookup j = s := by
  have h' := List.all_eq_true.mp h l hl
  simpa [hp] using h'

theorem cdOk_leaf {p : Stop → Bool} {c : SBool × Bool} {lv : List Leaf} (h : cdOk p c (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) (hp : p l.stop = true) : c ∈ l.conds := by
  have h' := List.all_eq_true.mp h l hl
  simpa [hp] using h'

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

/-! ### The slots' tags (`zs`, `z4`, `z1`) and their reduction (`rd`) -/

/-- Ghosts `σ` with the window's ghost `w` the sum of ghosts `a` and `b` after them. -/
def winσ (w a b : Nat) (σ : List (Nat × Sym)) : List (Nat × Sym) :=
  (w, .bin .add .W64 (sv σ a) (sv σ b)) :: σ.filter (·.1 != w)

/-- The ghosts of an edge of the tags' loops or the reduction from `A` to `B`: `σOf`'s, and into
`z1` its tag's window (1412) at the slot (1413) plus the offset (1414), into `rd` its slot's window
(1429) at the block (1407) plus the offset (1426), as their aliases place them (`σOf` keeps a
region of `A` on the window's ghost instead). -/
def zσ (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  if B.i = 7989 then winσ 1412 1413 1414 (σOf [] A B S)
  else if B.i = 8184 then winσ 1429 1407 1426 (σOf [] A B S)
  else σOf [] A B S

/-- An edge of the tags' loops or the reduction from `A` to `B`: `edgeOk2` under `zσ` with `B`'s regions from 26 on
new, its ghosts none of the base ones, `rlKeep`'s or `eKeep`'s, its ranges `limsE`'s with `hsOf`, its
writes the stack's, the window's (region 26) or `IN_TASK`'s byte, the ranges on region 26 inside it. -/
def zEdge (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (zσ A B S) A B 26 S (limOf S) && KeepsBase (zσ A B S) &&
    (zσ A B S).all (fun q => !(rlKeep q.1 || eKeep q.1)) && limsE (zσ A B S) [] A B (hsOf A.i) (limOf S) &&
    (limOf S).all (fun q => StackLim q || q.1 == 26 || q == (24, 0, 1)) &&
    (A.dirty.tail ++ limOf S).all fun q => q.1 != 26 || decide (q.2.2 ≤ sizeAt A.toCut 26)

/-- A walk of the tags' loops or the reduction from `A`: every leaf at a cut of `Bs`, by `zEdge`. -/
def zOk (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => Bs.any fun B => B.i == n && zEdge A B l.S
    | _ => false
  | none => false

theorem zOk_leaf {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : zOk A Bs (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) : ∃ B ∈ Bs, l.stop = .at B.i ∧ zEdge A B l.S = true := by
  have h' := List.all_eq_true.mp h l hl
  cases hs : l.stop with
  | «at» n =>
    simp only [hs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨B, hB, hi, he⟩ := h'
    exact ⟨B, hB, by rw [hi], he⟩
  | _ => simp [hs] at h'

theorem zEdge_parts {A B : Cut2} {S : SState} (h : zEdge A B S = true) :
    edgeOk2 (zσ A B S) A B 26 S (limOf S) = true ∧ KeepsBase (zσ A B S) = true ∧
      (∀ j, rlKeep j = true → (zσ A B S).lookup j = none) ∧ (∀ j, eKeep j = true → (zσ A B S).lookup j = none) ∧
      limsE (zσ A B S) [] A B (hsOf A.i) (limOf S) = true ∧ (∀ q ∈ limOf S, StackLim q = true ∨ q.1 = 26 ∨ q = (24, 0, 1)) ∧
      ∀ q ∈ A.dirty.tail ++ limOf S, q.1 = 26 → q.2.2 ≤ sizeAt A.toCut 26 := by
  simp only [zEdge, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, fun j hj => lookup_none_of_all (p := fun j => rlKeep j || eKeep j) h3 (by simp [hj]),
    fun j hj => lookup_none_of_all (p := fun j => rlKeep j || eKeep j) h3 (by simp [hj]), h4,
    fun q hq => by simpa [or_assoc] using List.all_eq_true.mp h5 q hq,
    fun q hq h26 => by simpa [h26] using List.all_eq_true.mp h6 q hq⟩

/-- The tags' walks' conditions and ghosts: each leaf at a target `B` of `spec` holds `B`'s conditions
and sets (`zσ`) `B`'s ghosts as `spec` gives (`none`: keeps it). -/
def zLk (A : Cut2) (spec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym))) :
    Option (List Leaf) → Bool
  | some lv => lv.all fun l => spec.all fun p => !atN p.1.i l.stop ||
      (p.2.1.all fun c => l.conds.contains c) && p.2.2.all fun q => (zσ A p.1 l.S).lookup q.1 == q.2
  | none => false

theorem zLk_leaf {A : Cut2} {spec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym))}
    {lv : List Leaf} (h : zLk A spec (some lv) = true) {l : Leaf} (hl : l ∈ lv) {B : Cut2}
    {cs : List (SBool × Bool)} {ls : List (Nat × Option Sym)} (hp : (B, cs, ls) ∈ spec) (hs : l.stop = .at B.i) :
    (∀ c ∈ cs, c ∈ l.conds) ∧ ∀ q ∈ ls, (zσ A B l.S).lookup q.1 = q.2 := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h l hl) _ hp
  simp only [hs, atN, BEq.rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq] at h'
  exact h'

/-- The setup's test: `TOPOLOGY`'s counts' sum less one at least `3` (four slots or more). -/
def cz3 : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (v 1404) (v 1405)) (.lit 1)) (.lit 3))

/-- No slot. -/
def c0 : SBool := .cmp .eq .W64 (v 1403) (.lit 0)

/-- The four-at-a-time loop goes on: the slots done (1409) plus four not those to do so (1410). -/
def cz4 : SBool := .not (.cmp .eq .W64 (v 1410) (.bin .add .W64 (.lit 4) (v 1409)))

/-- No slot left over (1411). -/
def c11 : SBool := .cmp .eq .W64 (.bin .and .W64 (v 1411) (v 1411)) (.lit 0)

/-- No chunk (1401): `drain_into_slots` not called at 8129. -/
def c1401 : SBool := .cmp .eq .W64 (.bin .and .W64 (v 1401) (v 1401)) (.lit 0)

/-- The one-at-a-time loop goes on: the next offset (1414) not the end (1411). -/
def cz1 : SBool := .not (.cmp .eq .W64 (v 1411) (.bin .add .W64 (.lit 384) (v 1414)))

/-- `384 s` of a 32-bit `s`, as the code computes it. -/
def s384 (s : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W32 s (.lit 7)) (.bin .mul .W64 (.bin .shl .W32 s (.lit 7)) (.lit 2))

/-- The slots to do four at a time: the count's multiple of four. -/
def sMask : Sym := .bin .and .W64 (v 1403) (.lit 36028797018963964)

/-- The slots left over: the count's low two bits. -/
def s3 : Sym := .bin .and .W32 (v 1403) (.lit 3)

/-- The slots done, four more. -/
def s4 : Sym := .bin .add .W64 (.lit 4) (v 1409)

/-- The first slot left over: the block plus `384` of the slots done. -/
def sNext : Sym := .bin .add .W64 (v 1407) (.bin .shl .W64 (.bin .add .W64 s4 (.bin .mul .W64 s4 (.lit 2))) (.lit 7))

/-- The tags' setup's leaves: no slot to `zj`; four or more to `z4` (none done, the count's multiple
of four to do, the rest left over, the window at the block); fewer to `z1` (from the block, the rest's
bytes). -/
def zsSpec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(zj, [(c0, true)], []),
    (z4, [(cz3, true), (c0, false)], [(1409, some (.lit 0)), (1410, some sMask), (1411, some s3), (1412, some (v 1407))]),
    (z1, [(cz3, false), (c0, false)], [(1413, some (v 1407)), (1414, some (.lit 0)), (1411, some (s384 s3))])]

/-- `z4`'s leaves: four more (the window 1536 bytes on); to `z1` the slots left over, none to
`zj`. -/
def z4Spec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(z4, [(cz4, true)], [(1409, some s4), (1410, none), (1411, none), (1412, some (.ptr 26 1536))]),
    (z1, [(cz4, false), (c11, false)], [(1413, some sNext), (1414, some (.lit 0)), (1411, some (s384 (v 1411)))])]

/-- `z1`'s leaves: the next slot. -/
def z1Spec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(z1, [(cz1, true)], [(1414, some (.bin .add .W64 (.lit 384) (v 1414))), (1413, none), (1411, none)])]

/-- `3 s << 7`, as the code computes `384 s`. -/
def s3x (s : Sym) : Sym := .bin .shl .W64 (.bin .add .W64 s (.bin .mul .W64 s (.lit 2))) (.lit 7)

/-- The reduction's end: the count's bytes from `TOPOLOGY`'s two counts. -/
def sEnd : Sym := .bin .add .W64 (s3x (v 1405)) (s3x (v 1404))

/-- The reduction's last slot: the next offset (1426) the end (1427). -/
def cRd : SBool := .cmp .eq .W64 (v 1427) (.bin .add .W64 (.lit 384) (v 1426))

/-- `j969`'s leaf to the reduction: some slot, from the first, to the count's bytes. -/
def j969Spec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(rd, [(c0, false)], [(1426, some (.lit 0)), (1427, some sEnd)])]

/-- The reduction's leaves: the next slot, the end kept. -/
def rdSpec : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(rd, [(cRd, false)], [(1426, some (.bin .add .W64 (.lit 384) (v 1426))), (1427, none)])]

theorem and3_toNat (x : BitVec 64) : (BinOp.apply .and .W32 x (BitVec.ofNat 64 3)).toNat = x.toNat % 4 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
  have : (BitVec.ofNat 64 3).toNat = 3 := rfl
  rw [this, show (3 : Nat) % 2 ^ 32 = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem mask_toNat (x : BitVec 64) (h : x.toNat < 2 ^ 55) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 36028797018963964)).toNat = x.toNat - x.toNat % 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  have : (BitVec.ofNat 64 36028797018963964).toNat = 36028797018963964 := rfl
  rw [this]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show x.toNat - x.toNat % 4 = x.toNat / 2 ^ 2 * 2 ^ 2 by omega, Nat.testBit_mul_two_pow]
  by_cases h55 : 55 ≤ i
  · have h1 : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) h55))
    have h2 : Nat.testBit 36028797018963964 i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 36028797018963964 < 2 ^ 55)
        (Nat.pow_le_pow_right (by omega) h55))
    rw [h1, h2]
    by_cases h2 : 2 ≤ i
    · simp only [Nat.testBit_div_two_pow, show i - 2 + 2 = i by omega, h1, h2, decide_true, Bool.and_false]
    · simp [h2]
  · by_cases h2 : 2 ≤ i
    · simp only [Nat.testBit_div_two_pow, show i - 2 + 2 = i by omega, h2, decide_true, Bool.true_and]
      have : Nat.testBit 36028797018963964 i = true :=
        (by decide : ∀ i < 55, 2 ≤ i → Nat.testBit 36028797018963964 i = true) i (by omega) h2
      rw [this, Bool.and_true]
    · have : Nat.testBit 36028797018963964 i = false :=
        (by decide : ∀ i < 2, Nat.testBit 36028797018963964 i = false) i (by omega)
      simp [this, h2]

theorem s384_toNat {x : BitVec 64} (h : x.toNat < 4) :
    (BinOp.apply .add .W64 (BinOp.apply .shl .W32 x (BitVec.ofNat 64 7))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 x (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2))).toNat =
      384 * x.toNat := by
  have h7 : shiftCount .W32 (BitVec.ofNat 64 7) = 7 := by decide
  have e1 : (ext .W32 (low .W32 x <<< 7)).toNat = x.toNat * 2 ^ 7 := by
    simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : x.toNat % 2 ^ 32 = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [this]
    rw [Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 7 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 7 < 2 ^ 64)]
  simp only [BinOp.apply, low_W64, ext_W64, h7]
  rw [BitVec.toNat_add, BitVec.toNat_mul, e1]
  have : (BitVec.ofNat 64 2).toNat = 2 := rfl
  rw [this]
  omega

theorem sNext_eq {b c : BitVec 64} (h : 384 * (c.toNat + 4) < 2 ^ 64) :
    BinOp.apply .add .W64 b (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 4) c)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) c) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 7)) =
      b + BitVec.ofNat 64 (384 * (c.toNat + 4)) := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h7]
  refine congrArg (b + ·) ?_
  apply BitVec.eq_of_toNat_eq
  have h4 : (BitVec.ofNat 64 4 + c).toNat = c.toNat + 4 := by
    rw [BitVec.toNat_add]; have : (BitVec.ofNat 64 4).toNat = 4 := rfl; rw [this]; omega
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_mul, h4, h2, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [h64] at h ⊢
  omega

end

end ProverAsm.Bus.X64.Products.RL.E
