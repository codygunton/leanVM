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

/-- The ghosts of the slots: their count (1403), block (1407) and capacity (1408). -/
def slKeep (j : Nat) : Bool := j == 1403 || j == 1407 || j == 1408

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

/-- **Part e's facts from the slots' block on** (`zs` to `j969`): `XE`'s blocks and the slots' block
(1407) of its capacity (1408, the count 1403, none when `0`), `384` bytes a slot. -/
def XS (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧ g 1408 = g 1403 ∧
    Owns bk T sc (vblk 384 (g 1408) (g 1407) ++ eBlocks g cap) σ d.dmem

/-- `XS` across a change of ghosts that keeps `rlKeep`'s, `glKeep`'s and `slKeep`'s and of memory
that keeps the scratches' cells, the runtime keeping the live blocks live. -/
theorem xs_carry {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hgl : ∀ j, glKeep j = true → g' j = g j) (hsl : ∀ j, slKeep j = true → g' j = g j)
    (hc : CellsKept T sc d.dmem d'.dmem) (hkl : KeepsLive σ σ') (h : XS T sc bk σ g d) :
    XS T sc bk σ' g' d' := by
  obtain ⟨cap, hcap, h8, ho⟩ := h
  rw [← hsl 1408 rfl, ← hsl 1407 rfl, ← eBlocks_carry (cap := cap) hg hgl] at ho
  exact ⟨cap, caps_carry hgl hcap, by rw [hsl 1408 rfl, hsl 1403 rfl, h8], ho.keep hc hkl⟩

/-- `XS` with no slot: `XE`. -/
theorem xs_of_xe {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h8 : g 1408 = 0) (h3 : g 1403 = 0) (h : XE T sc bk σ g d) :
    XS T sc bk σ g d := by
  obtain ⟨cap, hcap, ho⟩ := h
  exact ⟨cap, hcap, h8.trans h3.symm, by rw [h8]; exact ho⟩

/-- The ghosts part e's walks keep besides `rlKeep`'s: the trees' groups' (`glKeep`) and the
slots' (`slKeep`). -/
def eKeep (j : Nat) : Bool := glKeep j || slKeep j

theorem eKeep_gl {j : Nat} (h : glKeep j = true) : eKeep j = true := by simp [eKeep, h]

theorem eKeep_sl {j : Nat} (h : slKeep j = true) : eKeep j = true := by simp [eKeep, h]

/-- The cuts with the slots' block (`XS`): from the tags' setup (`zs`, 7952) to the reduction
(`rd`, 8184), and the dispatch's out-of-line cuts past the teardown but `ti0` (8531). -/
def slotCut (i : Nat) : Bool := (7952 ≤ i && i ≤ 8184) || (8500 ≤ i && i != 8531)

/-- **Part e's facts at its cut `i`**: `XP` at `pm` (7714), `XS` at a cut with the slots' block,
else `XE`. -/
def xeAt (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) :
    RtState → (Nat → BitVec 64) → MachineData → Prop :=
  if i = 7714 then XP T sc bk else if slotCut i then XS T sc bk else XE T sc bk

theorem xeAt_P {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} (h : i = 7714) :
    xeAt T sc bk i = XP T sc bk := by
  simp [xeAt, h]

theorem xeAt_S {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} (h : i ≠ 7714)
    (hs : slotCut i = true) : xeAt T sc bk i = XS T sc bk := by
  simp [xeAt, h, hs]

theorem xeAt_E {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i : Nat} (h : i ≠ 7714)
    (hs : slotCut i = false) : xeAt T sc bk i = XE T sc bk := by
  simp [xeAt, h, hs]

/-- `xeAt` across a change of ghosts that keeps `rlKeep`'s and `eKeep`'s and of memory that keeps the
scratches' cells, the runtime keeping the live blocks live, between two cuts both with the slots'
block or both without, neither `pm`. -/
theorem xeAt_carry {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {i i' : Nat} (hi : i ≠ 7714)
    (hi' : i' ≠ 7714) (hs : slotCut i' = slotCut i) {σ σ' : RtState} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hg : ∀ j, rlKeep j = true → g' j = g j) (he : ∀ j, eKeep j = true → g' j = g j)
    (hc : CellsKept T sc d.dmem d'.dmem) (hkl : KeepsLive σ σ') (h : xeAt T sc bk i σ g d) :
    xeAt T sc bk i' σ' g' d' := by
  cases hsi : slotCut i
  · rw [xeAt_E hi hsi] at h
    rw [xeAt_E hi' (hs.trans hsi)]
    exact xe_carry hg (fun j hj => he j (eKeep_gl hj)) hc hkl h
  · rw [xeAt_S hi hsi] at h
    rw [xeAt_S hi' (hs.trans hsi)]
    exact xs_carry hg (fun j hj => he j (eKeep_gl hj)) (fun j hj => he j (eKeep_sl hj)) hc hkl h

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

end

end ProverAsm.Bus.X64.Products.RL.E
