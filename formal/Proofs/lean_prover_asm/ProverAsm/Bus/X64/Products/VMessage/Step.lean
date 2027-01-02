module

public import ProverAsm.Bus.X64.Products.VMessage.Cuts
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Bus.X64.Products.Closure.KitWrites

/-!
# `vertical::message`'s task: a step of the `add_message` block

The block's cuts (`mkB`) share their regions (`blockRs`), dirty ranges, aliases and bounds; the
ghosts below `400` (the frame's, the loop's) are the same at each. A cut's facts (`PB`): the rest
of the task's `Q`, which the block keeps (`hQ`); the ghosts' relations (`BlkG`), from which the
aliases and the bounds follow (`blk_alias`, `blk_bounds`); the ghosts' facts (`FactsHold`); the
accumulators (`AccInv`).

`bstep`: a walk with one leaf at the next cut, its edge and facts checked, keeps `PB`, the
accumulators the same (`accKeep`, `bstepK`) or increased by `formula`'s products (`accNew`,
`accHas`, `bstepN`). `BStep.trans` chains the steps.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Runtime.X64
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk add64)

@[expose] public section

/-- The ghosts' relations at the block's cuts: the return slot below the local area, the `eq`
factors at RAX + RCX, the local area 64-aligned, the table and the `eq` factors 32-aligned. -/
def BlkG (g : Nat → BitVec 64) : Prop :=
  g 22 = g 21 - 8#64 ∧ g 35 = g 33 + g 34 ∧ (g 21).toNat % 64 = 0 ∧ (g 19).toNat % 32 = 0 ∧
    (g 35).toNat % 32 = 0

/-- A block cut's facts: `Q`, `BlkG`, the ghosts' facts `F` over `add_message`'s arithmetic of the
group `G` and the `eq` factors `e`, the accumulators' sums `S`. -/
def PB (Q : (Nat → BitVec 64) → MachineData → Prop) (G : ProverAsm.Model.Gkr.Vertical.Group)
    (e : Fin 8 → E) (F : List (Nat × Fact At)) (S : Nat → E) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  Q g d ∧ BlkG g ∧ FactsHold (arith 8 G e) F g ∧ AccInv F g S

/-- The accumulators' ghosts the same at `F'` as at `F`, and not given by `σ`. -/
def accKeep (σ : List (Nat × Sym)) (F F' : List (Nat × Fact At)) : Bool :=
  (List.range 4).all fun k => (List.range 3).all fun c => (List.range 4).all fun w =>
    ghostOf F' (.acc k c w) == ghostOf F (.acc k c w) && match ghostOf F' (.acc k c w) with
      | some j => (σ.lookup j).isNone
      | none => false

/-- Every accumulator word of `F'` given by `σ`. -/
def accNew (σ : List (Nat × Sym)) (F' : List (Nat × Fact At)) : Bool :=
  F'.all fun q => match q.2 with
    | .acc _ _ _ => (σ.lookup q.1).isSome
    | _ => true

/-- Every accumulator word has a ghost at `F'`. -/
def accHas (F' : List (Nat × Fact At)) : Bool :=
  (List.range 4).all fun k => (List.range 3).all fun c => (List.range 4).all fun w =>
    (ghostOf F' (.acc k c w)).isSome

/-- `Q` survives a step of the block: the ghosts below `400` kept, the memory outside the dirty
ranges and the direction flag the same. -/
def QKeep [Host] (k : Nat) (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g g' d d', (∀ j < 400, g' j = g j) → SameOutside d.dmem d'.dmem (InLim (k0.envAt k g d) dirtyB) → d'.df = d.df →
    Q g d → Q g' d'

/-- Under `Q`, the `eq` factors' words (region 8) are `e`'s limbs. -/
def LoadsOk [Host] (k : Nat) (Q : (Nat → BitVec 64) → MachineData → Prop)
    (G : ProverAsm.Model.Gkr.Vertical.Group) (e : Fin 8 → E) : Prop :=
  ∀ g d, Q g d → ∀ r off q, (arith 8 G e).load r off = some q →
    (k0.envAt k g d).load r off 8 = lwk q.2.1 ((arith 8 G e).val q.1 q.2.2)

/-- A step of the block, from `A` to `B` with the accumulators' sums `S` to `S'`. -/
def BStep [Host] (C : WConf) (k : Nat) (m0 : MachineData) (Out : BitVec 64 → Prop)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (G : ProverAsm.Model.Gkr.Vertical.Group) (e : Fin 8 → E)
    (A B : Cut2) (F F' : List (Nat × Fact At)) (S S' : Nat → E) : Prop :=
  ∀ g st, At2 k m0 48 Out (fun _ _ => False) A (PB Q G e F S) g st →
    Eventually C.tr (fun st' => ∃ g', (∀ j < 400, g' j = g j) ∧
      At2 k m0 48 Out (fun _ _ => False) B (PB Q G e F' S') g' st') st

end

public section

/-- **The accumulators kept.** -/
theorem accInv_keep [Kraken.Labels] {σ : List (Nat × Sym)} {F F' : List (Nat × Fact At)} {env : Env}
    {S : Nat → E} (hI : AccInv F env.vars S) (h : accKeep σ F F' = true) :
    AccInv F' (gOf σ env) S := by
  intro k hk c hc
  have get : ∀ w < 4, ∃ j, ghostOf F' (.acc k c w) = some j ∧ ghostOf F (.acc k c w) = some j ∧
      gOf σ env j = env.vars j := by
    intro w hw
    have := h
    simp only [accKeep, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨he, hs⟩ := this k hk c hc w hw
    split at hs
    · rename_i j hj
      exact ⟨j, hj, he ▸ hj, gOf_none (Option.isNone_iff_eq_none.mp hs)⟩
    · cases hs
  obtain ⟨j0, j1, j2, j3, e0, e1, e2, e3, hv⟩ := hI k hk c hc
  obtain ⟨n0, f0, d0, v0⟩ := get 0 (by decide)
  obtain ⟨n1, f1, d1, v1⟩ := get 1 (by decide)
  obtain ⟨n2, f2, d2, v2⟩ := get 2 (by decide)
  obtain ⟨n3, f3, d3, v3⟩ := get 3 (by decide)
  rw [e0] at d0; rw [e1] at d1; rw [e2] at d2; rw [e3] at d3
  cases d0; cases d1; cases d2; cases d3
  exact ⟨j0, j1, j2, j3, f0, f1, f2, f3, by rw [v0, v1, v2, v3]; exact hv⟩

theorem accNew_sound {σ : List (Nat × Sym)} {F' : List (Nat × Fact At)} (h : accNew σ F' = true) :
    ∀ q ∈ F', ∀ k c w, q.2 = .acc k c w → (σ.lookup q.1).isSome := by
  intro q hq k c w he
  have := List.all_eq_true.mp h q hq
  rw [he] at this
  exact this

theorem accHas_sound {F' : List (Nat × Fact At)} (h : accHas F' = true) :
    ∀ k < 4, ∀ c < 3, ∀ w < 4, (ghostOf F' (.acc k c w)).isSome := by
  simp only [accHas, List.all_eq_true, List.mem_range] at h
  exact h

section
variable [Host] {k : Nat}

/-- A block cut's regions. -/
theorem blk_regions {c : Cut2} (hc : c.rs = blockRs) (g : Nat → BitVec 64) (d : MachineData) :
    (c.envAt k g d).regions = blockRs.map fun p => (g p.1, p.2) := by
  show c.regions g = _
  unfold Cut.regions
  rw [hc]

theorem blk_base {c : Cut2} (hc : c.rs = blockRs) (g : Nat → BitVec 64) (d : MachineData) {r : Nat}
    {p : Nat × Nat} (hr : blockRs[r]? = some p) : (c.envAt k g d).base r = g p.1 := by
  have : (c.envAt k g d).regions[r]? = some (g p.1, p.2) := by
    rw [blk_regions hc, List.getElem?_map, hr]; rfl
  exact Env.base_eq this

/-- A block cut's loads are `k0`'s. -/
theorem blk_load {c : Cut2} (hc : c.rs = blockRs) (g : Nat → BitVec 64) (d : MachineData) (r off n : Nat) :
    (c.envAt k g d).load r off n = (k0.envAt k g d).load r off n := by
  unfold Env.load Env.base
  rw [blk_regions hc, blk_regions (c := k0) rfl]
  rfl

/-- A block cut's dirty bytes are `k0`'s. -/
theorem blk_inLim {c : Cut2} (hc : c.rs = blockRs) (g : Nat → BitVec 64) (d : MachineData) :
    InLim (c.envAt k g d) dirtyB = InLim (k0.envAt k g d) dirtyB := by
  funext a
  unfold InLim
  rw [blk_regions hc, blk_regions (c := k0) rfl]

/-- The block cuts' aliases. -/
theorem blk_alias {c : Cut2} (hc : c.rs = blockRs)
    (ha : c.aliases = [(.ptr 6 (-8), 7, 0), (.bin .add .W64 (.var 33) (.var 34), 8, 0)])
    {g : Nat → BitVec 64} (hg : BlkG g) (d : MachineData) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨h22, h35, -⟩ := hg
  intro q hq
  rw [ha] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (c.envAt k g d).base 6 + BitVec.ofInt 64 (-8) = (c.envAt k g d).base 7 + BitVec.ofInt 64 0
    rw [blk_base hc g d (p := (21, 5696)) rfl, blk_base hc g d (p := (22, 8)) rfl, h22,
      show BitVec.ofInt 64 (-8) = -8#64 by decide, BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g 33) (g 34) = (c.envAt k g d).base 8 + BitVec.ofInt 64 0
    rw [add64, blk_base hc g d (p := (35, 192)) rfl, h35, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

/-- The block cuts' bounds. -/
theorem blk_bounds {c : Cut2} (hc : c.rs = blockRs) (hb : c.bounds = alignE) {g : Nat → BitVec 64}
    (hg : BlkG g) (d : MachineData) : ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨-, -, h21, h19, h35⟩ := hg
  have hal : ∀ (r j sz n : Nat), blockRs[r]? = some (j, sz) → (g j).toNat % 2 ^ n = 0 → n ≤ 6 →
      ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (c.envAt k g d)).toNat < 1 :=
    fun r j sz n hr hbn hn => by
      show (BinOp.apply .and .W64 ((c.envAt k g d).base r + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
      rw [blk_base hc g d hr]
      simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
        Nat.and_two_pow_sub_one_eq_mod]
      omega
  intro q hq
  rw [hb] at hq
  simp only [alignE, alignB, alignFact, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hal 6 21 5696 6 rfl h21 le_rfl
  · exact hal 6 21 5696 5 rfl (by omega) (by omega)
  · exact hal 4 19 32 5 rfl h19 (by omega)
  · exact hal 8 35 192 5 rfl h35 (by omega)

/-- **A step of the block**: a walk from `A` with one leaf at `B`, its edge and facts checked. -/
theorem bstep {C : WConf} (hp : Placed ProverX64V3Clmul.Bus.MessageClosure0.code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {Q : (Nat → BitVec 64) → MachineData → Prop} [hW : BlkW C k0.toCut m0 48 Q] {G : ProverAsm.Model.Gkr.Vertical.Group}
    {e : Fin 8 → E} {A B : Cut2} (hAr : A.rs = blockRs) (hBr : B.rs = blockRs)
    (hAd : A.dirty = dirtyB) (hBd : B.dirty = dirtyB)
    (hBa : B.aliases = [(.ptr 6 (-8), 7, 0), (.bin .add .W64 (.var 33) (.var 34), 8, 0)])
    (hBb : B.bounds = alignE)
    (hQ : QKeep k Q) (hload : LoadsOk k Q G e) {F F' : List (Nat × Fact At)} {S S' : Nat → E} {spec : Nat → Nat → Nat → List (TermD (Lf At))}
    {lf : Leaf} {fresh : Nat} (hfresh : 400 ≤ fresh)
    (hw : run ProverX64V3Clmul.Bus.MessageClosure0.code VMessage.jt [B.i] A.i A.S = some [lf])
    (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A B 9 lf.S dirtyB = true)
    (hf : factsOk Rz (σAt lf.S B fresh) F F' spec = true)
    (hacc : ∀ env : Env, FactsHold (arith 8 G e) F env.vars → AccInv F env.vars S →
      (∀ r off q, (arith 8 G e).load r off = some q →
        env.load r off 8 = lwk q.2.1 ((arith 8 G e).val q.1 q.2.2)) →
      AccInv F' (gOf (σAt lf.S B fresh) env) S')
    (hAo : A.ro = k0.ro) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 Out (fun _ _ => False) A (PB Q G e F S) g st) :
    Eventually C.tr (fun st' => ∃ g', (∀ j < 400, g' j = g j) ∧
      At2 k m0 48 Out (fun _ _ => False) B (PB Q G e F' S') g' st') st := by
  obtain ⟨hq, hg, hF, hI⟩ := hA.p
  refine At2.walkWr hp hA (wIn_congr (hAr.trans (show blockRs = k0.rs from rfl)) hAo (hW.wr g st.data hA.fixed hq)) hw ⟨by show Stop.RetOk _ _ lf.stop; rw [hstop]; trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  set σ := σAt lf.S B fresh
  set env := A.envAt k g st.data
  have hlow : ∀ j < 400, gOf σ env j = g j := fun j hj =>
    gOf_none (lookup_none_of_keys (fun q hq => le_trans hfresh (σAt_keys q hq)) hj)
  have hg' : BlkG (gOf σ env) := by
    obtain ⟨a, b, c, d, f⟩ := hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hlow _ (by decide : (22 : Nat) < 400), hlow _ (by decide : (21 : Nat) < 400),
      hlow _ (by decide : (35 : Nat) < 400), hlow _ (by decide : (33 : Nat) < 400),
      hlow _ (by decide : (34 : Nat) < 400), hlow _ (by decide : (19 : Nat) < 400)] <;> assumption
  have hww : writesWithin lf.S dirtyB = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim env dirtyB) :=
    hm.sameOutside_within hA.wf hww
  have hreg : (B.envAt k (gOf σ env) st'.data).regions = env.regions := by
    rw [blk_regions hBr, blk_regions hAr]
    simp only [blockRs, baseRs, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      hlow _ (by decide : (17 : Nat) < 400), hlow _ (by decide : (5 : Nat) < 400),
      hlow _ (by decide : (4 : Nat) < 400), hlow _ (by decide : (18 : Nat) < 400),
      hlow _ (by decide : (19 : Nat) < 400), hlow _ (by decide : (20 : Nat) < 400),
      hlow _ (by decide : (21 : Nat) < 400), hlow _ (by decide : (22 : Nat) < 400),
      hlow _ (by decide : (35 : Nat) < 400)]
  have hl : ∀ r off q, (arith 8 G e).load r off = some q →
      env.load r off 8 = lwk q.2.1 ((arith 8 G e).val q.1 q.2.2) := fun r off q h => by
    rw [blk_load hAr]; exact hload g st.data hq r off q h
  refine .done _ ⟨_, hlow, hA.next hm hpc hok (fresh2_none (by rw [hBr]; decide))
    (blk_alias hBr hBa hg' _) (blk_bounds hBr hBb hg' _) (fun a h => ?_)
    ⟨hQ g _ st.data st'.data hlow (blk_inLim hAr g st.data ▸ hso) hm.df hq, hg',
      factsOk_inv (arith_ok 8 G e) ((factsOk_arith G e σ F F' spec).trans hf) hF hl, hacc env hF hI hl⟩⟩
  rcases h with h | h
  · left
    rw [hAd] at h
    rw [hBd]
    obtain ⟨q, hq', b, sz, hb, h1, h2⟩ := h
    rcases List.mem_append.mp hq' with hq' | hq' <;>
      exact ⟨q, hq', b, sz, by rw [hreg]; exact hb, h1, h2⟩
  · exact h.elim

/-- **A step of the block keeping the accumulators.** -/
theorem bstepK {C : WConf} (hp : Placed ProverX64V3Clmul.Bus.MessageClosure0.code k) {m0 : MachineData}
    {Out : BitVec 64 → Prop} {Q : (Nat → BitVec 64) → MachineData → Prop} [hW : BlkW C k0.toCut m0 48 Q]
    {G : ProverAsm.Model.Gkr.Vertical.Group} {e : Fin 8 → E} {A B : Cut2} (hAr : A.rs = blockRs)
    (hBr : B.rs = blockRs) (hAd : A.dirty = dirtyB) (hBd : B.dirty = dirtyB)
    (hBa : B.aliases = [(.ptr 6 (-8), 7, 0), (.bin .add .W64 (.var 33) (.var 34), 8, 0)])
    (hBb : B.bounds = alignE) (hQ : QKeep k Q) (hload : LoadsOk k Q G e)
    {F F' : List (Nat × Fact At)} {S : Nat → E} {lf : Leaf} {fresh : Nat} (hfresh : 400 ≤ fresh)
    (hw : run ProverX64V3Clmul.Bus.MessageClosure0.code VMessage.jt [B.i] A.i A.S = some [lf])
    (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A B 9 lf.S dirtyB = true)
    (hf : factsOk Rz (σAt lf.S B fresh) F F' (fun _ _ _ => []) = true)
    (hk : accKeep (σAt lf.S B fresh) F F' = true) (hAo : A.ro = k0.ro := by rfl) : BStep C k m0 Out Q G e A B F F' S S :=
  fun _ _ hA => bstep hp hAr hBr hAd hBd hBa hBb hQ hload hfresh hw hstop hok hf
    (fun _ _ hI _ => accInv_keep hI hk) hAo hA

/-- **A step of the block adding `formula`'s products to the accumulators.** -/
theorem bstepN {C : WConf} (hp : Placed ProverX64V3Clmul.Bus.MessageClosure0.code k) {m0 : MachineData}
    {Out : BitVec 64 → Prop} {Q : (Nat → BitVec 64) → MachineData → Prop} [hW : BlkW C k0.toCut m0 48 Q]
    {G : ProverAsm.Model.Gkr.Vertical.Group} {e : Fin 8 → E} {A B : Cut2} (hAr : A.rs = blockRs)
    (hBr : B.rs = blockRs) (hAd : A.dirty = dirtyB) (hBd : B.dirty = dirtyB)
    (hBa : B.aliases = [(.ptr 6 (-8), 7, 0), (.bin .add .W64 (.var 33) (.var 34), 8, 0)])
    (hBb : B.bounds = alignE) (hQ : QKeep k Q) (hload : LoadsOk k Q G e)
    {F F' : List (Nat × Fact At)} {S : Nat → E} {formula : Nat → List (List At × List At)} {lf : Leaf}
    {fresh : Nat} (hfresh : 400 ≤ fresh)
    (hw : run ProverX64V3Clmul.Bus.MessageClosure0.code VMessage.jt [B.i] A.i A.S = some [lf])
    (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A B 9 lf.S dirtyB = true)
    (hf : factsOk Rz (σAt lf.S B fresh) F F' (mulSumSpec Rz formula) = true)
    (hn : accNew (σAt lf.S B fresh) F' = true) (hh : accHas F' = true) (hAo : A.ro = k0.ro := by rfl) :
    BStep C k m0 Out Q G e A B F F' S (fun j => S j + mulSumVal (arith 8 G e) formula j) :=
  fun _ _ hA => bstep hp hAr hBr hAd hBd hBa hBb hQ hload hfresh hw hstop hok hf
    (fun _ hF hI hl => accInv_step (arith_ok 8 G e)
      (by rw [factsOk_arith, mulSumSpec_arith]; exact hf) hF hl hI (accNew_sound hn) (accHas_sound hh)) hAo hA

/-- Two steps of the block. -/
theorem BStep.trans {C : WConf} {m0 : MachineData} {Out : BitVec 64 → Prop} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {G : ProverAsm.Model.Gkr.Vertical.Group} {e : Fin 8 → E} {A B D : Cut2} {F F' F'' : List (Nat × Fact At)}
    {S S' S'' : Nat → E} (h1 : BStep C k m0 Out Q G e A B F F' S S') (h2 : BStep C k m0 Out Q G e B D F' F'' S' S'') :
    BStep C k m0 Out Q G e A D F F'' S S'' := fun g st hA =>
  Eventually.bindR (h1 g st hA) fun _ ⟨g', hl, hB⟩ =>
    Eventually.monoR (h2 g' _ hB) fun _ ⟨g'', hl', hD⟩ =>
      ⟨g'', fun j hj => (hl' j hj).trans (hl j hj), hD⟩

end

end

end ProverAsm.Bus.X64.Products.VMessage
