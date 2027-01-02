module

public import ProverAsm.Bus.X64.Products.Closure.KitAbs
public import ProverAsm.Bus.X64.Products.Closure.KitAcc
public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Bus.X64.Products.Closure.KitWrites

/-!
# The closures' kit: a straight block of field arithmetic, walk by walk

A closure's block of field arithmetic (`add_message`, a fold) runs between cuts that share their
regions, dirty ranges, aliases and bounds (`BlkCtx`), and whose ghosts below `low` are the same at
each. A cut's facts (`PBk`): the rest of the task's `Q`, which the block keeps; the ghosts'
relations `Gh`, from which the aliases and the bounds follow; the ghosts' facts (`FactsHold`); the
accumulators (`AccInv`).

`bstepG`: a walk with one leaf at the next cut, its edge and facts checked (over `Rc`, an arithmetic
whose checks are `R`'s), keeps `PBk`, the accumulators the same (`accKeep`, `bstepKG`) or increased
by `formula`'s products (`accNew`, `accHas`, `bstepNG`). `BStepG.trans` chains the steps.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Runtime.X64

@[expose] public section

/-- A block's frame at the placement `k`: the regions `rs`, dirty ranges `dirty`, aliases `al` and
bounds `bd` of each of its cuts, the ghosts below `low` the same at each, their relations `Gh`,
and a cut `c0` with the regions `rs` whose environment the block's loads are stated in. -/
structure BlkCtx [Host] (k : Nat) where
  rs : List (Nat × Nat)
  dirty : List (Nat × Nat × Nat)
  al : List (Sym × Nat × Int)
  bd : List (Sym × Nat)
  low : Nat
  Gh : (Nat → BitVec 64) → Prop
  c0 : Cut2
  c0_rs : c0.rs = rs
  rs_low : ∀ q ∈ rs, q.1 < low
  gh_keep : ∀ g g' : Nat → BitVec 64, (∀ j < low, g' j = g j) → Gh g → Gh g'
  al_ok : ∀ c : Cut2, c.rs = rs → c.aliases = al → ∀ g d, Gh g →
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2
  bd_ok : ∀ c : Cut2, c.rs = rs → c.bounds = bd → ∀ g d, Gh g →
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2

variable {α : Type} [DecidableEq α]

/-- A block cut's facts: `Q`, `Gh`, the ghosts' facts `F` over the arithmetic `R`, the
accumulators' sums `S`. -/
def PBk (Q : (Nat → BitVec 64) → MachineData → Prop) (Gh : (Nat → BitVec 64) → Prop) (R : Arith α)
    (F : List (Nat × Fact α)) (S : Nat → E) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  Q g d ∧ Gh g ∧ FactsHold R F g ∧ AccInv F g S

/-- The accumulators' ghosts the same at `F'` as at `F`, and not given by `σ`. -/
def accKeep (σ : List (Nat × Sym)) (F F' : List (Nat × Fact α)) : Bool :=
  (List.range 4).all fun k => (List.range 3).all fun c => (List.range 4).all fun w =>
    ghostOf F' (.acc k c w) == ghostOf F (.acc k c w) && match ghostOf F' (.acc k c w) with
      | some j => (σ.lookup j).isNone
      | none => false

/-- Every accumulator word of `F'` given by `σ`. -/
def accNew (σ : List (Nat × Sym)) (F' : List (Nat × Fact α)) : Bool :=
  F'.all fun q => match q.2 with
    | .acc _ _ _ => (σ.lookup q.1).isSome
    | _ => true

/-- Every accumulator word has a ghost at `F'`. -/
def accHas (F' : List (Nat × Fact α)) : Bool :=
  (List.range 4).all fun k => (List.range 3).all fun c => (List.range 4).all fun w =>
    (ghostOf F' (.acc k c w)).isSome

/-- `Q` survives a step of the block: the ghosts below `low` kept, the memory outside the dirty
ranges and the direction flag the same. -/
def QKeepG [Host] {k : Nat} (C : BlkCtx k) (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g g' d d', (∀ j < C.low, g' j = g j) → SameOutside d.dmem d'.dmem (InLim (C.c0.envAt k g d) C.dirty) →
    d'.df = d.df → Q g d → Q g' d'

/-- Under `Q`, the block's loads are `R`'s values. -/
def LoadsOkG [Host] {k : Nat} (C : BlkCtx k) (Q : (Nat → BitVec 64) → MachineData → Prop) (R : Arith α) :
    Prop :=
  ∀ g d, Q g d → ∀ r off q, R.load r off = some q → (C.c0.envAt k g d).load r off 8 = lwk q.2.1 (R.val q.1 q.2.2)

/-- A step of the block, from `A` to `B` with the accumulators' sums `S` to `S'`. -/
def BStepG [Host] (W : WConf) {k : Nat} (C : BlkCtx k) (m0 : MachineData) (fsz : Nat) (Out : BitVec 64 → Prop)
    (H : (Nat → BitVec 64) → BitVec 64 → Prop) (Q : (Nat → BitVec 64) → MachineData → Prop) (R : Arith α)
    (A B : Cut2) (F F' : List (Nat × Fact α)) (S S' : Nat → E) : Prop :=
  ∀ g st, At2 k m0 fsz Out H A (PBk Q C.Gh R F S) g st →
    Eventually W.tr (fun st' => ∃ g', (∀ j < C.low, g' j = g j) ∧
      At2 k m0 fsz Out H B (PBk Q C.Gh R F' S') g' st') st

end

public section

variable {α : Type} [DecidableEq α]

/-- **The accumulators kept.** -/
theorem accInv_keep [Kraken.Labels] {σ : List (Nat × Sym)} {F F' : List (Nat × Fact α)} {env : Env}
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

omit [DecidableEq α] in
theorem accNew_sound {σ : List (Nat × Sym)} {F' : List (Nat × Fact α)} (h : accNew σ F' = true) :
    ∀ q ∈ F', ∀ k c w, q.2 = .acc k c w → (σ.lookup q.1).isSome := by
  intro q hq k c w he
  have := List.all_eq_true.mp h q hq
  rw [he] at this
  exact this

theorem accHas_sound {F' : List (Nat × Fact α)} (h : accHas F' = true) :
    ∀ k < 4, ∀ c < 3, ∀ w < 4, (ghostOf F' (.acc k c w)).isSome := by
  simp only [accHas, List.all_eq_true, List.mem_range] at h
  exact h

section
variable [Host] {W : WConf} {k : Nat} (C : BlkCtx k)

/-- A block cut's regions. -/
theorem BlkCtx.regions {c : Cut2} (hc : c.rs = C.rs) (g : Nat → BitVec 64) (d : MachineData) :
    (c.envAt k g d).regions = C.rs.map fun p => (g p.1, p.2) := by
  show c.regions g = _
  unfold Cut.regions
  rw [hc]

/-- A block cut's loads are `c0`'s. -/
theorem BlkCtx.load {c : Cut2} (hc : c.rs = C.rs) (g : Nat → BitVec 64) (d : MachineData) (r off n : Nat) :
    (c.envAt k g d).load r off n = (C.c0.envAt k g d).load r off n := by
  unfold Env.load Env.base
  rw [C.regions hc, C.regions C.c0_rs]
  rfl

/-- A block cut's dirty bytes are `c0`'s. -/
theorem BlkCtx.inLim {c : Cut2} (hc : c.rs = C.rs) (g : Nat → BitVec 64) (d : MachineData) :
    InLim (c.envAt k g d) C.dirty = InLim (C.c0.envAt k g d) C.dirty := by
  funext a
  unfold InLim
  rw [C.regions hc, C.regions C.c0_rs]

/-- **A step of the block**: a walk from `A` with one leaf at `B`, its edge and facts checked. -/
theorem bstepG {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {m0 : MachineData}
    {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hH : ∀ g g' a, (∀ j < C.low, g' j = g j) → H g a → H g' a)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {R Rc : Arith α} (hR : R.Ok)
    (hRc : ∀ σ F F' spec, factsOk R σ F F' spec = factsOk Rc σ F F' spec)
    {A' B : Cut2} (hAr : A'.rs = C.rs) (hBr : B.rs = C.rs) (hAd : A'.dirty = C.dirty) (hBd : B.dirty = C.dirty)
    (hBa : B.aliases = C.al) (hBb : B.bounds = C.bd)
    (hQ : QKeepG C Q) (hload : LoadsOkG C Q R) {F F' : List (Nat × Fact α)} {S S' : Nat → E}
    {spec : Nat → Nat → Nat → List (TermD (Lf α))} {lf : Leaf} {fresh : Nat} (hfresh : C.low ≤ fresh)
    (hw : run code jt [B.i] A'.i A'.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A' B C.rs.length lf.S C.dirty = true)
    (hf : factsOk Rc (σAt lf.S B fresh) F F' spec = true)
    (hacc : ∀ env : Env, FactsHold R F env.vars → AccInv F env.vars S →
      (∀ r off q, R.load r off = some q → env.load r off 8 = lwk q.2.1 (R.val q.1 q.2.2)) →
      AccInv F' (gOf (σAt lf.S B fresh) env) S')
    (hW : BlkW W C.c0.toCut m0 fsz Q) (hAo : A'.ro = C.c0.ro) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A' (PBk Q C.Gh R F S) g st) :
    Eventually W.tr (fun st' => ∃ g', (∀ j < C.low, g' j = g j) ∧
      At2 k m0 fsz Out H B (PBk Q C.Gh R F' S') g' st') st := by
  obtain ⟨hq, hg, hF, hI⟩ := hA.p
  refine At2.walkWr hp hA (wIn_congr (hAr.trans C.c0_rs.symm) hAo (hW.wr g st.data hA.fixed hq)) hw ⟨by show Stop.RetOk _ _ lf.stop; rw [hstop]; trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  rw [hstop] at hpc
  have hlow : ∀ j < C.low, gOf (σAt lf.S B fresh) (A'.envAt k g st.data) j = g j := fun j hj =>
    gOf_none (lookup_none_of_keys (fun q hq => Nat.le_trans hfresh (σAt_keys q hq)) hj)
  have hg' : C.Gh (gOf (σAt lf.S B fresh) (A'.envAt k g st.data)) := C.gh_keep g _ hlow hg
  have hww : writesWithin lf.S C.dirty = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim (A'.envAt k g st.data) C.dirty) :=
    hm.sameOutside_within hA.wf hww
  have hreg : (B.envAt k (gOf (σAt lf.S B fresh) (A'.envAt k g st.data)) st'.data).regions = (A'.envAt k g st.data).regions := by
    rw [C.regions hBr, C.regions hAr]
    exact List.map_congr_left fun p hp => by rw [hlow p.1 (C.rs_low p hp)]
  have hl : ∀ r off q, R.load r off = some q →
      (A'.envAt k g st.data).load r off 8 = lwk q.2.1 (R.val q.1 q.2.2) := fun r off q h => by
    rw [C.load hAr]; exact hload g st.data hq r off q h
  refine .done _ ⟨_, hlow, hA.next hm hpc hok (fresh2_none (Nat.le_of_eq (by rw [hBr])))
    (C.al_ok B hBr hBa _ _ hg') (C.bd_ok B hBr hBb _ _ hg') (fun a h => ?_)
    ⟨hQ g _ st.data st'.data hlow (C.inLim hAr g st.data ▸ hso) hm.df hq, hg',
      factsOk_inv hR ((hRc _ _ _ _).trans hf) hF hl, hacc _ hF hI hl⟩⟩
  rcases h with h | h
  · left
    rw [hAd] at h
    rw [hBd]
    obtain ⟨q, hq', b, sz, hb, h1, h2⟩ := h
    rcases List.mem_append.mp hq' with hq' | hq' <;>
      exact ⟨q, hq', b, sz, by rw [hreg]; exact hb, h1, h2⟩
  · exact .inr (hH g _ a hlow h)

/-- **A step of the block keeping the accumulators.** -/
theorem bstepKG {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {m0 : MachineData}
    {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hH : ∀ g g' a, (∀ j < C.low, g' j = g j) → H g a → H g' a)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {R Rc : Arith α} (hR : R.Ok)
    (hRc : ∀ σ F F' spec, factsOk R σ F F' spec = factsOk Rc σ F F' spec)
    {A' B : Cut2} (hAr : A'.rs = C.rs) (hBr : B.rs = C.rs) (hAd : A'.dirty = C.dirty) (hBd : B.dirty = C.dirty)
    (hBa : B.aliases = C.al) (hBb : B.bounds = C.bd)
    (hQ : QKeepG C Q) (hload : LoadsOkG C Q R) {F F' : List (Nat × Fact α)} {S : Nat → E}
    {lf : Leaf} {fresh : Nat} (hfresh : C.low ≤ fresh)
    (hw : run code jt [B.i] A'.i A'.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A' B C.rs.length lf.S C.dirty = true)
    (hf : factsOk Rc (σAt lf.S B fresh) F F' (fun _ _ _ => []) = true)
    (hk : accKeep (σAt lf.S B fresh) F F' = true) (hW : BlkW W C.c0.toCut m0 fsz Q) (hAo : A'.ro = C.c0.ro) :
    BStepG W C m0 fsz Out H Q R A' B F F' S S :=
  fun _ _ hA => bstepG C hp hH hR hRc hAr hBr hAd hBd hBa hBb hQ hload hfresh hw hstop hok hf
    (fun _ _ hI _ => accInv_keep hI hk) hW hAo hA

/-- **A step of the block adding `formula`'s products to the accumulators.** -/
theorem bstepNG {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {m0 : MachineData}
    {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hH : ∀ g g' a, (∀ j < C.low, g' j = g j) → H g a → H g' a)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {R Rc : Arith α} (hR : R.Ok)
    (hRc : ∀ σ F F' spec, factsOk R σ F F' spec = factsOk Rc σ F F' spec)
    {formula : Nat → List (List α × List α)} (hS : mulSumSpec R formula = mulSumSpec Rc formula)
    {A' B : Cut2} (hAr : A'.rs = C.rs) (hBr : B.rs = C.rs) (hAd : A'.dirty = C.dirty) (hBd : B.dirty = C.dirty)
    (hBa : B.aliases = C.al) (hBb : B.bounds = C.bd)
    (hQ : QKeepG C Q) (hload : LoadsOkG C Q R) {F F' : List (Nat × Fact α)} {S : Nat → E}
    {lf : Leaf} {fresh : Nat} (hfresh : C.low ≤ fresh)
    (hw : run code jt [B.i] A'.i A'.S = some [lf]) (hstop : lf.stop = .at B.i)
    (hok : edgeOk2 (σAt lf.S B fresh) A' B C.rs.length lf.S C.dirty = true)
    (hf : factsOk Rc (σAt lf.S B fresh) F F' (mulSumSpec Rc formula) = true)
    (hn : accNew (σAt lf.S B fresh) F' = true) (hh : accHas F' = true) (hW : BlkW W C.c0.toCut m0 fsz Q) (hAo : A'.ro = C.c0.ro) :
    BStepG W C m0 fsz Out H Q R A' B F F' S (fun j => S j + mulSumVal R formula j) :=
  fun _ _ hA => bstepG C hp hH hR hRc hAr hBr hAd hBd hBa hBb hQ hload hfresh hw hstop hok hf
    (fun _ hF hI hl => accInv_step hR (by rw [hRc, hS]; exact hf) hF hl hI (accNew_sound hn)
      (accHas_sound hh)) hW hAo hA

end

variable [Host] {k : Nat} in
/-- Two steps of the block. -/
theorem BStepG.trans {W : WConf} {C : BlkCtx k} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {Q : (Nat → BitVec 64) → MachineData → Prop} {R : Arith α}
    {A' B D : Cut2} {F F' F'' : List (Nat × Fact α)} {S S' S'' : Nat → E}
    (h1 : BStepG W C m0 fsz Out H Q R A' B F F' S S') (h2 : BStepG W C m0 fsz Out H Q R B D F' F'' S' S'') :
    BStepG W C m0 fsz Out H Q R A' D F F'' S S'' := fun g st hA =>
  Eventually.bindR (h1 g st hA) fun _ ⟨g', hl, hB⟩ =>
    Eventually.monoR (h2 g' _ hB) fun _ ⟨g'', hl', hC⟩ =>
      ⟨g'', fun j hj => (hl' j hj).trans (hl j hj), hC⟩

end

end ProverAsm.Bus.X64.Products.Closure
