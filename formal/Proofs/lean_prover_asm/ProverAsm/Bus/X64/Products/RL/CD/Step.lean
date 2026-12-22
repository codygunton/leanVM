module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.RL.CD.Cuts

/-!
# `gkr::prove_products_with`: `RL`'s parts c and d, from cut to cut

The cuts of parts c and d are `cutL`'s (`cut3` with `BIN.wLoop`'s words, `IN_TASK`'s byte shared
region 24 on ghost 41, and the `ProverState`, own region 0, ghost 3), with no other region but a
chunk's slot (own region 1, born). `cd_next` is `pstep` for a leaf of their walks at a cut with no
new region: `Std`, the base ghosts kept, `IN_TASK`'s byte's dirty range (the same region at both
cuts, ghost 41 kept), the ranges `lims` (the local area, its return slot; a chunk's slot only where
the leaf's cut has one), the `ProverState`'s alias and the bounds are discharged here.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN RL

set_option Elab.async false

@[expose] public section

/-- A cut of `RL` with no region past the `ProverState` and no alias, bound or born region of its
own. -/
structure Plain (c : Cut2) : Prop where
  std : Std c
  rs : c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR
  al : c.aliases = (.ptr 8 (-8), 9, 0) :: psA
  bounds : c.bounds = alignB ++ constAl 10
  dirty : c.dirty = [(0, 0, 48), (24, 0, 1)]

theorem cutL_plain {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} :
    Plain (cutL i regs words) :=
  ⟨cut2_std, rfl, rfl, rfl, rfl⟩

theorem Plain.withRet {c : Cut2} (h : Plain c) (n : Nat) : Plain (withRet c n) :=
  ⟨⟨h.std.rs, h.std.labels, h.std.aliases, h.std.bounds, h.std.dirty⟩, h.rs, h.al, h.bounds, h.dirty⟩

/-- The regions of a `Plain` cut's list: 24 `IN_TASK`'s byte, 25 the `ProverState`. -/
theorem rs_24 : (baseRs ++ constRs ++ (taskG, 1) :: psR)[24]? = some (41, 1) := by
  rw [List.getElem?_append_right (by rw [baseRs_constRs_length]), baseRs_constRs_length]; rfl

theorem rs_25 : (baseRs ++ constRs ++ (taskG, 1) :: psR)[25]? = some (3, 288) := by
  rw [List.getElem?_append_right (by rw [baseRs_constRs_length]; omega), baseRs_constRs_length]; rfl

theorem Plain.length {c : Cut2} (h : Plain c) : c.rs.length = 26 := by
  rw [h.rs, List.length_append, baseRs_constRs_length]; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- A `Plain` cut's `ProverState` alias holds under any ghosts. -/
theorem Plain.alias {c : Cut2} (h : Plain c) (g : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ c.aliases.tail, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [h.al] at hq
  simp only [List.tail_cons, psA, List.mem_singleton] at hq
  subst hq
  have e : (c.envAt k g d).regions[25]? = some (g 3, 288) := by
    show (c.regions g)[25]? = _
    rw [Cut.regions_get, h.rs, rs_25]; rfl
  simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, BitVec.ofInt_ofNat]
  exact (BitVec.add_zero _).symm

omit [Host] in
/-- A `Plain` cut has no bound past `cut2`'s seventeen. -/
theorem Plain.bounds_drop {c : Cut2} (h : Plain c) : c.bounds.drop 17 = [] := by
  rw [h.bounds]; simp [alignB, constAl, consts_length]

/-- The ranges `lims` from a `Plain` cut: the stack's, the chunk's slot absent. -/
theorem Plain.lims {c : Cut2} (h : Plain c) (g : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ CD.lims, StackLim q = true ∨
      ∀ x, InLim (c.envAt k g d) [q] x → Hp S σ0 T pool wp sc a m0 g x := by
  intro q hq
  simp only [CD.lims, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inl rfl
  · refine .inr fun x ⟨q, hq, b, sz, hb, _⟩ => ?_
    simp only [List.mem_singleton] at hq
    subst hq
    have : (c.regions g)[26]? = none := by
      rw [Cut.regions_get, List.getElem?_eq_none (by rw [h.length])]; rfl
    exact absurd hb (by show (c.regions g)[26]? ≠ _; rw [this]; simp)

/-- `IN_TASK`'s byte at two `Plain` cuts, ghost 41 kept: the same, and dirty at both. -/
theorem Plain.task_dirty {A B : Cut2} (hA : Plain A) (hB : Plain B) {σ : List (Nat × Sym)}
    (h41 : σ.lookup taskG = none) {g : Nat → BitVec 64} {d d' : MachineData} {x : BitVec 64}
    (hx : InLim (A.envAt k g d) [(24, 0, 1)] x) :
    InLim (B.envAt k (gOf σ (A.envAt k g d)) d') B.dirty x := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hx
  simp only [List.mem_singleton] at hq
  subst hq
  have eA : (A.envAt k g d).regions[24]? = some (g 41, 1) := by
    show (A.regions g)[24]? = _
    rw [Cut.regions_get, hA.rs, rs_24]; rfl
  have e41 : gOf σ (A.envAt k g d) 41 = g 41 := by
    unfold gOf sv; rw [show σ.lookup 41 = none from h41]; rfl
  refine ⟨(24, 0, 1), by rw [hB.dirty]; simp, b, sz, ?_, h1, h2⟩
  rw [eA] at hb
  show (B.regions _)[24]? = _
  rw [Cut.regions_get, hB.rs, rs_24, ← hb]
  show some (gOf σ (A.envAt k g d) 41, 1) = _
  rw [e41]

/-- **A leaf of parts c and d at a `Plain` cut**: `pstep` with the edge's check `hok` and `B`'s own
facts `hQ`. -/
theorem cd_next (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAp : Plain A) (hBp : Plain B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 26 Sy CD.lims = true) (hkeys : KeepsBase σ = true)
    (h41 : σ.lookup taskG = none) (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  pstep hpre hS hAp.std hBp.std hA hm hpc hok hkeys (by
      rw [hAp.dirty]
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · simp only [List.tail_cons, List.mem_singleton] at hq
        subst hq
        exact .inr fun x hx => .inl (hAp.task_dirty hBp h41 hx)
      · exact (hAp.lims g st.data q hq).imp_right fun h x hx => .inr (h x hx))
    (fresh2_none (le_of_eq hBp.length)) (hBp.alias _ _)
    (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq (List.not_mem_nil)) hQ

end

/-! ## The cuts with no region of their own -/

theorem c0_plain : Plain c0 := cutL_plain
theorem h721_plain : Plain h721 := cutL_plain
theorem cf0_plain : Plain cf0 := cutL_plain.withRet _
theorem fr0_plain : Plain fr0 := cutL_plain.withRet _
theorem pm0_plain : Plain pm0 := cutL_plain
theorem cf1_plain : Plain cf1 := cutL_plain.withRet _
theorem fr1_plain : Plain fr1 := cutL_plain.withRet _
theorem pm1_plain : Plain pm1 := cutL_plain
theorem cf2_plain : Plain cf2 := cutL_plain.withRet _
theorem fr2_plain : Plain fr2 := cutL_plain.withRet _
theorem pm2_plain : Plain pm2 := cutL_plain
theorem d0_plain : Plain d0 := cutL_plain.withRet _
theorem chA_plain (k : Nat) : Plain (chA k) := cutL_plain
theorem chG_plain (k : Nat) : Plain (chG k) := cutL_plain
theorem cc0_plain : Plain cc0 := cutL_plain.withRet _
theorem co0_plain : Plain co0 := cutL_plain.withRet _
theorem co1_plain : Plain co1 := cutL_plain.withRet _
theorem co2_plain : Plain co2 := cutL_plain

end

end ProverAsm.Bus.X64.Products.RL.CD
