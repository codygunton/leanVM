module

public import ProverAsm.Bus.X64.VFold.MsState
public import ProverAsm.Bus.X64.VFold.MsWalk
public import ProverAsm.Bus.X64.VFold.Done

/-!
# `vertical::fold`'s task: the folded group stored

`ms_step`: from `ms` (the message with group `g` added, the folded group's words ghosts 200 to 391)
the code streams the group to its output (`msStores`), so the groups below `g + 1` are written,
then goes to the next group (`h`) or, `g + 1` the task's end, to the exit (`x0`), carrying `VX`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto (badd beq64)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- At `ms` beyond `Pms`: the folded group (ghosts 200 to 391), the message with group `g 31` added,
the groups before it written. -/
abbrev Ams (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ ht : (task inputs i).1 < 3,
    groupOf (stG g 200) = Vertical.foldGroup inputs (Vertical.splat r) ⟨_, ht⟩ (g 31).toNat) ∧
  MsgQ (vmsgAt inputs r eq i ((g 31).toNat + 1)) g ∧ VDone inputs r dst i (g 31).toNat d.dmem

end

public section

theorem outStores_get {Sy : SState} (h : outStores Sy = true) {q t : Nat} (hq : q < 192) (ht : t < 8) :
    findWrite 15 (8 * q + t) Sy.mem = some (.var (200 + q), t) := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_range.mpr hq)) t (List.mem_range.mpr ht)
  exact beq_iff_eq.mp this

theorem σNx_none {j : Nat} (h31 : j ≠ 31) (h34 : j ≠ 34) (h35 : j ≠ 35) : σNx.lookup j = none := by
  simp [σNx, List.lookup, beq_false_of_ne h31, beq_false_of_ne h34, beq_false_of_ne h35]

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **The folded group stored**: from `ms`, the next group's head or the exit, with `VX`. -/
theorem ms_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) ms
      (fun g d => Pms S inputs dst i m0 g d ∧ Ams inputs r eq dst i g d) g st) :
    Eventually C.tr (fun st =>
      (∃ g', At2 k m0 48 (Out S m0) (Hv inputs dst i m0) h
        (fun g d => Ph S inputs dst i m0 g d ∧ VX inputs r eq dst i g d) g' st ∧
          (g' 31).toNat = (g 31).toNat + 1) ∨
      ∃ g', At2 k m0 48 (Out S m0) (Hv inputs dst i m0) x0
        (fun g d => Px0 S inputs dst i m0 g d ∧ VX inputs r eq dst i g d) g' st) st := by
  obtain ⟨hP, hgrp, hmsg, hdone⟩ := hA.p
  let env := ms.envAt k g st.data
  have ht := hP.ht
  obtain ⟨jg, hjg⟩ : ∃ jg : Fin 3 × Nat, jg = (⟨(task inputs i).1, ht⟩, (g 31).toNat) := ⟨_, rfl⟩
  have hj : jg ∈ vfoldGroups inputs i := hjg ▸ grp_mem hP.toPh ht hP.nc
  have hg50 : g 50 = (vfoldOut dst jg).1 := by rw [hjg]; exact hP.out
  have e50 : (vfoldOut dst jg).1.toNat = (g 50).toNat := by rw [hg50]
  obtain ⟨hmem, -, hnw, -, -⟩ := out_facts hpre hj
  have hlab := labs_ghosts hA (c := ms) rfl rfl
  have hww : writesWithin wMs.S0 dirtyO = true := by
    have hok := ms_h
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hb15 : env.regions[15]? = some (g 50, 1536) := rfl
  have h31 := hP.lt
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase [(50, 1536)] (by decide) fun p hp => by
      rw [List.mem_singleton.mp hp]
      show ∀ j < 1536, C.Wr (g 50 + BitVec.ofNat 64 j)
      rw [hP.out]
      exact wIn_out (m0 := m0) (S := S) (outs := outs inputs dst i m0)
        (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := vfoldOut dst) (grp_mem hP.toPh hP.ht hP.nc)))) (cuts := cuts) (jt := jumpTargets) wMs ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have hso : SameOutside st.data.dmem st'.data.dmem (InLim env dirtyO) := hm.sameOutside_within hA.wf hww
    have hW : ∀ a, InLim env dirtyO a → W S inputs dst i m0 a := by
      rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
      simp only [dirtyO, dirtyB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact W_dirty hpre hS (c := ms) rfl hA.fixed hP.loc ⟨_, List.mem_cons_self .., b, sz, hb, h1, h2⟩
      · exact W_dirty hpre hS (c := ms) rfl hA.fixed hP.loc
          ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), b, sz, hb, h1, h2⟩
      · rw [hb15] at hb
        cases hb
        refine .inr ⟨_, hmem, (inRange_iff hnw).mpr ?_⟩
        show _ ≤ a.toNat ∧ a.toNat < _ + 1536
        dsimp only at h1 h2
        omega
    have hM' : Mem S inputs dst i m0 st'.data := mem_leaf hP.mem rfl hm hA.wf hww hW
    have hdf : st'.data.df = false := (hm.df).trans hP.df
    let G := gOf σNx env
    have hlow : ∀ j, j ≠ 31 → j ≠ 34 → j ≠ 35 → G j = g j := fun j a b c => gOf_none (σNx_none a b c)
    have hG31 : G 31 = g 31 + BitVec.ofNat 64 1 := badd _ _
    have hG31n : (G 31).toNat = (g 31).toNat + 1 := by
      rw [hG31]; exact toNat_add_ofNat _ _ (by have := (g 32).isLt; omega)
    have hPl : Pl S inputs dst i m0 G st'.data :=
      hP.toPl.keep hM' hdf (fun j _ a b c => hlow j a b c) (hlow 99 (by omega) (by omega) (by omega))
    -- the output written
    have hst : ∀ b : Fin 16, WordsAt st'.data.dmem (g 50 + BitVec.ofNat 64 (96 * b.val)) (stG g 200 b) :=
      fun b => wordsAt_of_writes hm hb15 (o := 96 * b.val) (by omega)
        (sy := fun k j => .var (200 + (12 * b.val + 4 * k.val + j.val))) fun k j t ht' => by
          rw [show 96 * b.val + (32 * k.val + 8 * j.val + t) = 8 * (12 * b.val + 4 * k.val + j.val) + t by omega]
          exact outStores_get msStores (by omega) ht'
    have hnew : BytesAt st'.data.dmem (vfoldOut dst jg).1
        (encG (Vertical.foldGroup inputs (Vertical.splat r) jg.1 jg.2)) := by
      have e : Vertical.foldGroup inputs (Vertical.splat r) jg.1 jg.2 = groupOf (stG g 200) := by
        rw [hjg]; exact (hgrp ht).symm
      rw [← hg50, e]
      exact encG_of_words hst
    have hkeep : ∀ j ∈ vfoldGroups inputs i, j ≠ jg → ∀ x < 1536,
        st'.data.dmem.get? ((vfoldOut dst j).1 + BitVec.ofNat 64 x) =
          st.data.dmem.get? ((vfoldOut dst j).1 + BitVec.ofNat 64 x) := fun j hj' hne x hx =>
      hso _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
        simp only [dirtyO, dirtyB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rw [show env.regions[0]? = some (g 17, 56) from rfl] at hb
          cases hb
          exact out_not_low hpre hS hj' (c := ms) rfl hA.fixed hP.toPl hlab (r2 := 0) (by decide)
            (show env.regions[0]? = some (g 17, 56) from rfl) (by decide) hx ⟨h1, h2⟩
        · rw [show env.regions[8]? = some (g 23, 8768) from rfl] at hb
          cases hb
          exact out_not_low hpre hS hj' (c := ms) rfl hA.fixed hP.toPl hlab (r2 := 8) (by decide)
            (show env.regions[8]? = some (g 23, 8768) from rfl) le_rfl hx ⟨h1, h2⟩
        · rw [hb15] at hb
          cases hb
          have ha := out_pair hpre hj' hj hne
          dsimp only at h1 h2
          rw [out_addr hpre hj' hx] at h1 h2
          unfold Apart at ha
          omega
    have hdone' : VDone inputs r dst i ((g 31).toNat + 1) st'.data.dmem := by
      intro j hj' hn
      by_cases he : j = jg
      · rw [he]
        exact hnew
      · have hlt : j.2 < (g 31).toNat := by
          by_contra hc'
          apply he
          rw [hjg]
          exact Prod.ext (Fin.ext (vfoldGroups_fst hj')) (by dsimp only; omega)
        exact VDone.keep hdone (fun j2 hj2 hl x hx => hkeep j2 hj2
          (fun e => by rw [e, hjg] at hl; exact lt_irrefl _ hl) x hx) j hj' hlt
    have hmsg' : MsgQ (vmsgAt inputs r eq i ((g 31).toNat + 1)) G :=
      hmsg.keep (hlow 33 (by omega) (by omega) (by omega)) fun j _ => hlow (100 + j) (by omega) (by omega) (by omega)
    have hVX : VX inputs r eq dst i G st'.data := ⟨by rw [hG31n]; exact hmsg', by rw [hG31n]; exact hdone'⟩
    have h21 : G 21 = (Kraken.label! ".LCPI400_1").toBitVec :=
      (hlow 21 (by omega) (by omega) (by omega)).trans (g21_of hA rfl rfl)
    have hcov : ∀ (B : Cut2), B.rs.take 10 = baseRs → (∀ q ∈ dirtyB, q ∈ B.dirty) → ∀ a,
        InLim env (ms.dirty ++ dirtyO) a ∨ Hv inputs dst i m0 g a →
        InLim (B.envAt k G st'.data) B.dirty a ∨ Hv inputs dst i m0 G a := by
      intro B hBr hBd a ha
      rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
      · simp only [ms, mk, dirtyO, dirtyB, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        obtain ⟨h0B, -, h8B, -⟩ := regions_base (k := k) hBr G st'.data
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · rw [show env.regions[0]? = some (g 17, 56) from rfl] at hb
          cases hb
          refine .inl ⟨_, hBd _ (List.mem_cons_self ..), g 17, 56, ?_, h1, h2⟩
          rw [h0B, hlow 17 (by omega) (by omega) (by omega)]
        · rw [show env.regions[8]? = some (g 23, 8768) from rfl] at hb
          cases hb
          refine .inl ⟨_, hBd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), g 23, 8768, ?_, h1, h2⟩
          rw [h8B, hlow 23 (by omega) (by omega) (by omega)]
        · rw [show env.regions[0]? = some (g 17, 56) from rfl] at hb
          cases hb
          refine .inl ⟨_, hBd _ (List.mem_cons_self ..), g 17, 56, ?_, h1, h2⟩
          rw [h0B, hlow 17 (by omega) (by omega) (by omega)]
        · rw [show env.regions[8]? = some (g 23, 8768) from rfl] at hb
          cases hb
          refine .inl ⟨_, hBd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), g 23, 8768, ?_, h1, h2⟩
          rw [h8B, hlow 23 (by omega) (by omega) (by omega)]
        · rw [hb15] at hb
          cases hb
          refine .inr ⟨_, hmem, (inRange_iff hnw).mpr ?_⟩
          show _ ≤ a.toNat ∧ a.toNat < _ + 1536
          dsimp only at h1 h2
          omega
      · exact .inr ha
    first
    | -- the exit: `g + 1` the task's end
      have c := hc.1
      change (CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 31) (BitVec.ofNat 64 1)) (g 32)) = true at c
      rw [beq64, beq_iff_eq, badd] at c
      refine .done _ (.inr ⟨G, hA.next (B := x0) hm hpc (σ := σNx) (p := 11) (lim := dirtyO) ms_x0
        (fresh2_none (by decide)) ?_ (alignB_ok hpre (c := x0) rfl hPl.loc h21 st'.data)
        (hcov x0 rfl (by decide)) ⟨⟨hPl, ?_⟩, hVX⟩⟩)
      · intro q hq
        simp only [x0, mkX, List.mem_singleton] at hq
        subst hq
        exact alias_ret (c := x0) rfl hPl.ret st'.data
      · show (G 31).toNat = (G 32).toNat
        rw [hG31, c, hlow 32 (by omega) (by omega) (by omega)]
    | -- the next group
      have c := hc.1
      change (CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 31) (BitVec.ofNat 64 1)) (g 32)) = false at c
      rw [beq64, beq_eq_false_iff_ne, badd] at c
      have hne : (g 31).toNat + 1 ≠ (g 32).toNat := fun e => c (by
        apply BitVec.eq_of_toNat_eq; rw [← hG31, hG31n, e])
      have hG32 := hlow 32 (by omega) (by omega) (by omega)
      have hG34 : G 34 = BitVec.ofNat 64 3072 + g 34 := badd _ _
      have hG35 : G 35 = BitVec.ofNat 64 3072 + g 35 := badd _ _
      refine .done _ (.inl ⟨G, hA.next (B := h) hm hpc (σ := σNx) (p := 15) (lim := dirtyO) ms_h
        (fresh2_none (by decide)) ?_ ?_ (hcov h rfl (by decide))
        ⟨⟨hPl, by show _ ≤ (G 31).toNat; rw [hG31n]; have := hP.first; omega,
          by show (G 31).toNat < (G 32).toNat; rw [hG31n, hG32]; omega,
          by show G 34 = BitVec.ofNat 64 (3072 * (G 31).toNat + 1360)
             rw [hG34, hG31n, hP.r34, ← BitVec.ofNat_add,
               show 3072 + (3072 * (g 31).toNat + 1360) = 3072 * ((g 31).toNat + 1) + 1360 by ring],
          by show G 35 = BitVec.ofNat 64 (3072 * (G 31).toNat + 2896)
             rw [hG35, hG31n, hP.r35, ← BitVec.ofNat_add,
               show 3072 + (3072 * (g 31).toNat + 2896) = 3072 * ((g 31).toNat + 1) + 2896 by ring]⟩, hVX⟩, hG31n⟩)
      · intro q hq
        simp only [h, mk, List.mem_singleton] at hq
        subst hq
        exact alias_ret (c := h) rfl hPl.ret st'.data
      · exact bounds_loop hpre (c := h) (k := k) (G := G) (d := st'.data) rfl rfl hPl.loc h21
          (by rw [Env.base_eq (show (h.envAt k G st'.data).regions[11]? = some (G 26, 192) from rfl)]
              exact hPl.chal)
          (by rw [hPl.t]; exact ht)

end

end

end ProverAsm.Bus.X64.VFold
