module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CSt

/-!
# `Program::new`'s collect: the end

Every entry moved, the front's path is freed from its leaf (`z`) to the root: each node below the
root (`zl`, its parent non-null) then the root (`zc`, its parent null), leaving the `Vec` of the map's
entries (`zf0`). An empty map's tree reaches `z` by the root's descent (`zd`, `zx`). Then `zf0` is
`zf`, and its leaf reaches `srt`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.frontEdge
  BTree.path BTree.stepAt BTree.freedTo BTree.Split BTree.Step BTree.Step.blk BTree.NodeD)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 gOf_some gOf_none gOf_ptr sb_not
  envAt_vars and7_toNat add_eq)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run} {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem}

/-! ## The front's path freed -/

/-- **The path's node** `j`: below the root its `free` (`zl`), at the root the root's (`zc`). -/
theorem z_step (hr : r.Ok rt S) (hS : fsz ≤ S) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S z (PZ rt r cj t hh D j) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S zl (PZl rt r cj t hh D j) g' st') ∨
      (∃ g', r.At S zc (PZc rt r cj t hh D j) g' st')) st := by
  obtain ⟨live, hcs, hj, h75, h106⟩ := hA.p
  have h11 : (z.regions g)[11]? = some ((BTree.stepAt progGeom t t.count j).addr, 368) := by
    rw [← h75, Cut.regions_get]; rfl
  have hpl := p_parent hcs (jf := j) rfl le_rfl hj (kk := r.k) h11
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wZ ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the root
    simp only [CondsOk, AllOf, c_zero, Sym.eval] at hc
    have h0 := of_decide_eq_true hc.1
    have hroot : ¬j + 1 < (BTree.path progGeom t t.count).length := fun h1 =>
      (hpl.1 h1).2 (BitVec.eq_of_toNat_eq (by rw [← (hpl.1 h1).1]; exact h0))
    refine .done _ (.inr ⟨_, next_c (B := zc) (σ := [(89, .ptr 11 0)]) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_z_zc (keys_none (by decide)) (l1 := z.dirty ++ []) (l2 := [])
      (List.append_nil _).symm cov_z_zc rfl (cs_rt hcs) (fresh_none11 rfl)
      (fun q hq hql => absurd hql (by have : zc.rs.length = 11 := rfl; omega))
      (fun _ _ _ _ _ _ hq _ _ hb => (regions_none11 rfl hq hb).elim) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨live, cs_none hr hS hA rfl hcs hm ww_z0 fun j hj => gOf_none (vg_none (by decide) j hj),
        by omega, gOf_ptr rfl h11, by rw [gOf_none rfl, gOf_none rfl, envAt_vars, envAt_vars]; exact h106⟩⟩)
  · -- below the root
    simp only [CondsOk, AllOf, c_zero, Sym.eval] at hc
    have h0 := of_decide_eq_false hc.1
    have hj1 : j + 1 < (BTree.path progGeom t t.count).length := by
      by_contra h1
      exact h0 (by show ((z.envAt r.k g st.data).load 11 0 8).toNat = 0; rw [hpl.2 h1]; rfl)
    have g88 : gOf σZl (z.envAt r.k g st.data) 88 = (BTree.stepAt progGeom t t.count (j + 1)).addr := by
      rw [gOf_some rfl]; exact (hpl.1 hj1).1
    have hL1 := p_live hcs (j := j) rfl (by omega) hj1
    have hreg := one_reg (B := zl) rfl rfl (g' := gOf σZl (z.envAt r.k g st.data)) (cs_nb hcs hL1)
      (by decide) (by simp only [BTree.Step.blk]; exact p_size hj1) g88
    refine .done _ (.inl ⟨_, next_c (B := zl) (σ := σZl) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_z_zl (keys_none (by decide)) (l1 := z.dirty ++ []) (l2 := [])
      (List.append_nil _).symm cov_z_zl rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨live, cs_none hr hS hA rfl hcs hm ww_z1 fun j hj => gOf_none (vg_none (by decide) j hj),
        hj1, gOf_ptr rfl h11, g88, by rw [gOf_none rfl, gOf_none rfl, envAt_vars, envAt_vars]; exact h106⟩⟩)

/-- **A path's node's `free`** below the root. -/
theorem zl_step (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S zl (PZl rt r cj t hh D j) g st) :
    Eventually (step1 Host.exe) (fun st' => r.At S za (PZa rt r cj t hh D j) g st') st := by
  obtain ⟨live, hcs, hj1, h89, h88, h106⟩ := hA.p
  have hj0 : j < (BTree.path progGeom t t.count).length := by omega
  have hL0 := p_live hcs (j := j) rfl le_rfl hj0
  have hL1 := p_live hcs (j := j) rfl (by omega) hj1
  have hyx : (BTree.stepAt progGeom t t.count (j + 1)).blk ≠ (BTree.stepAt progGeom t t.count j).blk :=
    fun he => p_fresh hcs (j := j + 1) le_rfl hj1 (by rw [freed_succ hj0, he]; simp)
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wZl ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine free_call hfree hSc hr hA (by decide +kernel) hm hpc ww_zl rsp_zl rdi_zl (cs_rt hcs)
    (cs_nb hcs hL0) h89 (fun q b n hq hb => ?_) rfl e_zl_za cov_zl_za rfl rfl
    (fun _ _ => fresh2_none (by decide)) fun d2 hrt2 hag hk2 => ?_
  · obtain ⟨hi, rfl, rfl⟩ := reg_of (B := zl) (L := [(88, 368)]) rfl hq hb
    have hq11 : q = 11 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hq11
    exact ⟨_, cs_nb hcs hL1, hyx, 0, by simpa [BTree.Step.blk] using p_size hj1,
      by simpa [BTree.Step.blk] using h88⟩
  · refine ⟨live.erase (BTree.stepAt progGeom t t.count j).blk,
      cs_free hcs ((hcs.2.2.2.2.2.1 _).mpr hL0) (fun b => ?_) hrt2 hag, hj1, h88, h106⟩
    rw [freed_succ hj0]
    simp only [BTree.Live, List.mem_append, List.mem_singleton, not_or]
    tauto

/-- **After a path's node's `free`**: the parent, below the root or the root. -/
theorem za_step (hr : r.Ok rt S) (hS : fsz ≤ S) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S za (PZa rt r cj t hh D j) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S zl (PZl rt r cj t hh D (j + 1)) g' st') ∨
      (∃ g', r.At S zc (PZc rt r cj t hh D (j + 1)) g' st')) st := by
  obtain ⟨live, hcs, hj1, h88, h106⟩ := hA.p
  have h11 : (za.regions g)[11]? = some ((BTree.stepAt progGeom t t.count (j + 1)).addr, 368) := by
    rw [← h88, Cut.regions_get]; rfl
  have hpl := p_parent hcs (jf := j + 1) rfl le_rfl hj1 (kk := r.k) h11
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wZa ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below the root
    simp only [CondsOk, AllOf, sb_not, c_zero, Sym.eval] at hc
    have h0 := of_decide_eq_false (bnt hc.1)
    have hj2 : j + 1 + 1 < (BTree.path progGeom t t.count).length := by
      by_contra h1
      exact h0 (by show ((za.envAt r.k g st.data).load 11 0 8).toNat = 0; rw [hpl.2 h1]; rfl)
    have g88 : gOf σZl (za.envAt r.k g st.data) 88 =
        (BTree.stepAt progGeom t t.count (j + 1 + 1)).addr := by
      rw [gOf_some rfl]; exact (hpl.1 hj2).1
    have hL1 := p_live hcs (j := j + 1) rfl (by omega) hj2
    have hreg := one_reg (B := zl) rfl rfl (g' := gOf σZl (za.envAt r.k g st.data)) (cs_nb hcs hL1)
      (by decide) (by simp only [BTree.Step.blk]; exact p_size hj2) g88
    refine .done _ (.inl ⟨_, next_c (B := zl) (σ := σZl) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_za_zl (keys_none (by decide)) (l1 := za.dirty ++ []) (l2 := [])
      (List.append_nil _).symm cov_za_zl rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨live, cs_none hr hS hA rfl hcs hm ww_za0 fun j hj => gOf_none (vg_none (by decide) j hj),
        hj2, gOf_ptr rfl h11, g88, by rw [gOf_none rfl, gOf_none rfl, envAt_vars, envAt_vars]; exact h106⟩⟩)
  · -- the root
    simp only [CondsOk, AllOf, sb_not, c_zero, Sym.eval] at hc
    have h0 := of_decide_eq_true (bnf hc.1)
    have hroot : ¬j + 1 + 1 < (BTree.path progGeom t t.count).length := fun h1 =>
      (hpl.1 h1).2 (BitVec.eq_of_toNat_eq (by rw [← (hpl.1 h1).1]; exact h0))
    refine .done _ (.inr ⟨_, next_c (B := zc) (σ := [(89, .ptr 11 0)]) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_za_zc (keys_none (by decide)) (l1 := za.dirty ++ []) (l2 := [])
      (List.append_nil _).symm cov_za_zc rfl (cs_rt hcs) (fresh_none11 rfl)
      (fun q hq hql => absurd hql (by have : zc.rs.length = 11 := rfl; omega))
      (fun _ _ _ _ _ _ hq _ _ hb => (regions_none11 rfl hq hb).elim) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨live, cs_none hr hS hA rfl hcs hm ww_za1 fun j hj => gOf_none (vg_none (by decide) j hj),
        by omega, gOf_ptr rfl h11, by rw [gOf_none rfl, gOf_none rfl, envAt_vars, envAt_vars]; exact h106⟩⟩)

/-- **The `Vec` of the map's entries**, every node freed. -/
theorem vecG_of_cs {live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hcs : CS rt r cj t hh D t.count (BTree.freedTo progGeom t t.count
      (BTree.path progGeom t t.count).length) live g d) :
    VecG rt r cj t.entries g d := by
  obtain ⟨hp, hsh, h77, hL, hk', hlive, hagD, he, hmv, hnw, hnd, hh64⟩ := hcs
  have hnil : live = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun b hb => ?_
    obtain ⟨h1, h2⟩ := (hlive b).mp hb
    have hp' := ProverAsm.Bus.X64.BTree.rest_end t hh t.count none
      (frontAt_all (shapeAt_of_pshape t hh none hsh) t.count le_rfl) le_rfl
    apply h2
    have := hp'.subset h1
    rw [ProverAsm.Bus.X64.BTree.pathBlocks_eq] at this
    unfold BTree.freedTo
    rwa [List.take_length]
  subst hnil
  have hlen := entries_length t
  rw [List.take_of_length_le (by omega)] at he
  refine ⟨?_, he, by rw [hlen]; exact h77, by omega, by rw [hlen]; exact hmv, by rw [hlen]; exact hnw⟩
  have : collNb [] t t.count (g 73) = t.entries.flatMap valBlock ++
      vecBlock 32 t.entries.length (g 73).toNat := by rw [collNb, hlen, List.nil_append]
  rw [← this]; exact hp

/-- **The root's `free`**: the map freed, the `Vec` of its entries. -/
theorem zc_step (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S zc (PZc rt r cj t hh D j) g st) :
    Eventually (step1 Host.exe) (fun st' => r.At S zf0 (PZf0 rt r cj) g st') st := by
  obtain ⟨live, hcs, hj1, h89, h106⟩ := hA.p
  have hj0 : j < (BTree.path progGeom t t.count).length := by omega
  have hL0 := p_live hcs (j := j) rfl le_rfl hj0
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wZc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine free_call hfree hSc hr hA (by decide +kernel) hm hpc ww_zc rsp_zc rdi_zc (cs_rt hcs)
    (cs_nb hcs hL0) h89 (fun q b n hq hb => (regions_none11 rfl hq hb).elim) rfl e_zc_zf cov_zc_zf rfl rfl
    (fun _ _ => fresh2_none (by decide)) fun d2 hrt2 hag hk2 => ?_
  refine ⟨⟨_, vecG_of_cs (t := t) (hh := hh) (D := D) (live := live.erase (BTree.stepAt progGeom t t.count j).blk) ?_⟩, h106⟩
  rw [← hj1]
  refine cs_free hcs ((hcs.2.2.2.2.2.1 _).mpr hL0) (fun b => ?_) hrt2 hag
  rw [freed_succ hj0]
  simp only [BTree.Live, List.mem_append, List.mem_singleton, not_or]
  tauto

/-- **From a path's node's `free`, the map freed.** -/
theorem zl_run (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) :
    ∀ m j g st, (BTree.path progGeom t t.count).length - j = m →
      r.At S zl (PZl rt r cj t hh D j) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S zf0 (PZf0 rt r cj) g' st') st := by
  have hS : fsz ≤ S := by omega
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j g st hm hA
    have hj1 := hA.p.choose_spec.2.1
    refine Eventually.bind (zl_step hfree hSc hr hA) fun st1 hA1 => ?_
    refine Eventually.bind (za_step hr hS hA1) fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2⟩ | ⟨g2, hA2⟩
    · exact ih _ (by omega) (j + 1) g2 st2 rfl hA2
    · exact Eventually.mono (zc_step hfree hSc hr hA2) fun st3 h => ⟨_, h⟩

/-- **From the path's leaf, the map freed.** -/
theorem z_run (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S z (PZ rt r cj t hh D 0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S zf0 (PZf0 rt r cj) g' st') st := by
  have hS : fsz ≤ S := by omega
  refine Eventually.bind (z_step hr hS hA) fun st1 h1 => ?_
  rcases h1 with ⟨g1, hA1⟩ | ⟨g1, hA1⟩
  · exact zl_run hfree hSc hr _ 0 g1 st1 rfl hA1
  · exact Eventually.mono (zc_step hfree hSc hr hA1) fun st3 h => ⟨_, h⟩

/-! ## An empty map's descent -/

/-- `PZ` from the descent's leaf, the map without entries. -/
theorem pZ_of {live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hcs : CS rt r cj t hh D 0 [] live g d) (hc0 : t.count = 0)
    (hND : BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t 0) [] (BTree.frontEdge t 0) 0
      (g 75)) (h106 : g 106 = g 77) : PZ rt r cj t hh D 0 g d := by
  obtain ⟨h1, -⟩ := ProverAsm.Bus.X64.BTree.nodeD_zero hND
  have hF := cs_front hcs
  obtain ⟨h0, ha0, -, -⟩ := step0 hF
  refine ⟨live, by rw [hc0, freedTo0]; exact hcs, by rw [hc0]; exact h0, by rw [hc0, ha0, h1], h106⟩

/-- **The empty map's descent, a step at a time.** -/
theorem zd_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S zd (PZd rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S zd (PZd rt r cj) g' st' ∧
      (g' 82).toNat - (g' 83).toNat < (g 82).toNat - (g 83).toNat) ∨
      (∃ g' t hh D, r.At S z (PZ rt r cj t hh D 0) g' st') ∨
      (∃ g', r.At S (zx 0) (PZx rt r cj 0) g' st')) st := by
  obtain ⟨t, hh, D, live, hcs, hc0, h70, hlt, h82, hND, h106⟩ := hA.p
  have hle : (g 82).toNat ≤ hh := by rw [h82]; exact Nat.mod_le _ _
  have hrr : hh - (g 83).toNat = (hh - (g 83).toNat - 1) + 1 := by omega
  rw [hrr] at hND
  have h83 : (g 83).toNat + 1 < 2 ^ 64 := by have := (g 82).isLt; omega
  have hsucc := c_succ (env := zd.envAt r.k g st.data) 82 83 h83
  simp only [envAt_vars] at hsucc
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wZd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · simp only [CondsOk, AllOf, sb_not, hsucc] at hc
    have hne : (g 82).toNat ≠ (g 83).toNat + 1 := fun he => by simp [he] at hc
    have e83 : (gOf [(83, inc (.var 83)), (75, e368 11)] (zd.envAt r.k g st.data) 83).toNat =
        (g 83).toNat + 1 := by
      rw [gOf_some rfl]; exact inc_toNat h83
    have hk : ∀ q, q ≠ 83 → q ≠ 75 →
        gOf [(83, inc (.var 83)), (75, e368 11)] (zd.envAt r.k g st.data) q = g q := fun q h1 h2 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    refine .done _ (.inl ⟨_, desc_edge (B := zd) (σ := [(83, inc (.var 83)), (75, e368 11)]) hr hS hA
      (by decide +kernel) (by decide +kernel) hcs (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc
      e_zd_zd (by decide) rfl cov_zd_zd ww_zd0 (nB := 376) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [show ¬hh - (g 83).toNat - 1 = 0 by omega, ↓reduceIte]; decide⟩
      (fun hcs' hND' => ⟨t, hh, D, live, hcs', hc0, by rw [hk 70 (by decide) (by decide)]; exact h70,
        by rw [e83, hk 82 (by decide) (by decide)]; omega, by rw [hk 82 (by decide) (by decide)]; exact h82,
        by rw [e83]; exact (show hh - ((g 83).toNat + 1) = hh - (g 83).toNat - 1 by omega) ▸ hND',
        by rw [hk 106 (by decide) (by decide), hk 77 (by decide) (by decide)]; exact h106⟩)
      (vg_none (by decide)), by rw [e83, hk 82 (by decide) (by decide)]; omega⟩)
  · simp only [CondsOk, AllOf, sb_not, hsucc, c_lt8, envAt_vars, Sym.eval] at hc
    have h8 : (g 70).toNat < 8 := of_decide_eq_true hc.1
    have heq : (g 82).toNat = (g 83).toNat + 1 := of_decide_eq_true (bnf hc.2.1)
    have hr0 : hh - (g 83).toNat - 1 = 0 := by rw [h82, ← h70, Nat.mod_eq_of_lt h8] at heq; omega
    have hk : ∀ q, q ≠ 75 → gOf [(75, e368 11)] (zd.envAt r.k g st.data) q = g q := fun q h1 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1])
    refine .done _ (.inr (.inl ⟨_, t, hh, D, desc_edge (B := z) (σ := [(75, e368 11)]) hr hS hA
      (by decide +kernel) (by decide +kernel) hcs (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc
      e_zd_z (by decide) rfl cov_zd_z ww_zd1 (nB := 368) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [hr0, ↓reduceIte]; decide⟩
      (fun hcs' hND' => pZ_of hcs' hc0 (hr0 ▸ hND')
        (by rw [hk 106 (by decide), hk 77 (by decide)]; exact h106)) (vg_none (by decide))⟩))
  · simp only [CondsOk, AllOf, sb_not, hsucc, c_lt8, envAt_vars, Sym.eval] at hc
    have h8 : ¬(g 70).toNat < 8 := of_decide_eq_false hc.1
    have heq : (g 82).toNat = (g 83).toNat + 1 := of_decide_eq_true (bnf hc.2.1)
    have e82 : (gOf [(75, e368 11), (82, .bin .sub .W64 (.var 70) (inc (.var 83)))]
        (zd.envAt r.k g st.data) 82).toNat = hh - ((g 83).toNat + 1) := by
      rw [gOf_some rfl]
      show (BinOp.apply .sub .W64 (g 70) (BinOp.apply .add .W64 (g 83) (BitVec.ofNat 64 1))).toNat = _
      rw [sub_toNat' (by rw [inc_toNat h83]; omega), inc_toNat h83, h70]
    have hk : ∀ q, q ≠ 82 → q ≠ 75 →
        gOf [(75, e368 11), (82, .bin .sub .W64 (.var 70) (inc (.var 83)))] (zd.envAt r.k g st.data) q =
          g q := fun q h1 h2 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    have hm8 : hh % 8 = (g 83).toNat + 1 := by rw [← h82]; exact heq
    refine .done _ (.inr (.inr ⟨_, desc_edge (B := zx 0)
      (σ := [(75, e368 11), (82, .bin .sub .W64 (.var 70) (inc (.var 83)))]) hr hS hA (by decide +kernel)
      (by decide +kernel) hcs (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc e_zd_zx (by decide) rfl
      cov_zd_zx ww_zd1 (nB := 376) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [show ¬hh - (g 83).toNat - 1 = 0 by omega, ↓reduceIte]; decide⟩
      (fun hcs' hND' => ⟨t, hh, D, live, hcs', hc0, by rw [e82]; omega, by rw [e82]; omega,
        by rw [e82, Nat.sub_zero]; exact (show hh - (g 83).toNat - 1 = hh - ((g 83).toNat + 1) by omega) ▸ hND',
        by rw [hk 106 (by decide) (by decide), hk 77 (by decide) (by decide)]; exact h106⟩)
      (vg_none (by decide))⟩))

omit [Host] in
/-- The empty map's descent by eight, a step's walk and checks. -/
theorem zx_walk : ∀ j < 7, ∃ Sy, run code jt cuts (zx j).i (zx j).S = some [⟨[], Sy, .at (zx (j + 1)).i⟩] ∧
    edgeOk2 [(75, e368 11)] (zx j) (zx (j + 1)) 11 Sy [] = true ∧ writesWithin Sy [] = true ∧
    BaseOk (zx j) = true := by
  intro j hj
  interval_cases j
  · exact ⟨_, wzx_0, e_zx0, e_zx0w, by decide +kernel⟩
  · exact ⟨_, wzx_1, e_zx1, e_zx1w, by decide +kernel⟩
  · exact ⟨_, wzx_2, e_zx2, e_zx2w, by decide +kernel⟩
  · exact ⟨_, wzx_3, e_zx3, e_zx3w, by decide +kernel⟩
  · exact ⟨_, wzx_4, e_zx4, e_zx4w, by decide +kernel⟩
  · exact ⟨_, wzx_5, e_zx5, e_zx5w, by decide +kernel⟩
  · exact ⟨_, wzx_6, e_zx6, e_zx6w, by decide +kernel⟩

/-- **The empty map's descent by eight, a load in the middle.** -/
theorem zx_mid (hr : r.Ok rt S) (hS : fsz ≤ S) {j : Nat} (hj : j < 7) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (zx j) (PZx rt r cj j) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S (zx (j + 1)) (PZx rt r cj (j + 1)) g' st' ∧
      g' 82 = g 82) st := by
  obtain ⟨Sy, hw, hok, hww, hbA⟩ := zx_walk j hj
  obtain ⟨t, hh, D, live, hcs, hc0, hdv, h8, hND, h106⟩ := hA.p
  have hrr : (g 82).toNat - j = ((g 82).toNat - (j + 1)) + 1 := by omega
  rw [hrr] at hND
  have hg : ∀ q, q ≠ 75 → gOf [(75, e368 11)] ((zx j).envAt r.k g st.data) q = g q := fun q hq =>
    gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hq])
  have hbB : BaseOk (zx (j + 1)) = true := by
    rcases Nat.lt_or_ge (j + 1) 7 with h | h
    · obtain ⟨_, _, _, _, hb⟩ := zx_walk (j + 1) h
      exact hb
    · obtain rfl : j = 6 := by omega
      decide +kernel
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ?_, hg 82 (by decide)⟩, trivial⟩
  refine desc_edge hr hS hA hbA hbB hcs (nA := 376) (by rw [Cut.regions_get]; simp only [zx, mk]; rfl)
    hND hm hpc hok (by decide) rfl (cov_zx_mid j hj) hww (nB := 376) (by simp only [zx, mk, baseRs])
    rfl rfl rfl
    ⟨by decide, by simp only [show ¬(g 82).toNat - (j + 1) = 0 by omega, ↓reduceIte]; decide⟩
    (fun hcs' hND' => ⟨t, hh, D, live, hcs', hc0, by rw [hg 82 (by decide)]; exact hdv,
      by rw [hg 82 (by decide)]; exact h8, by rw [hg 82 (by decide)]; exact hND',
      by rw [hg 106 (by decide), hg 77 (by decide)]; exact h106⟩) (fun q hq => ?_)
  simp only [List.lookup_cons, List.lookup_nil]
  have : (q == 75) = false := beq_eq_false_iff_ne.mpr (by revert q; decide)
  simp [this]

/-- **The empty map's descent by eight, its last load.** -/
theorem zx7_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (zx 7) (PZx rt r cj 7) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', r.At S (zx 0) (PZx rt r cj 0) g' st' ∧
      (g' 82).toNat < (g 82).toNat) ∨ (∃ g' t hh D, r.At S z (PZ rt r cj t hh D 0) g' st')) st := by
  obtain ⟨t, hh, D, live, hcs, hc0, hdv, h8, hND, h106⟩ := hA.p
  have hrr : (g 82).toNat - 7 = ((g 82).toNat - 8) + 1 := by omega
  rw [hrr] at hND
  have hsub := c_sub8 (env := (zx 7).envAt r.k g st.data) 82 (by simpa using h8)
  simp only [envAt_vars] at hsub
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wZx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf, sb_not, hsub] at hc
    have hne : (g 82).toNat - 8 ≠ 0 := fun he => by simp [he] at hc
    have e82 : (gOf [(75, e368 11), (82, dec8 (.var 82))] ((zx 7).envAt r.k g st.data) 82).toNat =
        (g 82).toNat - 8 := by
      rw [gOf_some rfl]; exact dec8_toNat h8
    have hk : ∀ q, q ≠ 82 → q ≠ 75 →
        gOf [(75, e368 11), (82, dec8 (.var 82))] ((zx 7).envAt r.k g st.data) q = g q := fun q h1 h2 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    refine .done _ (.inl ⟨_, desc_edge (B := zx 0) (σ := [(75, e368 11), (82, dec8 (.var 82))]) hr hS hA
      (by decide +kernel) (by decide +kernel) hcs (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc
      e_zx7_zx (by decide) rfl cov_zx7_zx ww_zx7 (nB := 376) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [hne, ↓reduceIte]; decide⟩
      (fun hcs' hND' => ⟨t, hh, D, live, hcs', hc0, by rw [e82]; omega, by rw [e82]; omega,
        by rw [e82, Nat.sub_zero]; exact hND',
        by rw [hk 106 (by decide) (by decide), hk 77 (by decide) (by decide)]; exact h106⟩)
      (vg_none (by decide)), by rw [e82]; omega⟩)
  · simp only [CondsOk, AllOf, sb_not, hsub] at hc
    have h0 : (g 82).toNat - 8 = 0 := of_decide_eq_true (bnf hc.1)
    have hk : ∀ q, q ≠ 75 → gOf [(75, e368 11)] ((zx 7).envAt r.k g st.data) q = g q := fun q h1 =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h1])
    refine .done _ (.inr ⟨_, t, hh, D, desc_edge (B := z) (σ := [(75, e368 11)]) hr hS hA
      (by decide +kernel) (by decide +kernel) hcs (nA := 376) (by rw [Cut.regions_get]; rfl) hND hm hpc
      e_zx7_z (by decide) rfl cov_zx7_z ww_zx7 (nB := 368) (by decide +kernel) rfl rfl rfl
      ⟨by decide, by simp only [h0, ↓reduceIte]; decide⟩
      (fun hcs' hND' => pZ_of hcs' hc0 (h0 ▸ hND')
        (by rw [hk 106 (by decide), hk 77 (by decide)]; exact h106)) (vg_none (by decide))⟩)

/-- **The empty map's descent by eight, to the path's leaf.** -/
theorem zx_run (hr : r.Ok rt S) (hS : fsz ≤ S) : ∀ n, ∀ g st, (g 82).toNat = n →
    r.At S (zx 0) (PZx rt r cj 0) g st →
    Eventually (step1 Host.exe) (fun st' => ∃ g' t hh D, r.At S z (PZ rt r cj t hh D 0) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    have key : ∀ m j, j + m = 7 → ∀ g1 st1, r.At S (zx j) (PZx rt r cj j) g1 st1 → g1 82 = g 82 →
        Eventually (step1 Host.exe) (fun st' => ∃ g' t hh D, r.At S z (PZ rt r cj t hh D 0) g' st')
          st1 := by
      intro m
      induction m with
      | zero =>
        intro j hj g1 st1 hA1 he
        obtain rfl : j = 7 := by omega
        refine Eventually.bind (zx7_step hr hS hA1) fun st2 h2 => ?_
        rcases h2 with ⟨g2, hA2, hlt⟩ | h
        · exact ih _ (by rw [he, hn] at hlt; exact hlt) g2 st2 rfl hA2
        · exact .done _ h
      | succ m ihm =>
        intro j hj g1 st1 hA1 he
        refine Eventually.bind (zx_mid hr hS (j := j) (by omega) hA1) fun st2 ⟨g2, hA2, he2⟩ => ?_
        exact ihm (j + 1) (by omega) g2 st2 hA2 (he2.trans he)
    exact key 7 0 rfl g st hA rfl

/-- **The empty map's descent a step at a time, to the path's leaf.** -/
theorem zd_run (hr : r.Ok rt S) (hS : fsz ≤ S) : ∀ m, ∀ g st, (g 82).toNat - (g 83).toNat = m →
    r.At S zd (PZd rt r cj) g st →
    Eventually (step1 Host.exe) (fun st' => ∃ g' t hh D, r.At S z (PZ rt r cj t hh D 0) g' st') st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g st hm hA
    refine Eventually.bind (zd_step hr hS hA) fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2, hlt⟩ | h | ⟨g2, hA2⟩
    · exact ih _ (by omega) g2 st2 rfl hA2
    · exact .done _ h
    · exact zx_run hr hS _ g2 st2 rfl hA2

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
