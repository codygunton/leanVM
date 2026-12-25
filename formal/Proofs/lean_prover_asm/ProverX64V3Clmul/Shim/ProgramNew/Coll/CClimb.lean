module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CLeaf

/-!
# `Program::new`'s collect: the climb to the next entry

At the path's `j`th node below the entry's node (`cl`), its parent is a node (`p_parent`), never
null: the panic at `.LBB188_333` (`free` then `unwrap_failed`) is not reached. Its `free` (`cc`),
then at the parent (`ca`): no entry after its edge, climb on (`cl`); else it is the entry's node
`s`, and the descent to the next leaf edge starts at the edge after the entry (`nr`, `nx 0`).
Modelled on `DyingNext`'s `Climb.lean`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.frontEdge
  BTree.path BTree.stepAt BTree.freedTo BTree.Split BTree.Step BTree.Step.blk BTree.SlotD)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 gOf_some gOf_none gOf_ptr sb_not
  envAt_vars and7_toNat add_eq mul_eq)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The edge after index `i` of a node at `x`: `376 + x + 8 i`. -/
theorem slot376 (x : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 376)
        (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8))) =
      x + BitVec.ofNat 64 (368 + 8 * (i + 1)) := by
  rw [add_eq, add_eq, mul_eq, show 368 + 8 * (i + 1) = 376 + i * 8 by omega, BitVec.ofNat_add,
    BitVec.ofNat_mul]
  ac_rfl

/-- A bound `R79 < 11` at a cut whose bounds are just it. -/
theorem bd79 [Host] {B : Cut2} (hB : B.bounds = [(.var 79, 11)]) {k : Nat} {g' : Nat → BitVec 64}
    {d : MachineData} (h : (g' 79).toNat < 11) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  intro q hq
  rw [hB, List.mem_singleton] at hq
  subst hq
  simpa [Sym.eval, envAt_vars] using h

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run} {cj : Nat}

/-- **The path's `i`th node is not among its first `j ≤ i`.** -/
theorem p_fresh {t : PNode} {hh : Nat} {D : DataMem} {k : Nat} {F live : List HeapBlock}
    {g : Nat → BitVec 64} {d : MachineData} (hcs : CS rt r cj t hh D k F live g d) {j i : Nat}
    (hji : j ≤ i) (hi : i < (BTree.path progGeom t k).length) :
    (BTree.stepAt progGeom t k i).blk ∉ BTree.freedTo progGeom t k j := by
  intro hm
  have hnd := cs_pnodup hcs
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
  obtain ⟨i', hi', hxe'⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_take] at hi'
  have hi'' : i' < ((BTree.path progGeom t k).map BTree.Step.blk).length := by
    simp only [List.length_map]; omega
  have hi2 : i < ((BTree.path progGeom t k).map BTree.Step.blk).length := by
    simp only [List.length_map]; exact hi
  have h1 : ((BTree.path progGeom t k).map BTree.Step.blk)[i'] =
      ((BTree.path progGeom t k).map BTree.Step.blk)[i] := by
    simp only [List.getElem_map]
    have e1 : (BTree.path progGeom t k)[i'] = x := by rw [← hxe', List.getElem_take]
    rw [e1, hxe, ProverAsm.Bus.X64.BTree.stepAt_eq hi]
  have := (List.Nodup.getElem_inj_iff hnd).mp h1
  omega

/-- **The climb**: the path's `j`th node, below the entry's; its parent's `free`. -/
theorem cl_step (hr : r.Ok rt S) (hS : fsz ≤ S) {t : PNode} {hh : Nat} {D : DataMem} {k : Nat}
    {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step} {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S cl (PCl rt r cj t hh D k pre s post j) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S cc (PCc rt r cj t hh D k pre s post j) g' st')
      st := by
  obtain ⟨live, hcs, hd1, hsp, hj, h75, h81⟩ := hA.p
  have hl := ProverAsm.Bus.X64.BTree.split_len hsp
  have hj0 : j < (BTree.path progGeom t k).length := by omega
  have hj1 : j + 1 < (BTree.path progGeom t k).length := by omega
  have h11 : (cl.regions g)[11]? = some ((BTree.stepAt progGeom t k j).addr, 368) := by
    rw [← h75, Cut.regions_get]; rfl
  have hpl := (p_parent hcs (jf := j) rfl le_rfl hj0 (kk := r.k) h11).1 hj1
  have hpidx := p_pidx hcs (jf := j) rfl le_rfl hj1 (kk := r.k) h11
  obtain ⟨-, -, h464⟩ := p_head hcs hj0
  have hL1 := p_live hcs (j := j) rfl (by omega) hj1
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wCl ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `.LBB188_333`: the parent is not null
    simp only [CondsOk, AllOf, c_zero, Sym.eval, hpl.1] at hc
    exact absurd (BitVec.eq_of_toNat_eq (of_decide_eq_true hc.1)) hpl.2
  · have g88 : gOf σCc (cl.envAt r.k g st.data) 88 = (BTree.stepAt progGeom t k (j + 1)).addr := by
      rw [gOf_some rfl]; exact hpl.1
    have hreg := one_reg (B := cc) rfl rfl (g' := gOf σCc (cl.envAt r.k g st.data)) (cs_nb hcs hL1)
      (by decide) (by simp only [BTree.Step.blk, h464 hj1]; omega) g88
    refine .done _ ⟨_, next_c (B := cc) (σ := σCc) hr hS hA (by decide +kernel) (by decide +kernel) hm
      hpc e_cl_cc (keys_none (by decide)) (l1 := cl.dirty ++ []) (l2 := []) (List.append_nil _).symm
      cov_cl_cc rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2 (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨live, cs_none hr hS hA rfl hcs hm ww_cl1 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hd1 (gOf_none rfl) (gOf_none rfl), hsp, hj, by rw [gOf_ptr rfl h11], g88,
        by
          rw [gOf_some rfl]
          show UnOp.apply (.zext .W16) .W32 ((cl.envAt r.k g st.data).load 11 360 2) = _
          rw [hpidx.1, zext16_eval (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpidx.2 (by decide))]
            exact Nat.lt_of_le_of_lt hpidx.2 (by decide))],
        by
          rw [gOf_some rfl]
          show BinOp.apply .add .W64 (g 81) (BitVec.ofNat 64 1) = _
          rw [add_eq, h81]
          exact (BitVec.ofNat_add _ _).symm⟩⟩

/-- **The climb's `free`.** -/
theorem cc_step (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S) {t : PNode}
    {hh : Nat} {D : DataMem} {k : Nat} {pre : List BTree.Step} {s : BTree.Step}
    {post : List BTree.Step} {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S cc (PCc rt r cj t hh D k pre s post j) g st) :
    Eventually (step1 Host.exe) (fun st' => r.At S ca (PCa rt r cj t hh D k pre s post j) g st') st := by
  obtain ⟨live, hcs, hd1, hsp, hj, h89, h88, h79, h81⟩ := hA.p
  have hl := ProverAsm.Bus.X64.BTree.split_len hsp
  have hj0 : j < (BTree.path progGeom t k).length := by omega
  have hj1 : j + 1 < (BTree.path progGeom t k).length := by omega
  have hL0 := p_live hcs (j := j) rfl le_rfl hj0
  have hL1 := p_live hcs (j := j) rfl (by omega) hj1
  have hyx : (BTree.stepAt progGeom t k (j + 1)).blk ≠ (BTree.stepAt progGeom t k j).blk := fun he =>
    p_fresh hcs (j := j + 1) le_rfl hj1 (by rw [freed_succ hj0, he]; simp)
  obtain ⟨-, -, h464⟩ := p_head hcs hj0
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wCc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine free_call hfree hSc hr hA (by decide +kernel) hm hpc ww_cc rsp_cc rdi_cc (cs_rt hcs)
    (cs_nb hcs hL0) h89 (fun q b n hq hb => ?_) rfl e_cc_ca cov_cc_ca rfl rfl
    (fun _ _ => fresh2_none (by decide)) fun d2 hrt2 hag hk2 => ?_
  · obtain ⟨hi, rfl, rfl⟩ := reg_of (B := cc) (L := [(88, 464)]) rfl hq hb
    have hq11 : q = 11 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hq11
    exact ⟨_, cs_nb hcs hL1, hyx, 0, by simp [BTree.Step.blk, h464 hj1],
      by simpa [BTree.Step.blk] using h88⟩
  · refine ⟨live.erase (BTree.stepAt progGeom t k j).blk,
      cs_free hcs ((hcs.2.2.2.2.2.1 _).mpr hL0) (fun b => ?_) hrt2 hag, hd1, hsp, hj, h88, h79, h81⟩
    rw [freed_succ hj0]
    simp only [BTree.Live, List.mem_append, List.mem_singleton, not_or]
    tauto

/-- **After the climb's `free`**: at the parent, climb on, or the descent to the next leaf edge. -/
theorem ca_step (hr : r.Ok rt S) (hS : fsz ≤ S) {t : PNode} {hh : Nat} {D : DataMem} {k : Nat}
    {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step} {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S ca (PCa rt r cj t hh D k pre s post j) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', r.At S cl (PCl rt r cj t hh D k pre s post (j + 1)) g' st') ∨
      (∃ g', r.At S (nx 0) (PNx rt r cj t hh D k pre s post 0) g' st') ∨
      (∃ g', r.At S nr (PNr rt r cj t hh D k pre s post) g' st')) st := by
  obtain ⟨live, hcs, hd1, hsp, hj, h88, h79, h81⟩ := hA.p
  have hl := ProverAsm.Bus.X64.BTree.split_len hsp
  have hj0 : j < (BTree.path progGeom t k).length := by omega
  have hj1 : j + 1 < (BTree.path progGeom t k).length := by omega
  obtain ⟨hpl, hh64⟩ := cs_plen hcs
  have h11 : (ca.regions g)[11]? = some ((BTree.stepAt progGeom t k (j + 1)).addr, 464) := by
    rw [← h88, Cut.regions_get]; rfl
  obtain ⟨hlen, hl11, hidx⟩ := p_len hcs (jf := j + 1) rfl le_rfl hj1 (kk := r.k) h11
  obtain ⟨-, -, h464⟩ := p_head hcs hj0
  have hL1 := p_live hcs (j := j + 1) rfl le_rfl hj1
  have h81n : (g 81).toNat = j + 1 := by
    rw [h81, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hi16 : (BTree.stepAt progGeom t k (j + 1)).idx < 2 ^ 16 := by omega
  have hl16 : (BTree.stepAt progGeom t k (j + 1)).len < 2 ^ 16 := by omega
  have hult : (SBool.cmp .ult .W16 (.var 79) (.load 11 362 2)).eval (ca.envAt r.k g st.data) =
      decide ((BTree.stepAt progGeom t k (j + 1)).idx < (BTree.stepAt progGeom t k (j + 1)).len) := by
    simp only [SBool.eval, Sym.eval, envAt_vars, hlen, h79]
    exact ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_ult16 hi16 hl16
  have c8 := c_lt8 (env := ca.envAt r.k g st.data) (x := .var 81)
  have c7 := c_and7 (env := ca.envAt r.k g st.data) (x := .var 81)
  have cz := c_zero (env := ca.envAt r.k g st.data) (x := .var 81)
  simp only [Sym.eval, envAt_vars, h81n] at c8 c7 cz
  -- at `s`, with an entry after its edge
  have hs_at : (BTree.stepAt progGeom t k (j + 1)).idx < (BTree.stepAt progGeom t k (j + 1)).len →
      pre.length = j + 1 ∧ BTree.stepAt progGeom t k (j + 1) = s := fun hlt => by
    have hpj : pre.length = j + 1 := by
      by_contra hne
      have hlt' : j + 1 < pre.length := by omega
      have hmem : BTree.stepAt progGeom t k (j + 1) ∈ pre := by
        have h' := (ProverAsm.Bus.X64.BTree.split_get hsp.1).2 (j + 1) hlt'
        rw [List.getElem?_eq_getElem hj1, ← ProverAsm.Bus.X64.BTree.stepAt_eq hj1] at h'
        exact List.mem_of_getElem? h'.symm
      have := hsp.2.1 _ hmem
      omega
    exact ⟨hpj, by rw [← hpj]; exact ProverAsm.Bus.X64.BTree.stepAt_pre hsp.1⟩
  have hx := cs_nb hcs hL1
  -- the descent's start, `s` the parent
  have hstart : (BTree.stepAt progGeom t k (j + 1)).idx < (BTree.stepAt progGeom t k (j + 1)).len →
      ∀ σ : List (Nat × Sym), σ.lookup 75 = some slotE → σ.lookup 84 = some (.var 88) →
      (∀ q, q ≠ 75 → q ≠ 84 → q ≠ 82 → q ≠ 83 → σ.lookup q = none) →
      pre.length = j + 1 ∧ BTree.stepAt progGeom t k (j + 1) = s ∧ pre ≠ [] ∧
        gOf σ (ca.envAt r.k g st.data) 75 = s.addr + BitVec.ofNat 64 (368 + 8 * (s.idx + 1)) ∧
        gOf σ (ca.envAt r.k g st.data) 84 = s.addr ∧ s.size = 464 ∧ s.idx < 11 ∧
        BTree.SlotD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
          (BTree.frontEdge t (k + 1)) pre.length (s.addr + BitVec.ofNat 64 (368 + 8 * (s.idx + 1))) ∧
        CS rt r cj t hh D k (pre.map BTree.Step.blk) live g st.data ∧
        BTree.Live (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk) s.blk := by
    intro hlt σ h75 h84 _
    obtain ⟨hpj, hys⟩ := hs_at hlt
    have hne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hFe : BTree.freedTo progGeom t k (j + 1) = pre.map BTree.Step.blk := by
      rw [← hpj]; exact ProverAsm.Bus.X64.BTree.freedTo_pre hsp.1
    have hcs' : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g st.data := hFe ▸ hcs
    obtain ⟨hsz, hsd⟩ := slot_start hcs' hd1.1 hsp hne
    refine ⟨hpj, hys, hne, ?_, ?_, hsz, by rw [← hys]; omega, hsd, hcs', by rw [← hys, ← hFe]; exact hL1⟩
    · rw [gOf_some h75]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 376) (BinOp.apply .add .W64 ((Sym.ptr 11 0).eval
        (ca.envAt r.k g st.data)) (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 8))) = _
      have hp : (Sym.ptr 11 0).eval (ca.envAt r.k g st.data) = s.addr := by
        simp only [Sym.eval]; rw [Env.base_eq h11, hys]; simp
      rw [hp, h79, hys, slot376]
    · rw [gOf_some h84]; exact h88.trans (by rw [hys])
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wCa
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- no entry after the edge: climb on
    simp only [CondsOk, AllOf, sb_not, hult] at hcd
    have hge : (BTree.stepAt progGeom t k (j + 1)).len ≤ (BTree.stepAt progGeom t k (j + 1)).idx := by
      simpa using hcd.1
    have hlt : j + 1 < pre.length := by
      rcases Nat.lt_or_ge (j + 1) pre.length with h' | h'
      · exact h'
      · have hpj : pre.length = j + 1 := by omega
        have := hsp.2.2.1
        rw [← ProverAsm.Bus.X64.BTree.stepAt_pre hsp.1, hpj] at this
        omega
    have g75 : gOf [(75, .var 88)] (ca.envAt r.k g st.data) 75 = (BTree.stepAt progGeom t k (j + 1)).addr := by
      rw [gOf_some rfl]; exact h88
    have hreg := one_reg (B := cl) rfl rfl (g' := gOf [(75, .var 88)] (ca.envAt r.k g st.data)) hx
      (by decide) (by simp only [BTree.Step.blk, h464 hj1]; omega) g75
    exact .done _ (.inl ⟨_, next_c (B := cl) (σ := [(75, .var 88)]) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_ca_cl (keys_none (by decide)) (l1 := ca.dirty ++ []) (l2 := [])
      (List.append_nil _).symm cov_ca_cl rfl (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨live, cs_none hr hS hA rfl hcs hm ww_ca0 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hd1 (gOf_none rfl) (gOf_none rfl), hsp, hlt, g75, by rw [gOf_none rfl, envAt_vars]; exact h81⟩⟩)
  · -- R81 zero: not reached
    simp only [CondsOk, AllOf, cz] at hcd
    simp at hcd
  · -- below 8, a multiple of 8, not zero: not reached
    simp only [CondsOk, AllOf, c8, c7, cz] at hcd
    simp at hcd
    omega
  · -- the descent by 8
    simp only [CondsOk, AllOf, sb_not, hult, c8, c7, cz] at hcd
    have h8 : 8 ≤ j + 1 := by have := hcd.1; simp at this; omega
    have hd8 : (j + 1) % 8 = 0 := of_decide_eq_true hcd.2.1
    have hlt : (BTree.stepAt progGeom t k (j + 1)).idx < (BTree.stepAt progGeom t k (j + 1)).len := by
      have := hcd.2.2.2.1; simpa using this
    obtain ⟨hpj, hys, hne, g75, g84, hsz, hs11, hsd, hcs', hsL⟩ :=
      hstart hlt σCaX rfl rfl (fun q a b c _ => by
        simp [σCaX, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
          beq_eq_false_iff_ne.mpr c])
    have hy := cs_nb hcs' hsL
    have g82 : (gOf σCaX (ca.envAt r.k g st.data) 82).toNat = pre.length := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [h81n, hpj]
    have g79 : gOf σCaX (ca.envAt r.k g st.data) 79 = BitVec.ofNat 64 s.idx := by
      rw [gOf_none rfl, envAt_vars, h79, hys]
    exact .done _ (.inr (.inl ⟨_, edge2 (B := nx 0) (σ := σCaX) (n1 := 8) (n2 := 464) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_ca_nx (by decide) (l1 := ca.dirty ++ []) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_ca_nx rfl (cs_rt hcs) rfl
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl hy hy (o1 := 368 + 8 * (s.idx + 1)) (o2 := 0)
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ g75
      (by rw [g84]; simp [BTree.Step.blk])
      (bd79 rfl (by rw [g79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hs11))
      ⟨live, ⟨cs_none hr hS hA rfl hcs' hm ww_ca3 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hd1 (gOf_none rfl) (gOf_none rfl), hsp, hne, g84,
        by rw [gOf_none rfl, envAt_vars, h81, hpj], g79⟩,
        by rw [g82]; omega, by rw [g82]; omega, by simp only [↓reduceIte]; rw [g82, g75]; exact hsd⟩⟩))
  · -- the descent a step at a time
    simp only [CondsOk, AllOf, sb_not, hult, c7, cz] at hcd
    have hn8 : ¬(j + 1) % 8 = 0 := of_decide_eq_false hcd.1
    have hlt : (BTree.stepAt progGeom t k (j + 1)).idx < (BTree.stepAt progGeom t k (j + 1)).len := by
      have := hcd.2.2.1; simpa using this
    obtain ⟨hpj, hys, hne, g75, g84, hsz, hs11, hsd, hcs', hsL⟩ :=
      hstart hlt σCaR rfl rfl (fun q a b c e => by
        simp [σCaR, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
          beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr e])
    have hy := cs_nb hcs' hsL
    have g82 : (gOf σCaR (ca.envAt r.k g st.data) 82).toNat = pre.length % 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [and7_toNat, h81n, hpj]
    have g83 : (gOf σCaR (ca.envAt r.k g st.data) 83).toNat = 0 := by rw [gOf_some rfl]; rfl
    have g79 : gOf σCaR (ca.envAt r.k g st.data) 79 = BitVec.ofNat 64 s.idx := by
      rw [gOf_none rfl, envAt_vars, h79, hys]
    exact .done _ (.inr (.inr ⟨_, edge2 (B := nr) (σ := σCaR) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_ca_nr (by decide) (l1 := ca.dirty ++ []) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_ca_nr rfl (cs_rt hcs) rfl
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl hy hy (o1 := 368 + 8 * (s.idx + 1)) (o2 := 0)
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ g75
      (by rw [g84]; simp [BTree.Step.blk])
      (bd79 rfl (by rw [g79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hs11))
      ⟨live, ⟨cs_none hr hS hA rfl hcs' hm ww_ca4 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hd1 (gOf_none rfl) (gOf_none rfl), hsp, hne, g84,
        by rw [gOf_none rfl, envAt_vars, h81, hpj], g79⟩,
        by rw [g82, g83]; omega, g82, by rw [g83, g75, Nat.sub_zero]; exact hsd⟩⟩))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
