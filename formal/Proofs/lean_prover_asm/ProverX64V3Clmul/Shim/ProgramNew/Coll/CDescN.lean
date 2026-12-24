module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CClimb

/-!
# `Program::new`'s collect: the descent to the next leaf edge

From the edge after the entry, in the entry's node `s` (`pre` nodes climbed), the code descends
along first edges to the next leaf edge: a step at a time (`nr`) while the steps done are below the
climb's low three bits, then by eight (`nx 0` to `nx 7`), to the entry (`st`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.frontEdge
  BTree.path BTree.stepAt BTree.freedTo BTree.Split BTree.Step BTree.Step.blk BTree.SlotD BTree.NodeD)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 gOf_some gOf_none gOf_ptr sb_not
  envAt_vars and7_toNat add_eq)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem}
  {k : Nat} {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step}

/-- `BaseN` for new ghosts that keep its own, the state across a leaf. -/
theorem baseN_keep {live : List HeapBlock} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hb : BaseN rt r cj t hh D live k pre s post g d)
    (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g' d')
    (he : ∀ q ∈ [74, 78, 84, 81, 79], g' q = g q) : BaseN rt r cj t hh D live k pre s post g' d' := by
  obtain ⟨-, hd1, hsp, hne, h84, h81, h79⟩ := hb
  exact ⟨hcs, hd1_keep hd1 (he 74 (by decide)) (he 78 (by decide)), hsp, hne,
    by rw [he 84 (by decide)]; exact h84, by rw [he 81 (by decide)]; exact h81,
    by rw [he 79 (by decide)]; exact h79⟩

/-- `BaseN`'s facts: the entry's node, live, an internal node, its index below `11`; the climb's
length a word. -/
theorem baseN_facts {live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hb : BaseN rt r cj t hh D live k pre s post g d) :
    BTree.Live (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk) s.blk ∧ s.size = 464 ∧
      s.idx < 11 ∧ (g 79).toNat < 11 ∧ (g 81).toNat = pre.length ∧ pre.length < 2 ^ 64 := by
  obtain ⟨hcs, hd1, hsp, hne, -, h81, h79⟩ := hb
  obtain ⟨hsL, hlt, hl11, -, -, hpl⟩ := s_facts hcs hsp
  obtain ⟨hsz, -⟩ := slot_start hcs hd1.1 hsp hne
  obtain ⟨hpl', hh64⟩ := cs_plen hcs
  have hp64 : pre.length < 2 ^ 64 := by omega
  refine ⟨hsL, hsz, by omega, ?_, by rw [h81, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64], hp64⟩
  rw [h79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (show s.idx < 11 by omega) (by decide))]
  omega

/-- **An edge word's load**: the node it holds, one step down, and the word's block. -/
theorem slot_load {live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g d) {rr : Nat} {a : BitVec 64}
    (hsd : BTree.SlotD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) (rr + 1) a) {A : Cut2} {kk : Nat}
    (hq : (A.regions g)[11]? = some (a, 8)) :
    ∃ c : PNode, (A.envAt kk g d).load 11 0 8 = c.addr ∧
      BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
        (BTree.frontEdge t (k + 1)) rr c.addr := by
  obtain ⟨c, hu, hnd, b, hbL, o, ho, hab⟩ := ProverAsm.Bus.X64.BTree.slot_node hsd
  exact ⟨c, (cs_load_in hcs hbL hq hab ho hu).trans (by simp), hnd⟩

/-- **A descent's node's first child**, from a region at the node. -/
theorem node_load {live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g d) {rr : Nat} {a : BitVec 64}
    (hnd : BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) (rr + 1) a) {A : Cut2} {kk n : Nat}
    (hq : (A.regions g)[11]? = some (a, n)) :
    ∃ a', (A.envAt kk g d).load 11 368 8 = a' ∧
      BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
        (BTree.frontEdge t (k + 1)) rr a' ∧
      BTree.Live (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
        (a', if rr = 0 then 368 else 464) := by
  obtain ⟨hL, a', h368, hND', hL'⟩ := ProverAsm.Bus.X64.BTree.nodeD_succ hnd
  refine ⟨a', ?_, hND', hL'⟩
  rw [cs_load hcs hL (A := A) (o := 368) (v := a'.toNat) hq (by simp only [progGeom]; omega) h368]
  simp

omit [Host] in
/-- A slot's block, from `SlotD`. -/
theorem slot_blk {rr : Nat} {a : BitVec 64}
    (hsd : BTree.SlotD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) rr a) :
    ∃ b, BTree.Live (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk) b ∧ ∃ o, o + 8 ≤ b.2 ∧
      a = b.1 + BitVec.ofNat 64 o :=
  hsd.2.1

omit [Host] in
/-- The node `c` at height `rr + 1`, plus `368`: its first edge's word. -/
theorem slot_of {rr : Nat} {a : BitVec 64}
    (hnd : BTree.NodeD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) (rr + 1) a) :
    BTree.SlotD (T := PNode) progGeom D (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk)
      (BTree.frontEdge t (k + 1)) (rr + 1) (BinOp.apply .add .W64 a (BitVec.ofNat 64 368)) := by
  rw [add_eq]; exact ProverAsm.Bus.X64.BTree.slot_next hnd

/-- **The descent, a step at a time**: the next step, the entry, or the descent by eight. -/
theorem nr_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S nr (PNr rt r cj t hh D k pre s post) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', r.At S nr (PNr rt r cj t hh D k pre s post) g' st' ∧
        (g' 82).toNat - (g' 83).toNat < (g 82).toNat - (g 83).toNat) ∨
      (∃ g', r.At S Coll.st (PSt rt r cj t hh D k pre s post) g' st') ∨
      (∃ g', r.At S (nx 0) (PNx rt r cj t hh D k pre s post 0) g' st')) st := by
  obtain ⟨live, hb, hlt, h82, hsd⟩ := hA.p
  obtain ⟨hsL, hsz, hs11, h79n, h81n, hp64⟩ := baseN_facts hb
  have hcs := hb.1
  have hle : (g 82).toNat ≤ pre.length := by rw [h82]; exact Nat.mod_le _ _
  have hrr : pre.length - (g 83).toNat = (pre.length - (g 83).toNat - 1) + 1 := by omega
  rw [hrr] at hsd
  have h11 : (nr.regions g)[11]? = some (g 75, 8) := by rw [Cut.regions_get]; rfl
  obtain ⟨c, hld, hnd⟩ := slot_load hcs hsd (kk := r.k) h11
  have h83 : (g 83).toNat + 1 < 2 ^ 64 := by have := (g 82).isLt; omega
  have hsucc := c_succ (env := nr.envAt r.k g st.data) 82 83 h83
  simp only [envAt_vars] at hsucc
  have c8 := c_lt8 (env := nr.envAt r.k g st.data) (x := .var 81)
  simp only [Sym.eval, envAt_vars, h81n] at c8
  have hy := cs_nb hcs hsL
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wNr ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- the next step
    simp only [CondsOk, AllOf, sb_not, hsucc] at hc
    have hne : (g 82).toNat ≠ (g 83).toNat + 1 := fun he => by simp [he] at hc
    have hr1 : pre.length - (g 83).toNat - 1 = (pre.length - (g 83).toNat - 2) + 1 := by omega
    rw [hr1] at hnd
    have hsd' := slot_of hnd
    obtain ⟨b, hbL, o, ho, hab⟩ := slot_blk hsd'
    have g75 : gOf σNrR (nr.envAt r.k g st.data) 75 =
        BinOp.apply .add .W64 c.addr (BitVec.ofNat 64 368) := by
      rw [gOf_some rfl]; show BinOp.apply .add .W64 ((nr.envAt r.k g st.data).load 11 0 8) _ = _
      rw [hld]; rfl
    have e83 : (gOf σNrR (nr.envAt r.k g st.data) 83).toNat = (g 83).toNat + 1 := by
      rw [gOf_some rfl]; exact inc_toNat h83
    have hk : ∀ q, q ≠ 75 → q ≠ 83 → gOf σNrR (nr.envAt r.k g st.data) q = g q := fun q a e =>
      gOf_none (by simp [σNrR, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr e])
    refine .done _ (.inl ⟨_, edge2 (B := nr) (σ := σNrR) hr hS hA (by decide +kernel) (by decide +kernel)
      hm hpc e_nr_nr (by decide) (l1 := nr.dirty ++ []) (l2 := []) (fun _ h => List.mem_append_left _ h)
      cov_nr_nr rfl (cs_rt hcs) rfl ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl (cs_nb hcs hbL) hy
      (o1 := o) (o2 := 0) ⟨by decide, ho⟩ ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩
      (by rw [g75, ← hab]) (by rw [hk 84 (by decide) (by decide), hb.2.2.2.2.1]; simp [BTree.Step.blk])
      (bd79 rfl (by rw [hk 79 (by decide) (by decide)]; exact h79n))
      ⟨live, baseN_keep hb (cs_none hr hS hA rfl hcs hm ww_nr0 fun j hj =>
          gOf_none (vg_none (by decide) j hj)) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by decide) (by decide)),
        by rw [e83, hk 82 (by decide) (by decide)]; omega,
        by rw [hk 82 (by decide) (by decide)]; exact h82,
        by rw [e83, g75, show pre.length - ((g 83).toNat + 1) = pre.length - (g 83).toNat - 2 + 1 by omega];
           exact hsd'⟩,
      by rw [e83, hk 82 (by decide) (by decide)]; omega⟩)
  · -- the entry
    simp only [CondsOk, AllOf, sb_not, hsucc, c8] at hc
    have h8 : pre.length < 8 := of_decide_eq_true hc.1
    have heq : (g 82).toNat = (g 83).toNat + 1 := of_decide_eq_true (bnf hc.2.1)
    have hr0 : pre.length - (g 83).toNat - 1 = 0 := by
      rw [Nat.mod_eq_of_lt h8] at h82; omega
    rw [hr0] at hnd
    obtain ⟨hfe, hcL⟩ := ProverAsm.Bus.X64.BTree.nodeD_zero hnd
    have g75 : gOf σNrS (nr.envAt r.k g st.data) 75 = c.addr := by rw [gOf_some rfl]; exact hld
    have hk : ∀ q, q ≠ 75 → q ≠ 76 → gOf σNrS (nr.envAt r.k g st.data) q = g q := fun q a e =>
      gOf_none (by simp [σNrS, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr e])
    refine .done _ (.inr (.inl ⟨_, edge2 (B := Coll.st) (σ := σNrS) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_nr_st (by decide) (l1 := nr.dirty ++ []) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_nr_st rfl (cs_rt hcs) rfl ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ rfl (cs_nb hcs hcL) hy (o1 := 0) (o2 := 0) ⟨by decide, by simp [progGeom]⟩
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ (by rw [g75]; simp)
      (by rw [hk 84 (by decide) (by decide), hb.2.2.2.2.1]; simp [BTree.Step.blk])
      (st_bd (by rw [hk 79 (by decide) (by decide)]; exact h79n))
      ⟨live, cs_none hr hS hA rfl hcs hm ww_nr1 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hb.2.1 (hk 74 (by decide) (by decide)) (hk 78 (by decide) (by decide)), hb.2.2.1,
        by rw [hk 84 (by decide) (by decide)]; exact hb.2.2.2.2.1,
        by rw [hk 79 (by decide) (by decide)]; exact hb.2.2.2.2.2.2,
        by rw [g75, hfe], by rw [gOf_some rfl, hfe]; rfl⟩⟩))
  · -- the descent by eight
    simp only [CondsOk, AllOf, sb_not, hsucc, c8] at hc
    have h8 : ¬pre.length < 8 := of_decide_eq_false hc.1
    have heq : (g 82).toNat = (g 83).toNat + 1 := of_decide_eq_true (bnf hc.2.1)
    have hr1 : pre.length - (g 83).toNat - 1 = (pre.length - (g 83).toNat - 2) + 1 := by omega
    rw [hr1] at hnd
    have hsd' := slot_of hnd
    obtain ⟨b, hbL, o, ho, hab⟩ := slot_blk hsd'
    have g75 : gOf σNrX (nr.envAt r.k g st.data) 75 =
        BinOp.apply .add .W64 c.addr (BitVec.ofNat 64 368) := by
      rw [gOf_some rfl]; show BinOp.apply .add .W64 ((nr.envAt r.k g st.data).load 11 0 8) _ = _
      rw [hld]; rfl
    have e82 : (gOf σNrX (nr.envAt r.k g st.data) 82).toNat = pre.length - ((g 83).toNat + 1) := by
      rw [gOf_some rfl]
      show (BinOp.apply .sub .W64 (g 81) (BinOp.apply .add .W64 (g 83) (BitVec.ofNat 64 1))).toNat = _
      rw [sub_toNat' (by rw [inc_toNat h83]; omega), inc_toNat h83, h81n]
    have hk : ∀ q, q ≠ 75 → q ≠ 82 → gOf σNrX (nr.envAt r.k g st.data) q = g q := fun q a e =>
      gOf_none (by simp [σNrX, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr e])
    refine .done _ (.inr (.inr ⟨_, edge2 (B := nx 0) (σ := σNrX) (n1 := 8) (n2 := 464) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_nr_nx (by decide) (l1 := nr.dirty ++ []) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_nr_nx rfl (cs_rt hcs) rfl ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ rfl (cs_nb hcs hbL) hy (o1 := o) (o2 := 0) ⟨by decide, ho⟩
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ (by rw [g75, ← hab])
      (by rw [hk 84 (by decide) (by decide), hb.2.2.2.2.1]; simp [BTree.Step.blk])
      (bd79 rfl (by rw [hk 79 (by decide) (by decide)]; exact h79n))
      ⟨live, baseN_keep hb (cs_none hr hS hA rfl hcs hm ww_nr2 fun j hj =>
          gOf_none (vg_none (by decide) j hj)) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by decide) (by decide)),
        by rw [e82]; exact Nat.dvd_of_mod_eq_zero (by omega), by rw [e82]; omega,
        by
          simp only [↓reduceIte]
          rw [e82, g75, show pre.length - ((g 83).toNat + 1) = pre.length - (g 83).toNat - 2 + 1 by omega]
          exact hsd'⟩⟩))

/-- **The descent by eight, its first load**: the edge word's node. -/
theorem nx0_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (nx 0) (PNx rt r cj t hh D k pre s post 0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S (nx 1) (PNx rt r cj t hh D k pre s post 1) g' st' ∧
      g' 82 = g 82) st := by
  obtain ⟨live, hb, hdv, h8, hsd⟩ := hA.p
  simp only [↓reduceIte] at hsd
  obtain ⟨hsL, hsz, hs11, h79n, h81n, hp64⟩ := baseN_facts hb
  have hcs := hb.1
  have hrr : (g 82).toNat = ((g 82).toNat - 1) + 1 := by omega
  rw [hrr] at hsd
  have h11 : ((nx 0).regions g)[11]? = some (g 75, 8) := by rw [Cut.regions_get]; rfl
  obtain ⟨c, hld, hnd⟩ := slot_load hcs hsd (kk := r.k) h11
  have hr2 : (g 82).toNat - 1 = ((g 82).toNat - 2) + 1 := by omega
  rw [hr2] at hnd
  obtain ⟨hcL, -⟩ := ProverAsm.Bus.X64.BTree.nodeD_succ hnd
  rw [← hr2] at hnd
  have hy := cs_nb hcs hsL
  have hk : ∀ q, q ≠ 75 → gOf [(75, .load 11 0 8)] ((nx 0).envAt r.k g st.data) q = g q := fun q a =>
    gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr a])
  have g75 : gOf [(75, .load 11 0 8)] ((nx 0).envAt r.k g st.data) 75 = c.addr := by
    rw [gOf_some rfl]; exact hld
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wNx0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ?_, hk 82 (by decide)⟩, trivial⟩
  exact edge2 (B := nx 1) (σ := [(75, .load 11 0 8)]) (n1 := 376) (n2 := 464) hr hS hA (by decide +kernel) (by decide +kernel)
    hm hpc e_nx0 (by decide) (l1 := (nx 0).dirty ++ []) (l2 := []) (fun _ h => List.mem_append_left _ h)
    cov_nx0 rfl (cs_rt hcs) rfl ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl (cs_nb hcs hcL) hy
    (o1 := 0) (o2 := 0) ⟨by decide, by simp [progGeom]⟩
    ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ (by rw [g75]; simp)
    (by rw [hk 84 (by decide), hb.2.2.2.2.1]; simp [BTree.Step.blk])
    (bd79 rfl (by rw [hk 79 (by decide)]; exact h79n))
    ⟨live, baseN_keep hb (cs_none hr hS hA rfl hcs hm e_nx0w fun j hj =>
        gOf_none (vg_none (by decide) j hj)) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by decide)),
      by rw [hk 82 (by decide)]; exact hdv, by rw [hk 82 (by decide)]; exact h8,
      by rw [hk 82 (by decide), g75]; exact hnd⟩

omit [Host] in
/-- The descent by eight, a middle step's walk and checks. -/
theorem nx_walk : ∀ j, 1 ≤ j → j < 7 → ∃ Sy, run code jt cuts (nx j).i (nx j).S =
      some [⟨[], Sy, .at (nx (j + 1)).i⟩] ∧
    edgeOk2 [(75, e368 11)] (nx j) (nx (j + 1)) 11 Sy [] = true ∧ writesWithin Sy [] = true := by
  intro j h1 h7
  interval_cases j
  · exact ⟨_, wnx_1, e_nx1, e_nx1w⟩
  · exact ⟨_, wnx_2, e_nx2, e_nx2w⟩
  · exact ⟨_, wnx_3, e_nx3, e_nx3w⟩
  · exact ⟨_, wnx_4, e_nx4, e_nx4w⟩
  · exact ⟨_, wnx_5, e_nx5, e_nx5w⟩
  · exact ⟨_, wnx_6, e_nx6, e_nx6w⟩

/-- **The descent by eight, a load in the middle**: `nx j` to `nx (j + 1)`, `1 ≤ j < 7`. -/
theorem nx_mid (hr : r.Ok rt S) (hS : fsz ≤ S) {j : Nat} (h1 : 1 ≤ j) (hj : j < 7)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (nx j) (PNx rt r cj t hh D k pre s post j) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', r.At S (nx (j + 1)) (PNx rt r cj t hh D k pre s post (j + 1)) g' st' ∧ g' 82 = g 82) st := by
  obtain ⟨Sy, hw, hok, hww⟩ := nx_walk j h1 hj
  obtain ⟨live, hb, hdv, h8, hnd⟩ := hA.p
  simp only [show ¬j = 0 by omega, ↓reduceIte] at hnd
  obtain ⟨hsL, hsz, hs11, h79n, h81n, hp64⟩ := baseN_facts hb
  have hcs := hb.1
  have hrr : (g 82).toNat - j = ((g 82).toNat - (j + 1)) + 1 := by omega
  rw [hrr] at hnd
  have h11 : ((nx j).regions g)[11]? = some (g 75, 376) := by
    rw [Cut.regions_get]; simp only [nx, mk, show ¬j = 0 by omega, ↓reduceIte]; rfl
  obtain ⟨a', hld, hnd', hL'⟩ := node_load hcs hnd (kk := r.k) h11
  simp only [show ¬(g 82).toNat - (j + 1) = 0 by omega, ↓reduceIte] at hL'
  have hy := cs_nb hcs hsL
  have hk : ∀ q, q ≠ 75 → gOf [(75, e368 11)] ((nx j).envAt r.k g st.data) q = g q := fun q a =>
    gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr a])
  have g75 : gOf [(75, e368 11)] ((nx j).envAt r.k g st.data) 75 = a' := by
    rw [gOf_some rfl]; exact hld
  have hbA : BaseOk (nx j) = true := by interval_cases j <;> decide +kernel
  have hbB : BaseOk (nx (j + 1)) = true := by interval_cases j <;> decide +kernel
  have hcov : ((nx j).dirty ++ []).all (covered [(75, e368 11)] [] (nx j) (nx (j + 1))) = true := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact cov_nx_mid j' (by omega)
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ?_, hk 82 (by decide)⟩, trivial⟩
  exact edge2 (B := nx (j + 1)) (σ := [(75, e368 11)]) hr hS hA hbA hbB hm hpc hok (by decide)
    (l1 := (nx j).dirty ++ []) (l2 := []) (fun _ h => List.mem_append_left _ h) hcov rfl (cs_rt hcs)
    (n1 := 376) (n2 := 464) (by simp only [nx, mk, show ¬j + 1 = 0 by omega, ↓reduceIte])
    ⟨by simp [nx, mk], by simp [nx, mk]⟩ ⟨by simp [nx, mk, roBase], by simp [nx, mk, roBase]⟩ rfl
    (cs_nb hcs hL') hy (o1 := 0) (o2 := 0) ⟨by decide, by simp⟩
    ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ (by rw [g75]; simp)
    (by rw [hk 84 (by decide), hb.2.2.2.2.1]; simp [BTree.Step.blk])
    (bd79 rfl (by rw [hk 79 (by decide)]; exact h79n))
    ⟨live, baseN_keep hb (cs_none hr hS hA rfl hcs hm hww fun j hj =>
        gOf_none (vg_none (by decide) j hj)) (fun q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by decide)),
      by rw [hk 82 (by decide)]; exact hdv, by rw [hk 82 (by decide)]; exact h8,
      by simp only [show ¬j + 1 = 0 by omega, ↓reduceIte]; rw [hk 82 (by decide), g75]; exact hnd'⟩

/-- **The descent by eight, its last load**: eight more, or the entry. -/
theorem nx7_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (nx 7) (PNx rt r cj t hh D k pre s post 7) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', r.At S (nx 0) (PNx rt r cj t hh D k pre s post 0) g' st' ∧ (g' 82).toNat < (g 82).toNat) ∨
      (∃ g', r.At S Coll.st (PSt rt r cj t hh D k pre s post) g' st')) st := by
  obtain ⟨live, hb, hdv, h8, hnd⟩ := hA.p
  simp only [show ¬(7 : Nat) = 0 by decide, ↓reduceIte] at hnd
  obtain ⟨hsL, hsz, hs11, h79n, h81n, hp64⟩ := baseN_facts hb
  have hcs := hb.1
  have hrr : (g 82).toNat - 7 = ((g 82).toNat - 8) + 1 := by omega
  rw [hrr] at hnd
  have h11 : ((nx 7).regions g)[11]? = some (g 75, 376) := by rw [Cut.regions_get]; rfl
  obtain ⟨a', hld, hnd', hL'⟩ := node_load hcs hnd (kk := r.k) h11
  have hsub := c_sub8 (env := (nx 7).envAt r.k g st.data) 82 (by simpa using h8)
  simp only [envAt_vars] at hsub
  have hy := cs_nb hcs hsL
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wNx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf, sb_not, hsub] at hc
    have hne : (g 82).toNat - 8 ≠ 0 := fun he => by simp [he] at hc
    simp only [hne, ↓reduceIte] at hL'
    have hr1 : (g 82).toNat - 8 = ((g 82).toNat - 9) + 1 := by omega
    rw [hr1] at hnd'
    have hsd' := slot_of hnd'
    obtain ⟨b, hbL, o, ho, hab⟩ := slot_blk hsd'
    have g75 : gOf σX7X ((nx 7).envAt r.k g st.data) 75 = BinOp.apply .add .W64 a' (BitVec.ofNat 64 368) := by
      rw [gOf_some rfl]; show BinOp.apply .add .W64 ((nx 7).envAt r.k g st.data |>.load 11 368 8) _ = _
      rw [hld]; rfl
    have e82 : (gOf σX7X ((nx 7).envAt r.k g st.data) 82).toNat = (g 82).toNat - 8 := by
      rw [gOf_some rfl]; exact dec8_toNat h8
    have hk : ∀ q, q ≠ 75 → q ≠ 82 → gOf σX7X ((nx 7).envAt r.k g st.data) q = g q := fun q a e =>
      gOf_none (by simp [σX7X, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr e])
    refine .done _ (.inl ⟨_, edge2 (B := nx 0) (σ := σX7X) (n1 := 8) (n2 := 464) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_nx7_nx (by decide) (l1 := (nx 7).dirty ++ []) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_nx7_nx rfl (cs_rt hcs) rfl ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ rfl (cs_nb hcs hbL) hy (o1 := o) (o2 := 0) ⟨by decide, ho⟩
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ (by rw [g75, ← hab])
      (by rw [hk 84 (by decide) (by decide), hb.2.2.2.2.1]; simp [BTree.Step.blk])
      (bd79 rfl (by rw [hk 79 (by decide) (by decide)]; exact h79n))
      ⟨live, baseN_keep hb (cs_none hr hS hA rfl hcs hm ww_nx7_0 fun j hj =>
          gOf_none (vg_none (by decide) j hj)) (fun q hq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hk _ (by decide) (by decide)),
        by rw [e82]; omega, by rw [e82]; omega,
        by
          simp only [↓reduceIte]
          rw [e82, g75, hr1]
          exact hsd'⟩,
      by rw [e82]; omega⟩)
  · simp only [CondsOk, AllOf, sb_not, hsub] at hc
    have h0 : (g 82).toNat - 8 = 0 := of_decide_eq_true (bnf hc.1)
    rw [h0] at hnd'
    obtain ⟨hfe, hcL⟩ := ProverAsm.Bus.X64.BTree.nodeD_zero hnd'
    have g75 : gOf σX7S ((nx 7).envAt r.k g st.data) 75 = a' := by rw [gOf_some rfl]; exact hld
    have hk : ∀ q, q ≠ 75 → q ≠ 76 → gOf σX7S ((nx 7).envAt r.k g st.data) q = g q := fun q a e =>
      gOf_none (by simp [σX7S, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr e])
    refine .done _ (.inr ⟨_, edge2 (B := Coll.st) (σ := σX7S) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_nx7_st (by decide) (l1 := (nx 7).dirty ++ []) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_nx7_st rfl (cs_rt hcs) rfl ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ rfl (cs_nb hcs hcL) hy (o1 := 0) (o2 := 0) ⟨by decide, by simp [progGeom]⟩
      ⟨by decide, by simp only [BTree.Step.blk, hsz]; omega⟩ (by rw [g75]; simp)
      (by rw [hk 84 (by decide) (by decide), hb.2.2.2.2.1]; simp [BTree.Step.blk])
      (st_bd (by rw [hk 79 (by decide) (by decide)]; exact h79n))
      ⟨live, cs_none hr hS hA rfl hcs hm ww_nx7_1 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hb.2.1 (hk 74 (by decide) (by decide)) (hk 78 (by decide) (by decide)), hb.2.2.1,
        by rw [hk 84 (by decide) (by decide)]; exact hb.2.2.2.2.1,
        by rw [hk 79 (by decide) (by decide)]; exact hb.2.2.2.2.2.2,
        by rw [g75, hfe], by rw [gOf_some rfl, hfe]; rfl⟩⟩)

/-- **The descent by eight, to the entry.** -/
theorem nx_run (hr : r.Ok rt S) (hS : fsz ≤ S) : ∀ n, ∀ g st, (g 82).toNat = n →
    r.At S (nx 0) (PNx rt r cj t hh D k pre s post 0) g st →
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S Coll.st (PSt rt r cj t hh D k pre s post) g' st')
      st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    have key : ∀ m j, 1 ≤ j → j + m = 7 → ∀ g1 st1,
        r.At S (nx j) (PNx rt r cj t hh D k pre s post j) g1 st1 → g1 82 = g 82 →
        Eventually (step1 Host.exe)
          (fun st' => ∃ g', r.At S Coll.st (PSt rt r cj t hh D k pre s post) g' st') st1 := by
      intro m
      induction m with
      | zero =>
        intro j _ hj g1 st1 hA1 he
        obtain rfl : j = 7 := by omega
        refine Eventually.bind (nx7_step hr hS hA1) fun st2 h2 => ?_
        rcases h2 with ⟨g2, hA2, hlt⟩ | h
        · exact ih _ (by rw [he, hn] at hlt; exact hlt) g2 st2 rfl hA2
        · exact .done _ h
      | succ m ihm =>
        intro j h1 hj g1 st1 hA1 he
        refine Eventually.bind (nx_mid hr hS h1 (by omega) hA1) fun st2 ⟨g2, hA2, he2⟩ => ?_
        exact ihm (j + 1) (by omega) (by omega) g2 st2 hA2 (he2.trans he)
    refine Eventually.bind (nx0_step hr hS hA) fun st1 ⟨g1, hA1, he1⟩ => ?_
    exact key 6 1 le_rfl rfl g1 st1 hA1 he1

/-- **The descent a step at a time, to the entry.** -/
theorem nr_run (hr : r.Ok rt S) (hS : fsz ≤ S) : ∀ m, ∀ g st, (g 82).toNat - (g 83).toNat = m →
    r.At S nr (PNr rt r cj t hh D k pre s post) g st →
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S Coll.st (PSt rt r cj t hh D k pre s post) g' st')
      st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g st hm hA
    refine Eventually.bind (nr_step hr hS hA) fun st2 h2 => ?_
    rcases h2 with ⟨g2, hA2, hlt⟩ | h | ⟨g2, hA2⟩
    · exact ih _ (by omega) g2 st2 rfl hA2
    · exact .done _ h
    · exact nx_run hr hS _ g2 st2 rfl hA2

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
