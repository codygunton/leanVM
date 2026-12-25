module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CLoopKit

/-!
# `Program::new`'s collect: the front's leaf

At the front edge's leaf, the first (`rt`) or after `k` entries (`hd`), its key count decides
(`leaf_facts`): an entry after the edge is the next entry, in the leaf (`pre = []`, to `st`);
otherwise the front climbs out (`cl`, the path's node `0`). At `hd` the panic at `.LBB188_346`
(the front's tag `0`) is not reached (`Tag`), nor the lazy root's descent (R14, the front's leaf, is
not null).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.frontEdge
  BTree.path BTree.stepAt BTree.freedTo BTree.Split BTree.Step BTree.Step.blk)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero gOf_some gOf_none gOf_ptr sb_not envAt_vars)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The entry's bounds -/

/-- `x + 2 x` of an index below `11`. -/
theorem idx3_toNat {x : BitVec 64} (h : x.toNat < 11) :
    (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2))).toNat = 3 * x.toNat := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 11 ∧ x = BitVec.ofNat 64 n := ⟨x.toNat, h, by simp⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide))]
  interval_cases n <;> decide +kernel

/-- **`st`'s bounds**: the entry's index below `11`, three times it below `31`. -/
theorem st_bd [Host] {k : Nat} {g' : Nat → BitVec 64} {d : MachineData}
    (h : (g' 79).toNat < 11) :
    ∀ q ∈ Coll.st.bounds, (q.1.eval (Coll.st.envAt k g' d)).toNat < q.2 := by
  intro q hq
  have hb : Coll.st.bounds = [(.var 79, 11), (idx3S, 31)] := rfl
  rw [hb] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simpa [Sym.eval, envAt_vars] using h
  · show (Sym.eval (Coll.st.envAt k g' d) idx3S).toNat < 31
    show (BinOp.apply .add .W64 (g' 79) (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 2))).toNat < 31
    rw [idx3_toNat h]
    omega

/-! ## The loads at the leaf -/

section
variable [Kraken.Labels] {env : Env}

/-- The leaf's key count test, `x < len`. -/
theorem c_len {x : Sym} {len : Nat} (hl : env.load 11 362 2 = BitVec.ofNat 64 len) (h11 : len ≤ 11) :
    (SBool.cmp .ult .W64 x (.un (.zext .W16) .W32 (.load 11 362 2))).eval env =
      decide ((x.eval env).toNat < len) := by
  rw [c_ult]
  have hv : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h11 (by decide))]
  simp only [Sym.eval, hl, zext16_eval (show (BitVec.ofNat 64 len).toNat < 2 ^ 16 by rw [hv]; omega),
    hv]

/-- A region's base is not `0`. -/
theorem c_ptr0 {b : BitVec 64} {n : Nat} (hq : env.regions[11]? = some (b, n)) (h0 : b ≠ 0) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.ptr 11 0) (.ptr 11 0)) (.lit 0)).eval env = false := by
  rw [c_zero]
  refine decide_eq_false fun he => h0 ?_
  have : (Sym.ptr 11 0).eval env = b := by
    simp only [Sym.eval]; rw [Env.base_eq hq]; simp
  rw [this] at he
  exact BitVec.eq_of_toNat_eq he

end

/-! ## The front's step -/

section
variable [Host] (rt : Runtime) (S : Nat) (r : Run) (cj : Nat)

/-- **After the front's leaf**: the entry in the leaf (`st`), or the climb (`cl`) from its node
`0`. -/
def EntryAt (t : PNode) (hh : Nat) (D : DataMem) (k : Nat) (st : MachineState) : Prop :=
  (∃ g pre s post, r.At S Coll.st (PSt rt r cj t hh D k pre s post) g st) ∨
    (∃ g pre s post, r.At S cl (PCl rt r cj t hh D k pre s post 0) g st)

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {cj : Nat}

omit [Host] in
theorem freedTo0 {t : PNode} {k : Nat} : BTree.freedTo progGeom t k 0 = [] := by
  simp [BTree.freedTo]

/-- **The front's leaf**, the path's node `0`, with its facts at a cut whose region `11` is it. -/
theorem front_leaf {t : PNode} {hh : Nat} {D : DataMem} {k : Nat} {live : List HeapBlock}
    {g : Nat → BitVec 64} {d : MachineData} (hcs : CS rt r cj t hh D k [] live g d)
    (hk : k < t.count) {A : Cut2} {kk : Nat}
    (h11 : (A.regions g)[11]? = some ((BTree.frontEdge t k).1, 368)) :
    ∃ pre s post, BTree.Split progGeom D t hh k pre s post ∧
      BTree.Live (BTree.restBlocks progGeom t k) [] (BTree.stepAt progGeom t k 0).blk ∧
      (BTree.stepAt progGeom t k 0).addr = (BTree.frontEdge t k).1 ∧
      (BTree.stepAt progGeom t k 0).idx = (BTree.frontEdge t k).2 ∧
      (BTree.stepAt progGeom t k 0).size = 368 ∧
      (A.envAt kk g d).load 11 362 2 = BitVec.ofNat 64 (BTree.stepAt progGeom t k 0).len ∧
      (BTree.stepAt progGeom t k 0).len ≤ 11 ∧
      ((BTree.stepAt progGeom t k 0).idx < (BTree.stepAt progGeom t k 0).len →
        pre = [] ∧ s = BTree.stepAt progGeom t k 0) ∧
      ((BTree.stepAt progGeom t k 0).len ≤ (BTree.stepAt progGeom t k 0).idx → pre ≠ []) ∧
      (BTree.frontEdge t k).1 ≠ 0 := by
  obtain ⟨pre, s, post, hsp⟩ := cs_split hcs hk
  obtain ⟨ha0, hi0, hs0, -, -, hlt, hge⟩ := ProverAsm.Bus.X64.BTree.leaf_facts (cs_front hcs) hsp
  have hlen0 := (step0 (cs_front hcs)).1
  have hL0 := p_live hcs (j := 0) (i := 0) freedTo0.symm le_rfl hlen0
  rw [← ha0] at h11
  obtain ⟨hl, h11', -⟩ := p_len hcs (jf := 0) (j := 0) freedTo0.symm le_rfl hlen0 (kk := kk) h11
  exact ⟨pre, s, post, hsp, hL0, ha0, hi0, hs0, hl, h11', hlt, hge, ha0 ▸ live_ne0 hcs hL0⟩

omit [Host] in
/-- `Hd1` across ghosts that keep `74` and set `78` to `78 - 1`, from `count - k`. -/
theorem hd1_dec {t : PNode} {k : Nat} {g g' : Nat → BitVec 64} (hk : k < t.count)
    (h74 : g' 74 = BitVec.ofNat 64 k)
    (h78 : g' 78 = BinOp.apply .sub .W64 (g 78) (BitVec.ofNat 64 1))
    (h78' : g 78 = BitVec.ofNat 64 (t.count - k)) : Hd1 t k g' := by
  refine ⟨hk, h74, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, t.count - k = m + 1 := ⟨t.count - k - 1, by omega⟩
  rw [h78, h78', hm, Nat.add_sub_cancel, ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_eq, BitVec.ofNat_add,
    BitVec.add_sub_cancel]

/-- **The first leaf**: its first entry (`st`), or the climb. -/
theorem rt_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S Coll.rt (PRt rt r cj) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ t hh D, EntryAt rt S r cj t hh D 0 st') st := by
  obtain ⟨t, hh, D, live, hcs, hd1, h75, he0⟩ := hA.p
  have h11 : (Coll.rt.regions g)[11]? = some ((BTree.frontEdge t 0).1, 368) := by
    rw [← h75, Cut.regions_get]; rfl
  obtain ⟨pre, s, post, hsp, hL0, ha0, hi0, hs0, hl, h11', hlt, hge, hne0⟩ :=
    front_leaf hcs hd1.1 (kk := r.k) h11
  have hcnd := c_len (env := Coll.rt.envAt r.k g st.data) (x := .lit 0) hl h11'
  have hx : (BTree.stepAt progGeom t 0 0).blk ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
        collNb live t t.count (g 73) := cs_nb hcs hL0
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wRt ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an entry in the leaf
    simp only [CondsOk, AllOf, hcnd, Sym.eval, BitVec.toNat_ofNat, Nat.zero_mod] at hc
    have h0 : 0 < (BTree.stepAt progGeom t 0 0).len := by simpa using hc.1
    have hi00 : (BTree.stepAt progGeom t 0 0).idx = 0 := hi0.trans he0
    obtain ⟨rfl, rfl⟩ := hlt (by omega)
    have hfe := hsp.2.2.2.2.2.1 rfl
    have hg : ∀ q, q ≠ 76 → q ≠ 84 → q ≠ 79 → q ≠ 74 →
        gOf σRSt (Coll.rt.envAt r.k g st.data) q = g q := fun q a b c e =>
      gOf_none (by simp [σRSt, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr e])
    have g75 : gOf σRSt (Coll.rt.envAt r.k g st.data) 75 = (BTree.stepAt progGeom t 0 0).addr := by
      rw [hg 75 (by decide) (by decide) (by decide) (by decide), h75, ha0]
    have g84 : gOf σRSt (Coll.rt.envAt r.k g st.data) 84 = (BTree.stepAt progGeom t 0 0).addr := by
      rw [gOf_ptr rfl (by rw [← ha0] at h11; exact h11)]
    have g79 : gOf σRSt (Coll.rt.envAt r.k g st.data) 79 = BitVec.ofNat 64 0 := by
      rw [gOf_some rfl]; rfl
    refine .done _ ⟨t, hh, D, .inl ⟨_, [], _, post, edge2 (B := Coll.st) (σ := σRSt) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_rt_st (by decide) (l1 := Coll.rt.dirty ++ [(0, 0, fsz)]) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_rt_st rfl (cs_rt hcs) rfl
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl hx hx (o1 := 0) (o2 := 0)
      ⟨by decide, by simp only [BTree.Step.blk, hs0]; omega⟩
      ⟨by decide, by simp only [BTree.Step.blk, hs0]; omega⟩
      (by rw [g75]; simp [BTree.Step.blk]) (by rw [g84]; simp [BTree.Step.blk])
      (st_bd (by rw [g79]; decide))
      ⟨live, cs_frame hr hS hA rfl hcs hm ww_rt0 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hd1 (by rw [gOf_some rfl, hd1.2.1]; rfl) (hg 78 (by decide) (by decide)
          (by decide) (by decide)), hsp, g84, by rw [g79, hi00], by rw [g75, hfe],
        by rw [gOf_some rfl, hfe, hi00]; rfl⟩⟩⟩
  · -- the climb
    simp only [CondsOk, AllOf, hcnd, Sym.eval, BitVec.toNat_ofNat, Nat.zero_mod] at hc
    have h0 : (BTree.stepAt progGeom t 0 0).len = 0 := by simpa using hc.1
    have hpre := hge (by omega)
    have hg : ∀ q, q ≠ 81 → q ≠ 74 → gOf σRCl (Coll.rt.envAt r.k g st.data) q = g q := fun q a b =>
      gOf_none (by simp [σRCl, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b])
    have g75 : gOf σRCl (Coll.rt.envAt r.k g st.data) 75 = (BTree.stepAt progGeom t 0 0).addr := by
      rw [hg 75 (by decide) (by decide), h75, ha0]
    have hreg := one_reg (B := cl) rfl rfl (g' := gOf σRCl (Coll.rt.envAt r.k g st.data)) hx
      (by decide) (by simp only [BTree.Step.blk, hs0]; omega) g75
    refine .done _ ⟨t, hh, D, .inr ⟨_, pre, s, post, next_c (B := cl) (σ := σRCl) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_rt_cl (keys_none (by decide))
      (l1 := Coll.rt.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm cov_rt_cl rfl
      (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2 (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨live, by rw [freedTo0]; exact cs_frame hr hS hA rfl hcs hm ww_rt1 fun j hj =>
          gOf_none (vg_none (by decide) j hj),
        hd1_keep hd1 (by rw [gOf_some rfl, hd1.2.1]; rfl) (hg 78 (by decide) (by decide)),
        hsp, List.length_pos_of_ne_nil hpre, g75, by rw [gOf_some rfl]; rfl⟩⟩⟩

/-- **The loop's head after `k ≥ 1` entries**: the next entry in the front's leaf (`st`), or the
climb. `.LBB188_346` and the lazy root's descent are not reached. -/
theorem hd_step (hr : r.Ok rt S) (hS : fsz ≤ S) {t : PNode} {hh : Nat} {D : DataMem} {k : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S hd (PHd rt r cj t hh D k) g st) :
    Eventually (step1 Host.exe) (EntryAt rt S r cj t hh D k) st := by
  obtain ⟨live, hcs, hk0, hk, h74, h78, h75, h76, htag⟩ := hA.p
  have h11 : (hd.regions g)[11]? = some ((BTree.frontEdge t k).1, 368) := by
    rw [← h75, Cut.regions_get]; rfl
  obtain ⟨pre, s, post, hsp, hL0, ha0, hi0, hs0, hl, h11', hlt, hge, hne0⟩ :=
    front_leaf hcs hk (kk := r.k) h11
  have hcnd := c_len (env := hd.envAt r.k g st.data) (x := .var 76) hl h11'
  have hp0 := c_ptr0 (env := hd.envAt r.k g st.data) h11 hne0
  have hidx : (g 76).toNat = (BTree.stepAt progGeom t k 0).idx := by
    obtain ⟨-, -, hidx⟩ := p_len hcs (jf := 0) (j := 0) freedTo0.symm le_rfl (step0 (cs_front hcs)).1
      (kk := r.k) (by rw [ha0]; exact h11)
    rw [h76, ← hi0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hidx h11')
      (by decide))]
  simp only [Sym.eval, envAt_vars, hidx] at hcnd
  have hx : (BTree.stepAt progGeom t k 0).blk ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
        collNb live t t.count (g 73) := cs_nb hcs hL0
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wHd
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `.LBB188_346`: the tag is set
    simp only [CondsOk, AllOf, tag_test htag] at hc
    cases hc.1
  · simp [CondsOk, AllOf, hp0] at hc
  · simp [CondsOk, AllOf, hp0] at hc
  · simp [CondsOk, AllOf, hp0] at hc
  · simp [CondsOk, AllOf, hp0] at hc
  · -- the climb
    simp only [CondsOk, AllOf, sb_not, hcnd] at hc
    have hge' : (BTree.stepAt progGeom t k 0).len ≤ (BTree.stepAt progGeom t k 0).idx := by
      simpa using hc.1
    have hpre := hge hge'
    have hg : ∀ q, q ≠ 81 → q ≠ 78 → gOf σHCl (hd.envAt r.k g st.data) q = g q := fun q a b =>
      gOf_none (by simp [σHCl, σH0, List.lookup_cons, beq_eq_false_iff_ne.mpr a,
        beq_eq_false_iff_ne.mpr b])
    have g75 : gOf σHCl (hd.envAt r.k g st.data) 75 = (BTree.stepAt progGeom t k 0).addr := by
      rw [hg 75 (by decide) (by decide), h75, ha0]
    have hreg := one_reg (B := cl) rfl rfl (g' := gOf σHCl (hd.envAt r.k g st.data)) hx
      (by decide) (by simp only [BTree.Step.blk, hs0]; omega) g75
    refine .done _ (.inr ⟨_, pre, s, post, next_c (B := cl) (σ := σHCl) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_h_cl (keys_none (by decide))
      (l1 := hd.dirty ++ [(0, 0, fsz)]) (l2 := []) (List.append_nil _).symm cov_h_cl rfl
      (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2 (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨live, by rw [freedTo0]; exact cs_frame hr hS hA rfl hcs hm ww_h4 fun j hj =>
          gOf_none (vg_none (by decide) j hj),
        hd1_dec hk (by rw [hg 74 (by decide) (by decide)]; exact h74) (by rw [gOf_some rfl]; rfl) h78,
        hsp, List.length_pos_of_ne_nil hpre, g75, by rw [gOf_some rfl]; rfl⟩⟩)
  · -- the next entry in the leaf
    simp only [CondsOk, AllOf, sb_not, hcnd] at hc
    have hlt' : (BTree.stepAt progGeom t k 0).idx < (BTree.stepAt progGeom t k 0).len := by
      simpa using hc.1
    obtain ⟨rfl, rfl⟩ := hlt hlt'
    have hfe := hsp.2.2.2.2.2.1 rfl
    have hg : ∀ q, q ≠ 76 → q ≠ 84 → q ≠ 79 → q ≠ 78 →
        gOf σHSt (hd.envAt r.k g st.data) q = g q := fun q a b c e =>
      gOf_none (by simp [σHSt, σH0, List.lookup_cons, beq_eq_false_iff_ne.mpr a,
        beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr e])
    have g75 : gOf σHSt (hd.envAt r.k g st.data) 75 = (BTree.stepAt progGeom t k 0).addr := by
      rw [hg 75 (by decide) (by decide) (by decide) (by decide), h75, ha0]
    have g84 : gOf σHSt (hd.envAt r.k g st.data) 84 = (BTree.stepAt progGeom t k 0).addr := by
      rw [gOf_ptr rfl (by rw [← ha0] at h11; exact h11)]
    have g79 : gOf σHSt (hd.envAt r.k g st.data) 79 = BitVec.ofNat 64 (BTree.stepAt progGeom t k 0).idx := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [h76, hi0]
    have hidx11 : (BTree.stepAt progGeom t k 0).idx < 11 := by omega
    have g79n : (gOf σHSt (hd.envAt r.k g st.data) 79).toNat < 11 := by
      rw [g79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx11 (by decide))]; exact hidx11
    refine .done _ (.inl ⟨_, [], _, post, edge2 (B := Coll.st) (σ := σHSt) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_h_st (by decide) (l1 := hd.dirty ++ [(0, 0, fsz)]) (l2 := [])
      (fun _ h => List.mem_append_left _ h) cov_h_st rfl (cs_rt hcs) rfl
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ rfl hx hx (o1 := 0) (o2 := 0)
      ⟨by decide, by simp only [BTree.Step.blk, hs0]; omega⟩
      ⟨by decide, by simp only [BTree.Step.blk, hs0]; omega⟩
      (by rw [g75]; simp [BTree.Step.blk]) (by rw [g84]; simp [BTree.Step.blk]) (st_bd g79n)
      ⟨live, cs_frame hr hS hA rfl hcs hm ww_h5 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_dec hk (by rw [hg 74 (by decide) (by decide) (by decide) (by decide)]; exact h74)
          (by rw [gOf_some rfl]; rfl) h78, hsp, g84, g79, by rw [g75, hfe],
        by
          rw [gOf_some rfl, hfe]
          show BinOp.apply .add .W64 (g 76) (BitVec.ofNat 64 1) = _
          rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, h76, hi0]
          exact (BitVec.ofNat_add _ _).symm⟩⟩)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
