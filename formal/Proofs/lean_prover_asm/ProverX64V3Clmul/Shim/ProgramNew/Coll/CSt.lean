module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CDescN

/-!
# `Program::new`'s collect: the entry moved into the `Vec`

At the entry (`st`), its value's capacity is below `2^63`, never `-1`: the panic path at
`.LBB188_268` (an `Option<Vec<u16>>`'s `None`, the drop of the rest of the map, `.LBB188_336`'s
and `.LBB188_347`'s panics behind it) is not reached. The entry's key and value are stored at the
`Vec`'s slot `k` (`st2`), then the loop's head with `k + 1` entries moved, or, the last one moved,
the front's path freed (`z`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.frontEdge
  BTree.path BTree.stepAt BTree.freedTo BTree.Split BTree.Step BTree.Step.blk)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero gOf_some gOf_none gOf_ptr sb_not envAt_vars add_eq
  usize_wrote)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- `8 x` of an index below `11`. -/
theorem idx8_toNat {x : BitVec 64} (h : x.toNat < 11) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 11 ∧ x = BitVec.ofNat 64 n := ⟨x.toNat, h, by simp⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide))]
  interval_cases n <;> decide +kernel

/-- `24 x` of an index below `11`, as `(x + 2 x) 8`. -/
theorem idx24 {x : BitVec 64} (h : x.toNat < 11) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8) = BitVec.ofNat 64 (24 * x.toNat) := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n < 11 ∧ x = BitVec.ofNat 64 n := ⟨x.toNat, h, by simp⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide))]
  interval_cases n <;> decide +kernel

/-- A capacity below `2^63` is not `-1`. -/
theorem cap_ne {v : Nat} (h : v < 2 ^ 63) :
    BitVec.ofNat 64 v ≠ BitVec.ofNat 64 18446744073709551615 := fun he => by
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)),
    Nat.mod_eq_of_lt (by decide)] at this
  rw [this] at h
  exact absurd h (by decide)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem}
  {k : Nat} {pre : List BTree.Step} {s : BTree.Step} {post : List BTree.Step}

/-- **A load of a `usize` at `o'` of a region inside a live block.** -/
theorem cs_load_off {F live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hcs : CS rt r cj t hh D k F live g d) {b : HeapBlock}
    (hb : BTree.Live (BTree.restBlocks progGeom t k) F b) {A : Cut2} {kk q n o o' v : Nat}
    {a : BitVec 64} (hq : (A.regions g)[q]? = some (a, n)) (ha : a = b.1 + BitVec.ofNat 64 o)
    (ho : o + o' + 8 ≤ b.2) (hu : UsizeAt D (off b.1 (o + o')) v) :
    (A.envAt kk g d).load q o' 8 = BitVec.ofNat 64 v := by
  refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize ?_
  rw [Env.base_eq (env := A.envAt kk g d) hq, ha, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hcs.2.2.2.2.2.2.1 b ((hcs.2.2.2.2.2.1 b).mpr hb) _ (by omega)

/-- **The entry's value** in the map's memory at `coll`, at its index in `s`. -/
theorem entry_val {live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g d) (hk : k < t.count)
    (hsp : BTree.Split progGeom D t hh k pre s post) :
    ∃ v, t.entries[k]? = some v ∧ ValAt D s.addr s.idx v := by
  obtain ⟨v, hv, -, hva⟩ := val_at t hh none k hcs.2.1 hk
  rw [hsp.2.2.2.1] at hva
  exact ⟨v, hv, hva⟩

/-- **The front's leaf after the entry** (ghost `75`) is live, a leaf. -/
theorem front_next {live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g d) (hk : k < t.count)
    (hsp : BTree.Split progGeom D t hh k pre s post) (h75 : g 75 = (BTree.frontEdge t (k + 1)).1) :
    ∃ x, BTree.Live (BTree.restBlocks progGeom t k) (pre.map BTree.Step.blk) x ∧ x.1 = g 75 ∧
      368 ≤ x.2 := by
  have hF := frontAt_all (shapeAt_of_pshape t hh none hcs.2.1) (k + 1) hk
  obtain ⟨h0, ha0, -, hs0⟩ := step0 hF
  have hm := ProverAsm.Bus.X64.BTree.path_sub t (k + 1) _ (by
    rw [ProverAsm.Bus.X64.BTree.pathBlocks_eq]; exact List.mem_map_of_mem (step_mem h0))
  exact ⟨_, ((next_live hcs hk hsp).1 _).mpr hm, by simp only [BTree.Step.blk]; rw [ha0, h75],
    by simp only [BTree.Step.blk]; omega⟩

/-- **The entry**: its value's capacity loaded, `.LBB188_268` not reached; the `Vec`'s slot. -/
theorem st_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S Coll.st (PSt rt r cj t hh D k pre s post) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S st2 (PSt2 rt r cj t hh D k pre s post) g' st')
      st := by
  obtain ⟨live, hcs, hd1, hsp, h84, h79, h75, h76⟩ := hA.p
  obtain ⟨hsL, hlt, hl11, hssz, -, -⟩ := s_facts hcs hsp
  obtain ⟨v, hv, hk0, hk8, hk16, hk24, hle, hcap⟩ := entry_val hcs hd1.1 hsp
  have hs11 : s.idx < 11 := by omega
  have h79n : (g 79).toNat = s.idx := by
    rw [h79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hs11 (by decide))]
  have h12 : (Coll.st.regions g)[12]? = some (s.blk.1, 368) := by
    rw [Cut.regions_get]; show some (g 84, 368) = _; rw [h84]; rfl
  have hcapL : (Coll.st.envAt r.k g st.data).load 12 (96 + 24 * s.idx) 8 = BitVec.ofNat 64 v.2.1 :=
    cs_load hcs hsL h12 (by simp only [BTree.Step.blk]; omega) hk8
  have hidx : (Sym.eval (Coll.st.envAt r.k g st.data)
      (.bin .mul .W64 (.bin .add .W64 (.var 79) (.bin .mul .W64 (.var 79) (.lit 2))) (.lit 8))) =
      BitVec.ofNat 64 (24 * s.idx) := by
    show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 79) (BinOp.apply .mul .W64 (g 79)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
    rw [idx24 (by omega), h79n]
  have hcapX : (Sym.loadx 12 96 (.bin .mul .W64 (.bin .add .W64 (.var 79)
      (.bin .mul .W64 (.var 79) (.lit 2))) (.lit 8)) 8).eval (Coll.st.envAt r.k g st.data) =
      BitVec.ofNat 64 v.2.1 := by
    show (Coll.st.envAt r.k g st.data).load 12 (96 + (Sym.eval _ _).toNat) 8 = _
    rw [hidx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hcapL]
  have hcnd : (SBool.cmp .eq .W64 (.loadx 12 96 (.bin .mul .W64 (.bin .add .W64 (.var 79)
      (.bin .mul .W64 (.var 79) (.lit 2))) (.lit 8)) 8) (.lit 18446744073709551615)).eval
      (Coll.st.envAt r.k g st.data) = false := by
    rw [c_eq, hcapX]
    exact decide_eq_false (cap_ne hcap)
  have h11 : (Coll.st.regions g)[11]? = some (g 75, 368) := by rw [Cut.regions_get]; rfl
  have hcnt := hcs.2.2.2.1
  have hkc := hd1.1
  have hidx' : (Sym.eval (Coll.st.envAt r.k g st.data) (.bin .mul .W64 idx3S (.lit 8))) =
      BitVec.ofNat 64 (24 * s.idx) := hidx
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wSt ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `.LBB188_268`: the capacity is below `2^63`
    simp only [CondsOk, AllOf, hcnd] at hc
    cases hc.1
  · -- the `Vec`'s slot
    have hk : ∀ q, q ≠ 86 → q ≠ 87 → q ≠ 85 → gOf σSt (Coll.st.envAt r.k g st.data) q = g q :=
      fun q a b c => gOf_none (by simp [σSt, List.lookup_cons, beq_eq_false_iff_ne.mpr a,
        beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c])
    have g86 : gOf σSt (Coll.st.envAt r.k g st.data) 86 = BitVec.ofNat 64 v.2.1 := by
      rw [gOf_some rfl]; exact hcapX
    have g87 : gOf σSt (Coll.st.envAt r.k g st.data) 87 = s.addr + BitVec.ofNat 64 (96 + 24 * s.idx) := by
      rw [gOf_some rfl]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BinOp.apply .add .W64 ((Sym.ptr 12 0).eval _)
        (Sym.eval _ _)) = _
      have hp : (Sym.ptr 12 0).eval (Coll.st.envAt r.k g st.data) = s.addr := by
        simp only [Sym.eval]; rw [Env.base_eq h12]; simp [BTree.Step.blk]
      rw [hp, hidx', add_eq, add_eq, BitVec.ofNat_add]
      ac_rfl
    have hk74 : (g 74).toNat = k := by
      rw [hd1.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g85 : gOf σSt (Coll.st.envAt r.k g st.data) 85 = g 73 + BitVec.ofNat 64 (32 * k) := by
      rw [gOf_some rfl]
      show BinOp.apply .add .W64 (g 73) (BinOp.apply .shl .W64 (g 74) (BitVec.ofNat 64 5)) = _
      rw [hd1.2.1, shl5 (by omega), add_eq]
    -- the regions
    have hc0 : t.count ≠ 0 := by have := hd1.1; omega
    have hxv := vec_mem (live := live) (t := t) (buf := g 73) hc0
    have hxv2 : (g 73, 32 * t.count) ∈ t.entries.flatMap valBlock ++ vecBlock 32 t.count (g 73).toNat := by
      have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) (cap := t.count) hc0
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact List.mem_append_right _ this
    have hrt := cs_rt hcs
    have hxvn : (g 73, 32 * t.count) ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
          collNb live t t.count (g 73) := List.mem_append_right _ hxv
    have hfront := front_next hcs hd1.1 hsp h75
    obtain ⟨xf, hxfL, hxf1, hxf2⟩ := hfront
    have hxf := cs_nb hcs hxfL
    have hy := cs_nb hcs hsL
    have hndc : (collNb live t t.count (g 73)).Nodup := by
      obtain ⟨-, σ, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt
      exact (List.nodup_append.mp hnd).2.1
    have hvl : ∀ x ∈ live, (g 73, 32 * t.count) ≠ x := fun x hx he =>
      (List.nodup_append.mp hndc).2.2 x hx _ hxv2 he.symm
    have hvx := hvl xf ((hcs.2.2.2.2.2.1 xf).mpr hxfL)
    have hvy := hvl s.blk ((hcs.2.2.2.2.2.1 _).mpr hsL)
    have hnwv : (g 73).toNat + 32 * t.count < 2 ^ 64 := by
      obtain ⟨-, -, -, -, -, -, h⟩ := nb_facts hrt hxvn; exact h
    have hap : ∀ y ∈ (g 31, 128 * r.prog.length) :: bytecodeBlocks st.data.dmem (nBlk r.prog.length)
        (g 65).toNat cj ++ collNb live t t.count (g 73), y ≠ (g 73, 32 * t.count) → ∀ o n, o + n ≤ y.2 →
        Apart (g 73 + BitVec.ofNat 64 (32 * k)) 32 (y.1 + BitVec.ofNat 64 o) n := by
      intro y hyn hne o n hon
      have h1 := nb_apart hrt hxvn hyn (Ne.symm hne)
      have hnwy : y.1.toNat + y.2 < 2 ^ 64 := by obtain ⟨-, -, -, -, -, -, h⟩ := nb_facts hrt hyn; exact h
      have h2 := apart_sub h1 (o := 32 * k) (n := 32) (by have := hd1.1; simp only; omega) hnwv
      exact ProverAsm.Bus.X64.BTree.apart_symm
        (apart_sub (ProverAsm.Bus.X64.BTree.apart_symm h2) hon hnwy)
    have e75 : gOf σSt (Coll.st.envAt r.k g st.data) 75 = xf.1 + BitVec.ofNat 64 0 := by
      rw [hk 75 (by decide) (by decide) (by decide), ← hxf1]; simp
    have e84 : gOf σSt (Coll.st.envAt r.k g st.data) 84 = s.blk.1 + BitVec.ofNat 64 0 := by
      rw [hk 84 (by decide) (by decide) (by decide), h84]; simp [BTree.Step.blk]
    have e87 : gOf σSt (Coll.st.envAt r.k g st.data) 87 = s.blk.1 + BitVec.ofNat 64 (96 + 24 * s.idx) :=
      g87
    have a0 : Apart (gOf σSt (Coll.st.envAt r.k g st.data) 85) 32
        (gOf σSt (Coll.st.envAt r.k g st.data) 75) 368 := by
      rw [g85, e75]; exact hap xf hxf (Ne.symm hvx) 0 368 (by omega)
    have a1 : Apart (gOf σSt (Coll.st.envAt r.k g st.data) 85) 32
        (gOf σSt (Coll.st.envAt r.k g st.data) 84) 368 := by
      rw [g85, e84]; exact hap _ hy (Ne.symm hvy) 0 368 (by simp only [BTree.Step.blk]; omega)
    have a2 : Apart (gOf σSt (Coll.st.envAt r.k g st.data) 85) 32
        (gOf σSt (Coll.st.envAt r.k g st.data) 87) 24 := by
      rw [g85, e87]
      exact hap _ hy (Ne.symm hvy) _ 24 (by simp only [BTree.Step.blk]; omega)
    have hreg := regs_of (B := st2) (L := [(75, 368), (84, 368), (87, 24), (85, 32)]) rfl
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        have : st2.born = [11, 12, 13, 14] := rfl
        rw [this]; interval_cases i <;> decide)
      (g' := gOf σSt (Coll.st.envAt r.k g st.data)) (nb := (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ collNb live t t.count (g 73))
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · exact ⟨by simp, xf, hxf, 0, by simp; omega, by simpa using e75⟩
        · exact ⟨by simp, s.blk, hy, 0, by simp [BTree.Step.blk]; omega, by simpa using e84⟩
        · exact ⟨by simp, s.blk, hy, 96 + 24 * s.idx, by simp [BTree.Step.blk]; omega, by simpa using e87⟩
        · exact ⟨by simp, _, hxvn, 32 * k, by simp; omega, by simpa using g85⟩)
      (fun i i2 hi hi2 hne hro => by
        simp only [List.length_cons, List.length_nil] at hi hi2
        have hro' : st2.ro = roBase ++ [11, 12, 13] := rfl
        rw [hro'] at hro
        interval_cases i <;> interval_cases i2 <;> first
          | (exfalso; revert hro hne; decide)
          | exact a0 | exact a1 | exact a2
          | exact ProverAsm.Bus.X64.BTree.apart_symm a0
          | exact ProverAsm.Bus.X64.BTree.apart_symm a1
          | exact ProverAsm.Bus.X64.BTree.apart_symm a2)
    refine .done _ ⟨_, next_c (B := st2) (σ := σSt) hr hS hA (by decide +kernel) (by decide +kernel) hm
      hpc e_st_st2 (keys_none (by decide)) (l1 := Coll.st.dirty ++ [(0, 0, fsz)]) (l2 := [])
      (List.append_nil _).symm cov_st_st2 rfl hrt hreg.1 hreg.2.1 hreg.2.2 ?_ ?_
      ⟨live, cs_frame hr hS hA rfl hcs hm ww_st1 fun j hj => gOf_none (vg_none (by decide) j hj),
        hd1_keep hd1 (hk 74 (by decide) (by decide) (by decide)) (hk 78 (by decide) (by decide) (by decide)),
        hsp, by rw [hk 84 (by decide) (by decide) (by decide)]; exact h84,
        by rw [hk 79 (by decide) (by decide) (by decide)]; exact h79,
        by rw [hk 75 (by decide) (by decide) (by decide)]; exact h75,
        by rw [hk 76 (by decide) (by decide) (by decide)]; exact h76,
        by rw [g86]; simp [List.getD_eq_getElem?_getD, hv], g87,
        by rw [g85, hk 73 (by decide) (by decide) (by decide)]⟩⟩
    · intro q hq
      have ha : st2.aliases = [(slotS, 14, 0)] := rfl
      rw [ha, List.mem_singleton] at hq
      subst hq
      rw [Env.base_eq (n := 32) (show (st2.regions (gOf σSt (Coll.st.envAt r.k g st.data)))[14]? =
        some (gOf σSt (Coll.st.envAt r.k g st.data) 85, 32) by rw [Cut.regions_get]; rfl)]
      rw [g85, show BitVec.ofInt 64 ((0 : Int)) = 0#64 from rfl, BitVec.add_zero]
      show BinOp.apply .add .W64 (gOf σSt (Coll.st.envAt r.k g st.data) 73)
        (BinOp.apply .shl .W64 (gOf σSt (Coll.st.envAt r.k g st.data) 74) (BitVec.ofNat 64 5)) = _
      rw [hk 73 (by decide) (by decide) (by decide), hk 74 (by decide) (by decide) (by decide), hd1.2.1,
        shl5 (by omega), add_eq]
    · intro q hq
      have hb : st2.bounds = [(.var 79, 11), alignFactAt 0 (slot 256) 16] := rfl
      rw [hb] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show (gOf σSt (Coll.st.envAt r.k g st.data) 79).toNat < 11
        rw [hk 79 (by decide) (by decide) (by decide)]; omega
      · exact al_frame hr hS (base0_of hA (B := st2) rfl rfl) (by decide) (by decide)


omit [Host] in
/-- A byte of the slot `k` of a buffer is a byte of the buffer. -/
theorem inRange_slot {buf a : BitVec 64} {L k : Nat} (hnw : NoWrap buf (32 * L)) (hk : k < L)
    (h : InRange (buf + BitVec.ofNat 64 (32 * k)) 32 a) : InRange buf (32 * L) a := by
  have hnw2 : NoWrap (buf + BitVec.ofNat 64 (32 * k)) 32 := by
    unfold NoWrap at hnw ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨j, hj, rfl⟩ := off_of_inRange hnw2 h
  rw [inRange_iff hnw]
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] in
/-- A byte of the slot `i < k` is not one of the slot `k`. -/
theorem not_inRange_slot {buf : BitVec 64} {L k i t : Nat} (hnw : NoWrap buf (32 * L)) (hk : k < L)
    (hi : i < k) (ht : t < 32) :
    ¬InRange (buf + BitVec.ofNat 64 (32 * k)) 32 (elemAddr buf.toNat 32 i + BitVec.ofNat 64 t) := by
  intro h
  have hnw2 : NoWrap (buf + BitVec.ofNat 64 (32 * k)) 32 := by
    unfold NoWrap at hnw ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega
  rw [inRange_iff hnw2, elem_byte hnw (by omega) ht] at h
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- **The loop's state after the entry's store**: the slot `k` holding the entry, the live blocks
those after `k + 1` entries, nothing of the path freed. -/
theorem cs_next (hr : r.Ok rt S) {live : List HeapBlock} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hcs : CS rt r cj t hh D k (pre.map BTree.Step.blk) live g d)
    (hk : k < t.count) (hsp : BTree.Split progGeom D t hh k pre s post) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hkp : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a ∨ InRange (g 73 + BitVec.ofNat 64 (32 * k)) 32 a)
    {v : Nat × Nat × Nat × Nat} (hv : t.entries[k]? = some v)
    (hel : ElemAt d'.dmem (elemAddr (g 73).toNat 32 k) v) (hg : ∀ j ∈ vecGhosts, g' j = g j) :
    CS rt r cj t hh D (k + 1) [] live g' d' := by
  have hcs0 := hcs
  obtain ⟨hp, hsh, h77, hL, hk', hlive, hagD, he, hmv, hnw, hnd, hh64⟩ := hcs
  have hrt := cs_rt hcs0
  have hc0 : t.count ≠ 0 := by omega
  have hxv := vec_mem (live := live) (t := t) (buf := g 73) hc0
  have hxv2 : (g 73, 32 * t.count) ∈ t.entries.flatMap valBlock ++ vecBlock 32 t.count (g 73).toNat := by
    have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) (cap := t.count) hc0
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact List.mem_append_right _ this
  have hxvn : (g 73, 32 * t.count) ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ collNb live t t.count (g 73) :=
    List.mem_append_right _ hxv
  have hR' : ∀ a, R a → scratchRet r.m0 S a ∨ InRange (g 73) (32 * t.count) a := fun a ha =>
    (hR a ha).imp id (inRange_slot hnw hk)
  have hndc : (collNb live t t.count (g 73)).Nodup := by
    obtain ⟨-, σ, -, -, -, -, ⟨hnd', -⟩, -, -⟩ := hrt
    exact (List.nodup_append.mp hnd').2.1
  have hag := agree_off hr hrt hxvn hs hR'
  have hrt0 := hrt
  obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, hnf, -⟩ := hrt0
  have hvl : (g 73, 32 * t.count) ∈ σ.live := (how _ hxvn).2.1
  have hnl := next_live hcs0 hk hsp
  refine cs_ghosts hg ⟨phaseG_write hr hp hs hkp hdf fun a ha => (hR' a ha).imp id fun h =>
      ⟨_, hxv, h⟩, hsh, h77, hL, hk, fun b => ?_, fun b hb i hi => ?_, fun i hi => ?_,
    fun i hi => hkp _ (hmv i hi), hnw, hnl.2, hh64⟩
  · rw [hlive, hnl.1]
    simp [BTree.Live]
  · rw [hag b (List.mem_append_right _ (List.mem_append_left _ hb)) (fun he' => ?_) i hi]
    · exact hagD b hb i hi
    · exact (List.nodup_append.mp hndc).2.2 b hb _ hxv2 he'
  · simp only [List.length_take, entries_length] at hi
    rcases Nat.lt_or_ge i k with hik | hik
    · rw [List.getElem_take]
      have h1 := he i (by simp only [List.length_take, entries_length]; omega)
      rw [List.getElem_take] at h1
      refine elemAt_move h1 fun t' ht' => hs _ fun hRa => ?_
      rcases hR _ hRa with h | h
      · refine live_off_stack hr.2 hnf hvl (i := 32 * i + t') (by simp only; omega) ?_
        rw [← Repr.addr_add, ← elemAddr_eq]; exact h
      · exact not_inRange_slot hnw hk hik ht' h
    · have hik' : i = k := by omega
      subst hik'
      rw [List.getElem_take]
      obtain ⟨_, hv'⟩ := List.getElem?_eq_some_iff.mp hv
      rw [hv']; exact hel

/-- **The entry's store**: the next entry's head, or, the last moved, the front's path's end. -/
theorem st2_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S st2 (PSt2 rt r cj t hh D k pre s post) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', r.At S hd (PHd rt r cj t hh D (k + 1)) g' st') ∨
      (∃ g', r.At S z (PZ rt r cj t hh D 0) g' st')) st := by
  obtain ⟨live, hcs, hd1, hsp, h84, h79, h75, h76, h86, h87, h85⟩ := hA.p
  obtain ⟨hsL, hlt, hl11, hssz, -, -⟩ := s_facts hcs hsp
  obtain ⟨v, hv, hk0, hk8, hk16, hk24, hle, hcap⟩ := entry_val hcs hd1.1 hsp
  have hs11 : s.idx < 11 := by omega
  have h79n : (g 79).toNat = s.idx := by
    rw [h79, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hs11 (by decide))]
  have hcnt := hcs.2.2.2.1
  have hk := hd1.1
  have hnw := hcs.2.2.2.2.2.2.2.2.2.1
  -- the leaf's memory
  have h12 : (st2.regions g)[12]? = some (s.blk.1, 368) := by
    rw [Cut.regions_get]; show some (g 84, 368) = _; rw [h84]; rfl
  have h13 : (st2.regions g)[13]? = some (g 87, 24) := by rw [Cut.regions_get]; rfl
  have h14 : (st2.regions g)[14]? = some (g 85, 32) := by rw [Cut.regions_get]; rfl
  have hmem : ∀ {Sy : SState} {d' : MachineData}, Match (st2.envAt r.k g st.data) Sy d' →
      writesWithin Sy [(0, 0, fsz), (14, 0, 32)] = true →
      SameOutside st.data.dmem d'.dmem (InLim (st2.envAt r.k g st.data) [(0, 0, fsz), (14, 0, 32)]) ∧
        Kept st.data.dmem d'.dmem ∧ d'.df = st.data.df := fun hm hw =>
    ⟨hm.sameOutside_within hA.wf hw, hm.kept_ro hA.wf, hm.df⟩
  have hR : ∀ a, InLim (st2.envAt r.k g st.data) [(0, 0, fsz), (14, 0, 32)] a →
      scratchRet r.m0 S a ∨ InRange (g 73 + BitVec.ofNat 64 (32 * k)) 32 a := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl (lim0_scratch hr.2 hS hA rfl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · refine .inr ?_
      replace hb : (st2.regions g)[14]? = some (b, sz) := hb
      rw [h14] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [← h85]
      have hnw85 : NoWrap (g 85) 32 := hA.wf.noWrap 14 _ _ h14
      rw [inRange_iff hnw85]
      simp only at h1 h2
      omega
  -- the slot's entry
  have hslot : ∀ {Sy : SState} {d' : MachineData}, Match (st2.envAt r.k g st.data) Sy d' →
      (∀ t < 8, findWrite 14 (0 + t) Sy.mem =
        some (.loadx 12 8 (.bin .mul .W64 (.var 79) (.lit 8)) 8, t)) →
      (∀ t < 8, findWrite 14 (8 + t) Sy.mem = some (.var 86, t)) →
      (∀ t < 8, findWrite 14 (16 + t) Sy.mem = some (.load 13 8 8, t)) →
      (∀ t < 8, findWrite 14 (24 + t) Sy.mem = some (.load 13 16 8, t)) →
      ElemAt d'.dmem (elemAddr (g 73).toNat 32 k) v := by
    intro Sy d' hm fw_key fw_cap fw_buf fw_len
    have e : elemAddr (g 73).toNat 32 k = off (g 85) 0 := by rw [elemAddr_eq, h85]; simp [off]
    have hidx : (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 8)).toNat = 8 * s.idx := by
      rw [idx8_toNat (by omega), h79n]
    have hkey : (Sym.loadx 12 8 (.bin .mul .W64 (.var 79) (.lit 8)) 8).eval (st2.envAt r.k g st.data) =
        BitVec.ofNat 64 v.1 := by
      show (st2.envAt r.k g st.data).load 12 (8 + (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 8)).toNat) 8 = _
      rw [hidx]
      exact cs_load hcs hsL h12 (by simp only [BTree.Step.blk]; omega) hk0
    have hbuf : (Sym.load 13 8 8).eval (st2.envAt r.k g st.data) = BitVec.ofNat 64 v.2.2.1 :=
      cs_load_off hcs hsL h13 (by rw [h87]; rfl) (by simp only [BTree.Step.blk]; omega)
        (by rw [show 96 + 24 * s.idx + 8 = 104 + 24 * s.idx by omega]; exact hk16)
    have hlen : (Sym.load 13 16 8).eval (st2.envAt r.k g st.data) = BitVec.ofNat 64 v.2.2.2 :=
      cs_load_off hcs hsL h13 (by rw [h87]; rfl) (by simp only [BTree.Step.blk]; omega)
        (by rw [show 96 + 24 * s.idx + 16 = 112 + 24 * s.idx by omega]; exact hk24)
    have hcapE : (Sym.var 86).eval (st2.envAt r.k g st.data) = BitVec.ofNat 64 v.2.1 := by
      show g 86 = _
      rw [h86, List.getD_eq_getElem?_getD, hv]; rfl
    have t1 := usize_wrote hm h14 (o := 0) (by decide) fw_key
    have t2 := usize_wrote hm h14 (o := 8) (by decide) fw_cap
    have t3 := usize_wrote hm h14 (o := 16) (by decide) fw_buf
    have t4 := usize_wrote hm h14 (o := 24) (by decide) fw_len
    rw [hkey, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0.1] at t1
    rw [hcapE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hcap (by decide))] at t2
    rw [hbuf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk16.1] at t3
    rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk24.1] at t4
    rw [e]
    have o8 : ∀ o, off (off (g 85) 0) o = off (g 85) o := fun o => by simp [off]
    exact ⟨t1, by rw [o8]; exact t2, by rw [o8]; exact t3, by rw [o8]; exact t4, hle, hcap⟩
  obtain ⟨xf, hxfL, hxf1, hxf2⟩ := front_next hcs hk hsp h75
  have hxf := cs_nb hcs hxfL
  have c78 := c_zero (env := st2.envAt r.k g st.data) (x := .var 78)
  have h78n : (g 78).toNat = t.count - k - 1 := by
    rw [hd1.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Sym.eval, envAt_vars, h78n] at c78
  have hF1 := frontAt_all (shapeAt_of_pshape t hh none hcs.2.1) (k + 1) hk
  refine At2.walk hr.1 hA (cuts := cuts) (jt := jt) wSt2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next entry's head
    simp only [CondsOk, AllOf, sb_not, c78] at hc
    have hk1 : k + 1 < t.count := by simp at hc; omega
    obtain ⟨hs, hkp, hdf⟩ := hmem hm ww_st2_0
    have hk2 : ∀ q, q ≠ 79 → q ≠ 74 → gOf σS2H (st2.envAt r.k g st.data) q = g q := fun q a b =>
      gOf_none (by simp [σS2H, List.lookup_cons, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b])
    have hreg := one_reg (B := hd) rfl rfl (g' := gOf σS2H (st2.envAt r.k g st.data)) hxf (by decide)
      hxf2 (by rw [hk2 75 (by decide) (by decide), hxf1])
    refine .done _ (.inl ⟨_, next_cm (B := hd) (σ := σS2H) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_st2_hd (keys_none (by decide)) (l1 := [(0, 0, fsz), (8, 0, 56)])
      (l2 := [(14, 0, 32)]) (by decide) cov_st2_hd born_st2 (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨live, cs_next hr hcs hk hsp hs hkp hdf hR hv (hslot hm fw_key fw_cap fw_buf fw_len) fun j hj =>
          gOf_none (vg_none (by decide) j hj), by omega, hk1,
        by
          rw [gOf_some rfl]
          show BinOp.apply .add .W64 (g 74) (BitVec.ofNat 64 1) = _
          rw [add_eq, hd1.2.1]; exact (BitVec.ofNat_add _ _).symm,
        by rw [hk2 78 (by decide) (by decide), hd1.2.2, Nat.sub_sub],
        by rw [hk2 75 (by decide) (by decide)]; exact h75,
        by rw [hk2 76 (by decide) (by decide)]; exact h76,
        by
          show (gOf σS2H (st2.envAt r.k g st.data) 79).toNat % 2 = 1
          rw [gOf_some rfl]
          show (BinOp.apply .merge .W8 (g 79) (BitVec.ofNat 64 1)).toNat % 2 = 1
          rw [merge8_odd]; rfl⟩⟩)
  · -- the last entry moved: the front's path's end
    simp only [CondsOk, AllOf, sb_not, c78] at hc
    have hkc : k + 1 = t.count := by simp at hc; omega
    obtain ⟨hs, hkp, hdf⟩ := hmem hm ww_st2_1
    have hk2 : ∀ q, q ≠ 106 → gOf [(106, .var 77)] (st2.envAt r.k g st.data) q = g q := fun q a =>
      gOf_none (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr a])
    have hreg := one_reg (B := z) rfl rfl (g' := gOf [(106, .var 77)] (st2.envAt r.k g st.data)) hxf
      (by decide) hxf2 (by rw [hk2 75 (by decide), hxf1])
    have hcs' := cs_next hr hcs hk hsp hs hkp hdf hR hv (hslot hm fw_key1 fw_cap1 fw_buf1 fw_len1)
      (g' := gOf [(106, .var 77)] (st2.envAt r.k g st.data)) fun j hj =>
        gOf_none (vg_none (by decide) j hj)
    obtain ⟨h0, ha0, -, -⟩ := step0 hF1
    refine .done _ (.inr ⟨_, next_cm (B := z) (σ := [(106, .var 77)]) hr hS hA (by decide +kernel)
      (by decide +kernel) hm hpc e_st2_z (keys_none (by decide)) (l1 := [(0, 0, fsz), (8, 0, 56)])
      (l2 := [(14, 0, 32)]) (by decide) cov_st2_z born_st2 (cs_rt hcs) hreg.1 hreg.2.1 hreg.2.2
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨live, by rw [← hkc, freedTo0]; exact hcs', by rw [← hkc]; exact h0,
        by rw [hk2 75 (by decide), h75, ← hkc, ha0], by rw [gOf_some rfl, hk2 77 (by decide)]; rfl⟩⟩)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
