module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Inv

/-!
# `cols`' `try_map`: a search's steps

For any instance, from the checks of its walks (`headOk`, `bytesOk`, `testOk`, decided in the instance's module):

- `head_step`: from the head to the byte loop, or to the test when the shorter length is zero;
- `bytes_step`: from the byte loop to the next byte, or to the test at a byte that differs or after the last;
- `test_next`: from the test to the next column; `test_found`: to the next name's search when the column is the
  name's. Past the last column the machine is stuck at `panic_bounds_check`, which no run reaches: the name is among
  the columns (`test_stuck`).

The new regions of an edge (a record, two bytes) are bytes the search reads (`fresh_rd`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem add64' (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply]

theorem shl4' (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, shiftCount, shiftMask, low, Width.bits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem gOf_hi [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} (hσ : ∀ q ∈ σ, 50 ≤ q.1) {j : Nat} (hj : j < 50) :
    gOf σ env j = env.vars j :=
  gOf_eq fun q hq => by have := hσ q hq; omega

theorem σHT_hi : ∀ q ∈ σHT, 50 ≤ q.1 := by decide
theorem σHB_hi (s : Nat) : ∀ q ∈ σHB s, 50 ≤ q.1 := by simp [σHB]
theorem σBB_hi (s : Nat) : ∀ q ∈ σBB s, 50 ≤ q.1 := by simp [σBB]
theorem σTN_hi : ∀ q ∈ σTN, 50 ≤ q.1 := by decide
theorem σTS_hi (s : Nat) {j : Nat} (hj : j < 50) (hj' : j ≠ 40 + s) : ∀ q ∈ σTS s, q.1 ≠ j := by
  simp only [σTS, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl) <;> simp <;> omega

theorem σ58_hi (v : Sym) : ∀ q ∈ [(58, v)], 50 ≤ q.1 := by simp

section
variable [Host] {k F n S : Nat} {cs ns : List String} {pc pn : List (BitVec 64)} {m0 : MachineData}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {s : Nat} {g : Nat → BitVec 64}
  {st : MachineState} {lv : List Leaf}

/-! ## New regions -/

omit [Host] in
/-- **A cut's new regions are bytes the search reads**: read-only, apart from the frame and the result. -/
theorem fresh_rd {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} (hF : F ≤ S) (hS : S ≤ (rspOf m0).toNat)
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8))
    (h1 : (B.regions g')[1]? = some (reg m0 .rdi, 8 * ns.length))
    (hro : ∀ r, 2 ≤ r → r < B.rs.length → r ∈ B.ro) (hborn : B.born = [])
    (hrd : ∀ r, 2 ≤ r → ∀ b l, (B.regions g')[r]? = some (b, l) → Rd m0 S (reg m0 .rdi) (8 * ns.length) b l)
    (hk : Kept m0.dmem d.dmem) : Fresh2 m0 d NoOut B g' 2 := by
  have hlen : ∀ {r b l}, (B.regions g')[r]? = some (b, l) → r < B.rs.length := fun {r b l} hb => by
    rw [Cut.regions_get] at hb
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hb
    cases hb
  intro r hr b l hb
  obtain ⟨hmap, hnw, hst, hres⟩ := hrd r hr b l hb
  refine ⟨fun i hi => hk _ (hmap i hi), hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ _ _ h => h,
    fun h => by rw [hborn] at h; cases h⟩
  have hr2 : r2 < 2 := by
    refine Nat.lt_of_not_le fun hc => ?_
    rcases hro2 with h | h
    · exact h (hro r hr (hlen hb))
    · exact h (hro r2 hc (hlen hb2))
  match r2, hb2 with
  | 0, hb2 =>
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact apart_frame' hst hF hS
  | 1, hb2 =>
    rw [h1, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact hres

omit [Host] in
/-- The frame's dirty range is the next cut's. -/
theorem cov0 {A B : Cut2} {envA envB : Env} {x : BitVec 64 × Nat} (hA : A.dirty = [(0, 0, F)])
    (hB : B.dirty = [(0, 0, F)]) (hA0 : envA.regions[0]? = some x) (hB0 : envB.regions[0]? = some x) {a : BitVec 64}
    (h : InLim envA (A.dirty ++ A.dirty) a ∨ False) : InLim envB B.dirty a ∨ False := by
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · rw [hA, List.mem_append, List.mem_singleton, or_self] at hq
    subst hq
    exact .inl ⟨(0, 0, F), by rw [hB]; exact List.mem_singleton_self _, b, sz, hB0.trans (hA0.symm.trans hb), h1, h2⟩
  · exact h.elim

/-! ## Facts at a cut -/

theorem fixed17 {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 F O H c P g st) :
    g 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [← hA.fixed.base]; exact (BitVec.add_sub_cancel _ _).symm

/-- Memory across a leaf that writes only the frame. -/
theorem same_leaf {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {Sy : SState} {st' : MachineState}
    (hA : At2 k m0 F NoOut NoH c P g st) (hc0 : c.rs[0]? = some (17, F + 8)) (hcd : c.dirty = [(0, 0, F)])
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy c.dirty = true) :
    SameOutside st.data.dmem st'.data.dmem (InRange (rspOf m0 - BitVec.ofNat 64 F) F) := by
  refine (hm.sameOutside_within hA.wf hw).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  rw [hcd, List.mem_singleton] at hq
  subst hq
  have hb' : (c.envAt k g st.data).regions[0]? = some (g 17, F + 8) := by
    rw [show (c.envAt k g st.data).regions = c.regions g from rfl, Cut.regions_get, hc0]; rfl
  rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [fixed17 hA] at h1 h2
  have hnw := hA.wf.noWrap 0 _ _ hb'
  rw [fixed17 hA] at hnw
  rw [inRange_iff (by omega)]
  simp only at h1 h2
  omega

/-- The record's words at the head. -/
theorem head_loads {i0 : Nat} {rA : List (Reg64 × Sym)} {wA : List Write}
    (hpre : ColsPre S cs ns pc pn m0) (hF : F ≤ S)
    (hA : At2 k m0 F NoOut NoH (headC F n i0 rA wA) (PH F cs ns pn m0 s) g st) :
    ((headC F n i0 rA wA).envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (pc.getD (g 50).toNat 0).toNat ∧
      ((headC F n i0 rA wA).envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 (colOf cs g).utf8ByteSize ∧
      (colOf cs g).utf8ByteSize < 2 ^ 64 := by
  obtain ⟨hcom, hsr, h51⟩ := hA.p
  have hS : S ≤ (rspOf m0).toNat := (pre_parts hpre).1.1
  obtain ⟨hrd, hu0, hu8⟩ := pre_rec hpre hsr.2.1
  have hb : ((headC F n i0 rA wA).envAt k g st.data).base 2 = reg m0 .rdx + BitVec.ofNat 64 (16 * (g 50).toNat) := by
    have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
    rw [Env.base_eq (show ((headC F n i0 rA wA).envAt k g st.data).regions[2]? = some (g 51, 16) from rfl), h51, h3]
  have he : ∀ o, o + 8 ≤ 16 → ∀ j < 8, st.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (16 * (g 50).toNat) +
      BitVec.ofNat 64 o + BitVec.ofNat 64 j) = m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (16 * (g 50).toNat) +
      BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj => by
    rw [addr_add]; exact rd_same hcom.2.1 hrd hF hS (by omega)
  refine ⟨LayoutOf.DyingNext.load_usize ?_, LayoutOf.DyingNext.load_usize ?_, hu8.1⟩
  · rw [hb]; exact UsizeAt.of_eq hu0 (he 0 (by decide))
  · rw [hb]; exact UsizeAt.of_eq hu8 (he 8 (by decide))

/-! ## The head -/

/-- **From the head** to the test (the shorter length zero) or to the byte loop. -/
theorem head_step (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hF : F ≤ S) (hn : ns.length = n)
    (hn9 : n ≤ 9) {ia ib it : Nat} {rA rB rT : List (Reg64 × Sym)} {wA wB wT : List Write}
    (hw : run code jt cuts ia (headC F n ia rA wA).S = some lv)
    (hok : headOk s (headC F n ia rA wA) (bytesC F n ib s rB wB) (testC F n it rT wT) lv = true)
    (hA : At2 k m0 F NoOut NoH (headC F n ia rA wA) (PH F cs ns pn m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', g' 50 = g 50 ∧
      ((At2 k m0 F NoOut NoH (bytesC F n ib s rB wB) (PB F cs ns pc pn m0 s) g' st' ∧ g' 55 = 0) ∨
        At2 k m0 F NoOut NoH (testC F n it rT wT) (PT F cs ns pn m0 s) g' st')) st := by
  obtain ⟨hcom, hsr, h51⟩ := hA.p
  have hS : S ≤ (rspOf m0).toNat := (pre_parts hpre).1.1
  have hs9 : s ≤ 9 := by have := hsr.1; omega
  obtain ⟨hl0, hl8, hlc⟩ := head_loads hpre hF hA
  have hnm := hcom.2.2.1 s hsr.1
  obtain ⟨hrdn, hbn⟩ := pre_name hpre hsr.1
  have hln : (ns.getD s "").utf8ByteSize < 2 ^ 64 := (strs_at (pre_parts hpre).2.1 hsr.1).2.1.1
  let env := (headC F n ia rA wA).envAt k g st.data
  have hmin : (minS s).eval env = BitVec.ofNat 64 (min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize) :=
    minS_eval hl8 hnm.2 hlc hln
  have hmin' : min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize < 2 ^ 64 := by omega
  have h0 : ∀ {B : Cut2} {σ : List (Nat × Sym)}, (∀ q ∈ σ, 50 ≤ q.1) →
      B.rs[0]? = some (17, F + 8) → (B.regions (gOf σ env))[0]? = some (g 17, F + 8) :=
    fun {B σ} hσ hB => by
      rw [Cut.regions_get, hB, Option.map_some, gOf_hi (j := 17) hσ (by decide)]
      rfl
  have h0' : ∀ {B : Cut2} {σ : List (Nat × Sym)}, (∀ q ∈ σ, 50 ≤ q.1) →
      B.rs[0]? = some (17, F + 8) → (B.regions (gOf σ env))[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) :=
    fun hσ hB => by rw [h0 hσ hB, fixed17 hA]
  have h1 : ∀ {B : Cut2} {σ : List (Nat × Sym)}, (∀ q ∈ σ, 50 ≤ q.1) →
      B.rs[1]? = some (5, 8 * n) → (B.regions (gOf σ env))[1]? = some (reg m0 .rdi, 8 * ns.length) :=
    fun {B σ} hσ hB => by
      rw [Cut.regions_get, hB, Option.map_some, gOf_hi (j := 5) hσ (by decide), hn]
      have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
      show some (g 5, 8 * n) = _
      rw [h5]
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hH => ?_)
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨-, hst⟩, -⟩ | ⟨⟨-, hst⟩, -⟩ <;> rw [hst] <;> trivial
  obtain ⟨hm, hc, hpc⟩ := hH
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with ⟨⟨hcd, hst⟩, hed⟩ | ⟨⟨hcd, hst⟩, hed⟩
  · -- the shorter length zero: the test
    rw [hst] at hpc
    have hz : min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize = 0 := by
      have : (zMin s).eval env = true := hasC_eval hc hcd
      rw [zMin_eval hmin hmin'] at this
      exact of_decide_eq_true this
    have hso := same_leaf hA rfl rfl hm (edgeOk2_within hed)
    refine .done _ ⟨gOf σHT env, rfl, .inr (hA.next (B := testC F n it rT wT) (P' := PT F cs ns pn m0 s) hm hpc hed (fresh2_none (Nat.le_refl _)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun a h => cov0 (A := headC F n ia rA wA) (B := testC F n it rT wT) rfl rfl rfl
        (h0 (B := testC F n it rT wT) σHT_hi rfl) h) ⟨?_, ?_, ?_, ?_⟩)⟩
    · exact hcom.leaf (by omega) hs9 hm.df hso fun j hj => gOf_hi σHT_hi hj
    · exact hsr
    · exact hl8
    · show (BitVec.ofNat 64 0 = gOf σHT env (nameL s) ∧ env.load 2 8 8 = BitVec.ofNat 64 0) ↔
        colOf cs (gOf σHT env) = ns.getD s ""
      rw [gOf_hi σHT_hi (by unfold nameL; omega), show colOf cs (gOf σHT env) = colOf cs g from rfl,
        show env.vars (nameL s) = g (nameL s) from rfl, hnm.2, hl8,
        ofNat_inj (by decide) hln, ofNat_inj hlc (by decide)]
      constructor
      · rintro ⟨h1, h2⟩
        exact str_eq_of (l := 0) h2 h1.symm fun j hj => absurd hj (Nat.not_lt_zero _)
      · intro he
        rw [he] at hz ⊢
        simp only [Nat.min_self] at hz
        exact ⟨hz.symm, hz⟩
  · -- the byte loop
    rw [hst] at hpc
    have hz : min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize ≠ 0 := by
      have : (zMin s).eval env = false := hasC_eval hc hcd
      rw [zMin_eval hmin hmin'] at this
      exact of_decide_eq_false this
    have hso := same_leaf hA rfl rfl hm (edgeOk2_within hed)
    obtain ⟨hrdc, -⟩ := pre_col hpre hsr.2.1
    have hp0 : pc.getD (g 50).toNat 0 = BitVec.ofNat 64 (pc.getD (g 50).toNat 0).toNat := by simp
    refine .done _ ⟨gOf (σHB s) env, rfl, .inl ⟨hA.next (B := bytesC F n ib s rB wB) (P' := PB F cs ns pc pn m0 s) hm hpc hed ?_ ?_ (fun q hq => by cases hq)
      (fun a h => cov0 (A := headC F n ia rA wA) (B := bytesC F n ib s rB wB) rfl rfl rfl
        (h0 (B := bytesC F n ib s rB wB) (σHB_hi s) rfl) h) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩⟩
    · refine fresh_rd hF hS (h0' (B := bytesC F n ib s rB wB) (σHB_hi s) rfl)
        (h1 (B := bytesC F n ib s rB wB) (σHB_hi s) rfl) (fun r hr hr' => ?_) rfl
        (fun r hr b l hb => ?_) hk
      · have : r = 2 ∨ r = 3 := by
          have : (bytesC F n ib s rB wB).rs.length = 4 := rfl
          omega
        rcases this with rfl | rfl <;> simp [bytesC]
      · rw [Cut.regions_get] at hb
        match r, hb with
        | 2, hb =>
          simp only [bytesC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          show Rd m0 S (reg m0 .rdi) (8 * ns.length) (BinOp.apply .add .W64 (env.load 2 0 8) (BitVec.ofNat 64 0)) 1
          rw [add64', hl0, ← hp0]
          exact hrdc.sub (by decide) (by
            have := Nat.min_le_left (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize
            unfold colOf at this hz; omega)
        | 3, hb =>
          simp only [bytesC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          show Rd m0 S (reg m0 .rdi) (8 * ns.length) (BinOp.apply .add .W64 (env.vars (nameP s))
            (BitVec.ofNat 64 0)) 1
          rw [add64', show env.vars (nameP s) = g (nameP s) from rfl, hnm.1]
          exact hrdn.sub (by decide) (by
            have := Nat.min_le_right (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize; omega)
    · intro q hq
      simp only [bytesC, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (gOf (σHB s) env 52) (gOf (σHB s) env 55) =
          gOf (σHB s) env 56 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · show BinOp.apply .add .W64 (gOf (σHB s) env (nameP s)) (gOf (σHB s) env 55) =
          gOf (σHB s) env 57 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, gOf_hi (σHB_hi s) (by unfold nameP; omega)]
        rfl
    · exact hcom.leaf (by omega) hs9 hm.df hso fun j hj => gOf_hi (σHB_hi s) hj
    · exact hsr
    · show env.load 2 0 8 = _
      rw [hl0]; exact hp0.symm
    · exact hl8
    · exact hmin
    · show (BitVec.ofNat 64 0).toNat < _
      rw [BitVec.toNat_ofNat, Nat.zero_mod]
      exact Nat.pos_of_ne_zero hz
    · intro j hj
      rw [show (gOf (σHB s) env 55).toNat = 0 from rfl] at hj
      exact absurd hj (Nat.not_lt_zero _)
    · show BinOp.apply .add .W64 (env.load 2 0 8) (BitVec.ofNat 64 0) = env.load 2 0 8 + BitVec.ofNat 64 0
      rw [add64']
    · show BinOp.apply .add .W64 (env.vars (nameP s)) (BitVec.ofNat 64 0) =
        gOf (σHB s) env (nameP s) + BitVec.ofNat 64 0
      rw [add64', gOf_hi (σHB_hi s) (by unfold nameP; omega)]


/-! ## The byte loop -/

omit [Host] in
/-- A load of one byte. -/
theorem load_byte [Kraken.Labels] {env : Env} {r : Nat} {v : UInt8} (h : env.mem0.get? (env.base r) = some v) :
    env.load r 0 1 = BitVec.ofNat 64 v.toNat := by
  have hv := v.toNat_lt
  rw [LayoutOf.DyingNext.load_bytes (x := BitVec.ofNat 64 v.toNat) (n := 1) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, h, byteOf]
    simp]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The frame's and the result's regions of a cut reached by an edge that keeps ghosts 5 and 17. -/
theorem regs01 {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {σ : List (Nat × Sym)}
    (hA : At2 k m0 F NoOut NoH A P g st) (hσ : ∀ q ∈ σ, q.1 ≠ 17 ∧ q.1 ≠ 5) (hn : ns.length = n)
    (hB0 : B.rs[0]? = some (17, F + 8)) (hB1 : B.rs[1]? = some (5, 8 * n)) :
    (B.regions (gOf σ (A.envAt k g st.data)))[0]? = some (g 17, F + 8) ∧
      (B.regions (gOf σ (A.envAt k g st.data)))[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) ∧
      (B.regions (gOf σ (A.envAt k g st.data)))[1]? = some (reg m0 .rdi, 8 * ns.length) := by
  have e17 : gOf σ (A.envAt k g st.data) 17 = g 17 := gOf_eq fun q hq => (hσ q hq).1
  have e5 : gOf σ (A.envAt k g st.data) 5 = g 5 := gOf_eq fun q hq => (hσ q hq).2
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have r0 : (B.regions (gOf σ (A.envAt k g st.data)))[0]? = some (g 17, F + 8) := by
    rw [Cut.regions_get, hB0, Option.map_some, e17]
  refine ⟨r0, by rw [r0, fixed17 hA], ?_⟩
  rw [Cut.regions_get, hB1, Option.map_some, e5, h5, hn]

omit [Host] in
theorem hi_ne {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 50 ≤ q.1) : ∀ q ∈ σ, q.1 ≠ 17 ∧ q.1 ≠ 5 :=
  fun q hq => by have := hσ q hq; omega

/-- **The byte loop**: to the next byte, or to the test at a byte that differs or after the last. -/
theorem bytes_step (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hF : F ≤ S) (hn : ns.length = n)
    (hn9 : n ≤ 9) {ib it : Nat} {rB rT : List (Reg64 × Sym)} {wB wT : List Write}
    (hw : run code jt cuts ib (bytesC F n ib s rB wB).S = some lv)
    (hok : bytesOk s (bytesC F n ib s rB wB) (bytesC F n ib s rB wB) (testC F n it rT wT) lv = true)
    (hA : At2 k m0 F NoOut NoH (bytesC F n ib s rB wB) (PB F cs ns pc pn m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', g' 50 = g 50 ∧
      ((At2 k m0 F NoOut NoH (bytesC F n ib s rB wB) (PB F cs ns pc pn m0 s) g' st' ∧
          (g' 55).toNat = (g 55).toNat + 1) ∨
        At2 k m0 F NoOut NoH (testC F n it rT wT) (PT F cs ns pn m0 s) g' st')) st := by
  obtain ⟨hcom, hsr, h52, h53, h54, h55, hagree, h56, h57⟩ := hA.p
  have hS : S ≤ (rspOf m0).toNat := (pre_parts hpre).1.1
  have hs9 : s ≤ 9 := by have := hsr.1; omega
  have hnm := hcom.2.2.1 s hsr.1
  obtain ⟨hrdn, hbn⟩ := pre_name hpre hsr.1
  obtain ⟨hrdc, hbc⟩ := pre_col hpre hsr.2.1
  have hln : (ns.getD s "").utf8ByteSize < 2 ^ 64 := (strs_at (pre_parts hpre).2.1 hsr.1).2.1.1
  have hlc : (colOf cs g).utf8ByteSize < 2 ^ 64 := (pre_rec hpre hsr.2.1).2.2.1
  set j := (g 55).toNat with hjdef
  set L := min (colOf cs g).utf8ByteSize (ns.getD s "").utf8ByteSize with hL
  have hjc : j < (colOf cs g).utf8ByteSize := Nat.lt_of_lt_of_le h55 (Nat.min_le_left _ _)
  have hjn : j < (ns.getD s "").utf8ByteSize := Nat.lt_of_lt_of_le h55 (Nat.min_le_right _ _)
  have hg55 : g 55 = BitVec.ofNat 64 j := by simp [hjdef]
  let env := (bytesC F n ib s rB wB).envAt k g st.data
  obtain ⟨vc, hvc, hmc⟩ := byte_at hbc hjc
  obtain ⟨vn, hvn, hmn⟩ := byte_at hbn hjn
  have hvc' : (colOf cs g).toUTF8.toList[j]? = some vc := hvc
  have hl2 : env.load 2 0 1 = BitVec.ofNat 64 vc.toNat := by
    refine load_byte ?_
    rw [Env.base_eq (show env.regions[2]? = some (g 56, 1) from rfl), h56, h52, hg55]
    show st.data.dmem.get? _ = _
    rw [rd_same hcom.2.1 hrdc hF hS hjc, ← hmc]
  have hl3 : env.load 3 0 1 = BitVec.ofNat 64 vn.toNat := by
    refine load_byte ?_
    rw [Env.base_eq (show env.regions[3]? = some (g 57, 1) from rfl), h57, hnm.1, hg55]
    show st.data.dmem.get? _ = _
    rw [rd_same hcom.2.1 hrdn hF hS hjn, ← hmn]
  have hB := neB_eval hl2 hl3
  have hJ : neJ.eval env = decide (L ≠ j + 1) := neJ_eval hg55 h54 h55 (by omega)
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hH => ?_)
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with (⟨⟨-, hst⟩, -⟩ | ⟨⟨⟨-, -⟩, hst⟩, -⟩) | ⟨⟨⟨-, -⟩, hst⟩, -⟩ <;> rw [hst] <;> trivial
  obtain ⟨hm, hc, hpc⟩ := hH
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  have e53 : st.data.dmem = st.data.dmem := rfl
  rcases this with (⟨⟨hcd, hst⟩, hed⟩ | ⟨⟨⟨hcd, hcd'⟩, hst⟩, hed⟩) | ⟨⟨⟨hcd, hcd'⟩, hst⟩, hed⟩
  · -- a byte that differs: the test, the prefix `j`
    rw [hst] at hpc
    have hne : vc ≠ vn := by
      have : neB.eval env = true := hasC_eval hc hcd
      rw [hB] at this
      exact of_decide_eq_true this
    have hso := same_leaf hA rfl rfl hm (edgeOk2_within hed)
    obtain ⟨r0, -, -⟩ := regs01 (B := testC F n it rT wT) hA (hi_ne (σ58_hi (.var 55))) hn rfl rfl
    refine .done _ ⟨gOf [(58, .var 55)] env, rfl, .inr (hA.next (B := testC F n it rT wT) (P' := PT F cs ns pn m0 s) hm hpc hed (fresh2_none (Nat.le_refl _)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun a h => cov0 (A := bytesC F n ib s rB wB) (B := testC F n it rT wT) rfl rfl rfl
        r0 h) ⟨hcom.leaf (by omega) hs9 hm.df hso fun j hj => gOf_hi (σ58_hi _) hj, hsr, h53, ?_⟩)⟩
    show (g 55 = gOf [(58, .var 55)] env (nameL s) ∧ g 53 = g 55) ↔ colOf cs g = ns.getD s ""
    rw [gOf_hi (σ58_hi _) (by unfold nameL; omega), show env.vars (nameL s) = g (nameL s) from rfl, hnm.2,
      hg55, h53, ofNat_inj (by omega) hln]
    refine iff_of_false (fun h => by omega) fun he => hne ?_
    rw [he] at hvc'
    exact Option.some.inj (hvc'.symm.trans hvn)
  · -- after the last byte: the test, the prefix the shorter length
    rw [hst] at hpc
    have hlast : L = j + 1 := by
      have : neJ.eval env = false := hasC_eval hc hcd'
      rw [hJ] at this
      simpa using this
    have heq : vc = vn := by
      have : neB.eval env = false := hasC_eval hc hcd
      rw [hB] at this
      simpa using this
    have hso := same_leaf hA rfl rfl hm (edgeOk2_within hed)
    obtain ⟨r0, -, -⟩ := regs01 (B := testC F n it rT wT) hA (hi_ne (σ58_hi (.var 54))) hn rfl rfl
    refine .done _ ⟨gOf [(58, .var 54)] env, rfl, .inr (hA.next (B := testC F n it rT wT) (P' := PT F cs ns pn m0 s) hm hpc hed (fresh2_none (Nat.le_refl _)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun a h => cov0 (A := bytesC F n ib s rB wB) (B := testC F n it rT wT) rfl rfl rfl
        r0 h) ⟨hcom.leaf (by omega) hs9 hm.df hso fun j hj => gOf_hi (σ58_hi _) hj, hsr, h53, ?_⟩)⟩
    show (g 54 = gOf [(58, .var 54)] env (nameL s) ∧ g 53 = g 54) ↔ colOf cs g = ns.getD s ""
    rw [gOf_hi (σ58_hi _) (by unfold nameL; omega), show env.vars (nameL s) = g (nameL s) from rfl, hnm.2,
      h54, h53, ofNat_inj (by omega) hln, ofNat_inj hlc (by omega)]
    constructor
    · rintro ⟨h1, h2⟩
      refine str_eq_of (l := L) h2 h1.symm fun j' hj' => ?_
      by_cases hjj : j' < j
      · exact hagree j' hjj
      · obtain rfl : j' = j := by omega
        rw [hvc', hvn, heq]
    · intro he
      rw [hL, he, Nat.min_self]
      exact ⟨rfl, rfl⟩
  · -- the next byte
    rw [hst] at hpc
    have hnl : L ≠ j + 1 := by
      have : neJ.eval env = true := hasC_eval hc hcd'
      rw [hJ] at this
      exact of_decide_eq_true this
    have heq : vc = vn := by
      have : neB.eval env = false := hasC_eval hc hcd
      rw [hB] at this
      simpa using this
    have hj1 : j + 1 < L := by omega
    have hso := same_leaf hA rfl rfl hm (edgeOk2_within hed)
    obtain ⟨r0, r0', r1⟩ := regs01 (B := bytesC F n ib s rB wB) hA (hi_ne (σBB_hi s)) hn rfl rfl
    have e55 : gOf (σBB s) env 55 = BitVec.ofNat 64 (j + 1) := by
      show BinOp.apply .add .W64 (g 55) (BitVec.ofNat 64 1) = _
      rw [add64', hg55, BitVec.ofNat_add]
    have e52 : gOf (σBB s) env 52 = g 52 := rfl
    have eP : gOf (σBB s) env (nameP s) = g (nameP s) := gOf_hi (σBB_hi s) (by unfold nameP; omega)
    have e56 : gOf (σBB s) env 56 = pc.getD (g 50).toNat 0 + BitVec.ofNat 64 (j + 1) := by
      show BinOp.apply .add .W64 (g 52) (BinOp.apply .add .W64 (g 55) (BitVec.ofNat 64 1)) = _
      rw [add64', add64', hg55, h52, BitVec.ofNat_add]
    have e57 : gOf (σBB s) env 57 = pn.getD s 0 + BitVec.ofNat 64 (j + 1) := by
      show BinOp.apply .add .W64 (g (nameP s)) (BinOp.apply .add .W64 (g 55) (BitVec.ofNat 64 1)) = _
      rw [add64', add64', hg55, hnm.1, BitVec.ofNat_add]
    have hj1n : j + 1 < 2 ^ 64 := by omega
    refine .done _ ⟨gOf (σBB s) env, rfl, .inl ⟨hA.next (B := bytesC F n ib s rB wB) (P' := PB F cs ns pc pn m0 s) hm hpc hed ?_ ?_ (fun q hq => by cases hq)
      (fun a h => cov0 (A := bytesC F n ib s rB wB) (B := bytesC F n ib s rB wB) rfl rfl rfl r0 h)
      ⟨hcom.leaf (by omega) hs9 hm.df hso fun j hj => gOf_hi (σBB_hi s) hj, hsr, e52.trans h52, h53, h54, ?_, ?_,
        ?_, ?_⟩, ?_⟩⟩
    · refine fresh_rd hF hS r0' r1 (fun r hr hr' => ?_) rfl (fun r hr b l hb => ?_) hk
      · have : r = 2 ∨ r = 3 := by
          have : (bytesC F n ib s rB wB).rs.length = 4 := rfl
          omega
        rcases this with rfl | rfl <;> simp [bytesC]
      · rw [Cut.regions_get] at hb
        match r, hb with
        | 2, hb =>
          simp only [bytesC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have := hrdc.sub (o := j + 1) (l' := 1) (by decide) (by unfold colOf at hL; omega)
          rw [← e56] at this
          exact this
        | 3, hb =>
          simp only [bytesC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have := hrdn.sub (o := j + 1) (l' := 1) (by decide) (by omega)
          rw [← e57] at this
          exact this
    · intro q hq
      simp only [bytesC, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (gOf (σBB s) env 52) (gOf (σBB s) env 55) =
          gOf (σBB s) env 56 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, add64', e52, e55, e56, h52]
      · show BinOp.apply .add .W64 (gOf (σBB s) env (nameP s)) (gOf (σBB s) env 55) =
          gOf (σBB s) env 57 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, add64', eP, e55, e57, hnm.1]
    · rw [e55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj1n]; exact hj1
    · intro j' hj'
      rw [e55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj1n] at hj'
      by_cases hjj : j' < j
      · exact hagree j' hjj
      · obtain rfl : j' = j := by omega
        show (colOf cs g).toUTF8.toList[j]? = _
        rw [hvc', hvn, heq]
    · rw [e56, e52, e55, h52]
    · rw [e57, eP, e55, hnm.1]
    · rw [e55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj1n]

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
