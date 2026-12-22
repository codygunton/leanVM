module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Steps

/-!
# `cols`' `try_map`: a search's test

`test_step`: from the test, the column not the name goes on to the next column; the column the name, to the next
name's search, or for the last name to the return, the result's words the columns found (`ColsPost`). Past the last
column the machine is stuck at `panic_bounds_check`, which no run reaches: the name is among the columns.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- `Com` for the next name's search: the name's column found. -/
theorem Com.found {F : Nat} {cs ns : List String} {pn : List (BitVec 64)} {m0 : MachineData} {s : Nat}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : Com F cs ns pn m0 s g d) (hn9 : ns.length ≤ 9) (hs : s ≤ 9)
    (hdf : d'.df = d.df) (hso : SameOutside d.dmem d'.dmem (InRange (rspOf m0 - BitVec.ofNat 64 F) F))
    (hg : ∀ j < 50, j ≠ 40 + s → g' j = g j) (h40 : g' (40 + s) = BitVec.ofNat 64 (colIndex cs (ns.getD s ""))) :
    Com F cs ns pn m0 (s + 1) g' d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hdf.trans h1, (h2.trans hso).mono fun a h => h.elim id id, fun s' hs' => ?_, fun s' hs' => ?_⟩
  · rw [hg _ (by unfold nameP; omega) (by unfold nameP; omega), hg _ (by unfold nameL; omega)
      (by unfold nameL; omega)]
    exact h3 s' hs'
  · by_cases he : s' = s
    · subst he; exact h40
    · rw [hg _ (by omega) (by omega)]; exact h4 s' (by omega)

section
variable [Kraken.Labels] {env : Env} {s : Nat}

theorem eTS40 : gOf (σTS s) env (40 + s) = env.vars 50 := by
  simp [gOf, sv, σTS]
  rfl

theorem eTS50 (hs : s < 10) : gOf (σTS s) env 50 = BitVec.ofNat 64 0 := by
  simp [gOf, sv, σTS, List.lookup, show (50 == 40 + s) = false from beq_eq_false_iff_ne.mpr (by omega)]
  rfl

theorem eTS51 (hs : s < 10) : gOf (σTS s) env 51 =
    BinOp.apply .add .W64 (env.vars 3) (BinOp.apply .shl .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 4)) := by
  simp [gOf, sv, σTS, List.lookup, show (51 == 40 + s) = false from beq_eq_false_iff_ne.mpr (by omega)]
  rfl

end

/-- The result's words, `cols` as a list. -/
theorem cols_getElem {cs ns : List String} {i : Nat} (h : i < (cols cs ns).length) :
    (cols cs ns)[i] = colIndex cs (ns[i]'(by simpa [cols] using h)) := by
  simp [cols]

theorem colIndex_le (cs : List String) (x : String) : colIndex cs x ≤ cs.length := List.findIdx_le_length

section
variable [Host] {k F n S : Nat} {cs ns : List String} {pc pn : List (BitVec 64)} {m0 : MachineData}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {s : Nat} {g : Nat → BitVec 64}
  {st : MachineState} {lv : List Leaf}

/-- **The test**: to the next column, to the next name's search, or to the return. -/
theorem test_step (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hF : F ≤ S) (hn : ns.length = n)
    (hn9 : n ≤ 9) {it ia ia' : Nat} {rT rA rA' : List (Reg64 × Sym)} {wT wA wA' : List Write}
    (hw : run code jt cuts it (testC F n it rT wT).S = some lv)
    (hok : testOk F n s (testC F n it rT wT) (headC F n ia rA wA) (headC F n ia' rA' wA') lv = true)
    (hA : At2 k m0 F NoOut NoH (testC F n it rT wT) (PT F cs ns pn m0 s) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ColsPost S cs ns m0 st'.data) ∨ ∃ g',
        (At2 k m0 F NoOut NoH (headC F n ia rA wA) (PH F cs ns pn m0 s) g' st' ∧
            (g' 50).toNat = (g 50).toNat + 1) ∨
          (s + 1 < n ∧ At2 k m0 F NoOut NoH (headC F n ia' rA' wA') (PH F cs ns pn m0 (s + 1)) g' st')) st := by
  obtain ⟨hcom, hsr, h53, hiff⟩ := hA.p
  have hparts := pre_parts hpre
  have hS : S ≤ (rspOf m0).toNat := hparts.1.1
  have hs9 : s ≤ 9 := by have := hsr.1; omega
  have hsn0 : s < n := hn ▸ hsr.1
  set i := (g 50).toNat with hidef
  have hi : i < cs.length := hsr.2.1
  have hg50 : g 50 = BitVec.ofNat 64 i := by simp [hidef]
  have hrcx : (reg m0 .rcx).toNat = cs.length := hparts.2.2.2.1
  have hcl : cs.length < 2 ^ 64 := hrcx ▸ (reg m0 .rcx).isLt
  have hg2 : g 2 = BitVec.ofNat 64 cs.length := by
    have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
    rw [h2, ← hrcx]; simp
  have hg3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  let env := (testC F n it rT wT).envAt k g st.data
  have hT : (tEq s).eval env = decide (colOf cs g = ns.getD s "") := by
    rw [tEq_eval]; exact decide_eq_decide.mpr hiff
  have hI : neI.eval env = decide (i + 1 ≠ cs.length) := neI_eval hg50 hg2 hi hcl
  have hmem : ns.getD s "" ∈ cs := hparts.2.2.2.2.1 _ (by rw [getD_lt hsr.1]; exact List.getElem_mem _)
  have hnext : colOf cs g ≠ ns.getD s "" → i + 1 < cs.length := fun hne =>
    col_next hmem fun i' hi' => by
      by_cases h : i' < i
      · exact hsr.2.2 i' h
      · obtain rfl : i' = i := by omega
        exact hne
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hH => ?_)
  · have := List.all_eq_true.mp hok lf hlf
    cases hs : lf.stop <;> simp [hs, isStuck, Stop.RetOk] at this ⊢
  obtain ⟨hm, hc, hpc⟩ := hH
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with (⟨hcd, hrest⟩ | ⟨⟨⟨hcd, hcd'⟩, hst⟩, hed⟩) | ⟨⟨hcd, hcd'⟩, hstk⟩
  · -- the name found
    have hfound : colOf cs g = ns.getD s "" := by
      have : (tEq s).eval env = true := hasC_eval hc hcd
      rw [hT] at this
      exact of_decide_eq_true this
    have hci : colIndex cs (ns.getD s "") = i := colIndex_eq hi hfound hsr.2.2
    by_cases hsn : s + 1 < n
    · -- the next name's search
      simp only [hsn, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨hst, hed⟩ := hrest
      rw [hst] at hpc
      have hs1 : s + 1 < ns.length := hn ▸ hsn
      have hmem1 : ns.getD (s + 1) "" ∈ cs := hparts.2.2.2.2.1 _ (by rw [getD_lt hs1]; exact List.getElem_mem _)
      have hcs0 : 0 < cs.length := List.length_pos_of_mem hmem1
      have hso := same_leaf hA rfl rfl hm (edgeOk2_within hed)
      have hσ : ∀ q ∈ σTS s, q.1 ≠ 17 ∧ q.1 ≠ 5 := fun q hq =>
        ⟨σTS_hi s (by decide) (by omega) q hq, σTS_hi s (by decide) (by omega) q hq⟩
      obtain ⟨r0, r0', r1⟩ := regs01 (B := headC F n ia' rA' wA') hA hσ hn rfl rfl
      have e3 : gOf (σTS s) env 3 = g 3 := gOf_eq (σTS_hi s (by decide) (by omega))
      have e50 : gOf (σTS s) env 50 = BitVec.ofNat 64 0 := eTS50 (by omega)
      have e51 : gOf (σTS s) env 51 = reg m0 .rdx + BitVec.ofNat 64 (16 * 0) := by
        rw [eTS51 (by omega), add64', shl4']
        show g 3 + _ = _
        rw [hg3]
        rfl
      refine .done _ (.inr ⟨gOf (σTS s) env, .inr ⟨hsn, hA.next (B := headC F n ia' rA' wA')
        (P' := PH F cs ns pn m0 (s + 1)) hm hpc hed ?_ ?_ (fun q hq => by cases hq)
        (fun a h => cov0 (A := testC F n it rT wT) (B := headC F n ia' rA' wA') rfl rfl rfl r0 h)
        ⟨?_, ⟨hs1, ?_, fun i' hi' => ?_⟩, ?_⟩⟩⟩)
      · refine fresh_rd hF hS r0' r1 (fun r hr hr' => ?_) rfl (fun r hr b l hb => ?_) hk
        · obtain rfl : r = 2 := by
            have : (headC F n ia' rA' wA').rs.length = 3 := rfl
            omega
          simp [headC]
        · rw [Cut.regions_get] at hb
          match r, hb with
          | 2, hb =>
            simp only [headC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
              Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            rw [e51]
            exact (pre_rec hpre hcs0).1
      · intro q hq
        simp only [headC, List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        show BinOp.apply .add .W64 (gOf (σTS s) env 3) (BinOp.apply .shl .W64 (gOf (σTS s) env 50)
          (BitVec.ofNat 64 4)) = gOf (σTS s) env 51 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e3, e50, eTS51 (by omega)]
        rfl
      · refine hcom.found (by omega) hs9 hm.df hso (fun j hj hj' => gOf_eq (σTS_hi s hj hj')) ?_
        rw [eTS40, hci]
        exact hg50
      · rw [e50]; exact hcs0
      · rw [e50] at hi'
        exact absurd hi' (Nat.not_lt_zero _)
      · rw [e51, e3, hg3, e50]
        rfl
    · -- the return
      simp only [hsn, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨hst, hex⟩, hres⟩ := hrest
      rw [hst] at hpc
      have hsn' : s + 1 = n := by omega
      obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc hex
      have hb1 : env.regions[1]? = some (reg m0 .rdi, 8 * n) := by
        have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
        show some (g 5, 8 * n) = _
        rw [h5]
      have hnw : NoWrap (reg m0 .rdi) (8 * n) := hn ▸ hparts.2.2.2.2.2.2.1.1
      refine .done _ (.inl ⟨e1, e2, e3, fun j hj => ?_, ?_, hm.df.trans hcom.1⟩)
      · have hjn : j < n := by simpa [cols, hn] using hj
        have hwr := List.all_eq_true.mp hres j (List.mem_range.mpr hjn)
        have hu := usize_leaf hm hb1 (off := 8 * j) (by omega) fun t ht => by
          have := List.all_eq_true.mp hwr t (List.mem_range.mpr ht)
          exact beq_iff_eq.mp this
        rw [cols_getElem]
        refine UsizeAt.of_eq (d := st'.data.dmem) ?_ fun _ _ => rfl
        convert hu using 2
        by_cases hj1 : j + 1 < n
        · simp only [hj1, ↓reduceIte]
          show _ = (g (40 + j)).toNat
          rw [hcom.2.2.2 j (by omega), getD_lt (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := colIndex_le cs ns[j]; omega)]
        · simp only [hj1, ↓reduceIte]
          obtain rfl : j = s := by omega
          show _ = (g 50).toNat
          rw [← hidef, ← hci, getD_lt (by omega)]
      · refine (hcom.2.1.trans (hm.sameOutside_within hA.wf (exitOk_within hex))).mono fun a h => ?_
        rcases h with h | ⟨q, hq, b, sz, hb, h1, h2⟩
        · left
          unfold scratch
          rw [inRange_iff (by rw [rsp_sub (by omega)]; omega)] at h
          rw [inRange_iff (by rw [rsp_sub hS]; omega), rsp_sub hS]
          rw [rsp_sub (by omega)] at h
          omega
        · right
          rw [List.mem_singleton] at hq
          subst hq
          rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only at h1 h2
          unfold NoWrap at hnw
          rw [inRange_iff (by rw [hn]; omega), hn]
          omega
  · -- the next column
    rw [hst] at hpc
    have hne : colOf cs g ≠ ns.getD s "" := by
      have : (tEq s).eval env = false := hasC_eval hc hcd
      rw [hT] at this
      exact of_decide_eq_false this
    have hi1 := hnext hne
    have hso := same_leaf hA rfl rfl hm (edgeOk2_within hed)
    obtain ⟨r0, r0', r1⟩ := regs01 (B := headC F n ia rA wA) hA (hi_ne σTN_hi) hn rfl rfl
    have e50 : gOf σTN env 50 = BitVec.ofNat 64 (i + 1) := by
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [add64', hg50, BitVec.ofNat_add]
    have hi1' : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have e51 : gOf σTN env 51 = reg m0 .rdx + BitVec.ofNat 64 (16 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 3) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 4)) = _
      rw [add64', show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = gOf σTN env 50 from rfl, e50, shl4',
        hi1', hg3]
    refine .done _ (.inr ⟨gOf σTN env, .inl ⟨hA.next (B := headC F n ia rA wA) (P' := PH F cs ns pn m0 s)
      hm hpc hed ?_ ?_ (fun q hq => by cases hq)
      (fun a h => cov0 (A := testC F n it rT wT) (B := headC F n ia rA wA) rfl rfl rfl r0 h)
      ⟨hcom.leaf (by omega) hs9 hm.df hso fun j hj => gOf_hi σTN_hi hj, ⟨hsr.1, ?_, fun i' hi' => ?_⟩, ?_⟩,
      by rw [e50, hi1']⟩⟩)
    · refine fresh_rd hF hS r0' r1 (fun r hr hr' => ?_) rfl (fun r hr b l hb => ?_) hk
      · obtain rfl : r = 2 := by
          have : (headC F n ia rA wA).rs.length = 3 := rfl
          omega
        simp [headC]
      · rw [Cut.regions_get] at hb
        match r, hb with
        | 2, hb =>
          simp only [headC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [e51]
          exact (pre_rec hpre hi1).1
    · intro q hq
      simp only [headC, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show BinOp.apply .add .W64 (gOf σTN env 3) (BinOp.apply .shl .W64 (gOf σTN env 50)
        (BitVec.ofNat 64 4)) = gOf σTN env 51 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rw [e50, hi1']; exact hi1
    · rw [e50, hi1'] at hi'
      by_cases h : i' < i
      · exact hsr.2.2 i' h
      · obtain rfl : i' = i := by omega
        exact hne
    · rw [e51, e50, hi1', show gOf σTN env 3 = g 3 from rfl, hg3]
  · -- past the last column: no run reaches it
    have hne : colOf cs g ≠ ns.getD s "" := by
      have : (tEq s).eval env = false := hasC_eval hc hcd
      rw [hT] at this
      exact of_decide_eq_false this
    have hlast : i + 1 = cs.length := by
      have : neI.eval env = false := hasC_eval hc hcd'
      rw [hI] at this
      simpa using this
    exact absurd (hnext hne) (by omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
