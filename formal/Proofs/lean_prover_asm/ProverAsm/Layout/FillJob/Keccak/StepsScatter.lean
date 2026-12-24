module

public import ProverAsm.Layout.FillJob.Keccak.StepsPerm

/-!
# `KECCAK`'s block closure: the scatter of a group

`cA q`: the walk stores lane `i` of state `4 q + j` from `inLoc[i]` to the permuted states (`AOk`), so the first
`4 q + 4` are permuted (`outs_scatter`); RBX less four; another group to its head `cGr (q + 1)` (`aCond`), else to
`cR`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff FrameAt)

@[expose] public section

/-- `2^64 - c` plus `v ≥ c`, 64 bits, is `v - c`. -/
theorem add_neg_ofNat (c v : Nat) (hc : c ≤ v) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ 64 - c) + BitVec.ofNat 64 v = BitVec.ofNat 64 (v - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- RBX less four, as `cA` computes it. -/
theorem aSub_eval [Kraken.Labels] {E : Env} {v : Nat} (hv : 4 ≤ v) (hv32 : v ≤ 32)
    (h : E.vars 101 = BitVec.ofNat 64 v) :
    (Sym.bin .add .W64 (.lit 18446744073709551612) (.var 101)).eval E = BitVec.ofNat 64 (v - 4) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [show (18446744073709551612 : Nat) = 2 ^ 64 - 4 by norm_num]
  exact add_neg_ofNat 4 v hv (by omega)

/-- **`cA`'s test**: another group, RBX less four not zero. -/
theorem aCond_eval [Kraken.Labels] {E : Env} {v : Nat} (hv : 4 ≤ v) (hv32 : v ≤ 32)
    (h : E.vars 101 = BitVec.ofNat 64 v) : aCond.eval E = !decide (v = 4) := by
  simp only [aCond, SBool.eval]
  rw [aSub_eval hv hv32 h]
  have hv' : v - 4 ≤ 28 := by omega
  generalize hw : v - 4 = w at hv'
  rw [show v = w + 4 by omega]
  simp only [Sym.eval, CmpOp.apply, low_W64]
  interval_cases w <;> decide

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- A leaf's writes in ranges of region 0 within the frame are within the frame. -/
theorem writesWithin_frame {S : SState} {l : List (Nat × Nat × Nat)} (h : writesWithin S l = true)
    (hl : ∀ q ∈ l, q.1 = 0 ∧ q.2.2 ≤ frameSize + 8) : writesWithin S [(0, 0, frameSize + 8)] = true := by
  simp only [writesWithin, List.all_eq_true, List.any_eq_true, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  intro w hw
  obtain ⟨q, hq, ⟨hr, -⟩, hle⟩ := h w hw
  obtain ⟨h0, hhi⟩ := hl q hq
  exact ⟨⟨by rw [← hr, h0], Nat.zero_le _⟩, by omega⟩

/-- **A frame byte the leaf does not write** (it writes ranges of region 0): as before the walk. -/
theorem frame_same_l (hJ : Start J) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8)) {S : SState}
    {d : MachineData} (hm : Match (A.envAt k g st.data) S d) {l : List (Nat × Nat × Nat)}
    (hw : writesWithin S l = true) (hl : ∀ q ∈ l, q.1 = 0)
    {o : Nat} (ho : o < frameSize) (hout : ∀ q ∈ l, o + 8 < q.2.1 ∨ q.2.2 ≤ o + 8) :
    d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have hn : ¬ InLim (A.envAt k g st.data) l (rspOf J.m0 + BitVec.ofNat 64 o) := fun h => by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have h0q := hl q hq
    rw [h0q, Fragment.region0 hA h0 st.data, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [frame_off_toNat hJ ho, Fragment.fragBase_toNat h8] at h1 h2
    have := hout q hq
    omega
  exact hm.sameOutside_within hA.wf hw _ hn

/-- **A lane `cA` stores** (`aSym`): the word its location holds. -/
theorem aSym_eval {q : Nat} {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k J.m0 8 J.Out H0 (cA q) P g st) {L : ProverAsm.Keccak.X64.Loc} {j : Nat} {v : UInt64}
    (h : LocIs J st.data L j v) : (aSym L j).eval ((cA q).envAt k g st.data) = v.toBitVec := by
  have hE0 : ((cA q).envAt k g st.data).base 0 = Fragment.fragBase J.m0 :=
    Env.base_eq (Fragment.region0 hA (size := frameSize) rfl st.data)
  cases L with
  | reg r => exact h
  | slot o =>
    show ((cA q).envAt k g st.data).load 0 (o + 8 + 8 * j) 8 = _
    rw [← (show loadW st.data (rspOf J.m0 + BitVec.ofNat 64 (o + 8 * j)) = v.toBitVec from h)]
    unfold loadW Env.load
    rw [hE0]
    congr 2
    refine List.map_congr_left fun u _ => ?_
    rw [show o + 8 + 8 * j + u = (o + 8 * j + u) + 8 by omega, frag_off, add_off]
    rfl

/-- **The permuted states after the scatter of group `q`**: the first `4 q + 4`. -/
theorem outs_scatter (hJ : Start J) {q : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 (cA q) (AAt J q) g st) {S : SState} {d : MachineData}
    (hm : Match ((cA q).envAt k g st.data) S d)
    (hw : (List.finRange 25).all (fun i => (List.range 4).all fun j => (List.range 8).all fun u =>
      findWrite 0 (10000 + 800 * q + 200 * j + 8 * i + u) S.mem == some (aSym inLoc[i] j, u)) = true)
    (hwb : writesWithin S [(0, 1768, 2568), (0, 10000 + 800 * q, 10800 + 800 * q)] = true) :
    J.Outs (4 * q + 4) d := by
  obtain ⟨hO, hq4, -, -, hloc⟩ := hA.p
  have hn32 := (Job.n_bounds hJ hO.1.2.1).2.1
  have hr : runRows = 32 := rfl
  intro j' hj' b hb
  rw [lanesBytes_length] at hb
  have hj32 : j' < 32 := hj'
  by_cases hg : 4 * q ≤ j' ∧ j' < 4 * q + 4
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 4, j' = 4 * q + j := ⟨j' - 4 * q, by omega, by omega⟩
    obtain ⟨l, hl, u, hu, rfl⟩ : ∃ l < 25, ∃ u < 8, b = 8 * l + u :=
      ⟨b / 8, by omega, b % 8, Nat.mod_lt _ (by decide), by omega⟩
    have hf : findWrite 0 (10000 + 800 * q + 200 * j + 8 * l + u) S.mem = some (aSym inLoc[l] j, u) := by
      have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hw ⟨l, hl⟩ (List.mem_finRange _)) j
        (List.mem_range.mpr hj)) u (List.mem_range.mpr hu)
      exact beq_iff_eq.mp this
    have hb8 := leaf_frame_byte hA rfl hm (o := 9992 + 200 * (4 * q + j) + (8 * l + u))
      (by simp only [frameSize]; omega)
      (by rw [show 9992 + 200 * (4 * q + j) + (8 * l + u) + 8 = 10000 + 800 * q + 200 * j + 8 * l + u by omega]
          exact hf)
    have hv := aSym_eval hA (hloc ⟨l, hl⟩ j hj)
    simp only [Fin.getElem_fin] at hv
    rw [add_off, hb8, ← List.getElem?_eq_getElem, lanesBytes_get? _ hl hu, hv]
    have he : J.outp (4 * q + 4) (4 * q + j) = LeanVM.Semantics.keccakF1600 (J.inp (4 * q + j)) := by
      unfold Job.outp
      simp only [show 4 * q + j < 4 * q + 4 by omega, ↓reduceIte]
    rw [he]
    simp [hl]
  · have h := hO.2.2.1 j' hj' b (by rw [lanesBytes_length]; exact hb)
    have he : J.outp (4 * q + 4) j' = J.outp (4 * q) j' := by
      unfold Job.outp
      by_cases h1 : j' < 4 * q
      · simp only [h1, show j' < 4 * q + 4 by omega, ↓reduceIte]
      · simp only [h1, show ¬ j' < 4 * q + 4 by omega, ↓reduceIte]
    simp only [he]
    rw [add_off] at h ⊢
    rw [frame_same_l hJ hA rfl hm hwb (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl)
      (by simp only [frameSize]; omega) (fun q' hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp only <;> omega)]
    exact h

omit [Host] in
theorem rs_le_cA_cGr (q : Nat) : (cGr (q + 1)).rs.length ≤ pOf edgeCap (cA q) (cGr (q + 1)) := by
  have h1 : (cA q).rs = (cA 0).rs := rfl
  have h2 : (cGr (q + 1)).rs = (cGr 1).rs := rfl
  have h3 : (cGr (q + 1)).i = (cGr 1).i := rfl
  simp only [pOf, edgeCap, regIdxOf, h1, h2, h3]
  decide +kernel

omit [Host] in
theorem rs_le_cA_cR (q : Nat) : cR.rs.length ≤ pOf edgeCap (cA q) cR := by
  have h1 : (cA q).rs = (cA 0).rs := rfl
  simp only [pOf, edgeCap, regIdxOf, h1]
  decide +kernel

omit [Host] in
theorem mem_grKeep {x : Nat} (h : x ∈ postKeep) : x ∈ grKeep := List.mem_append_left _ h

/-- **`cA q`'s step**: the scatter, to the next group's head or to `cR`. -/
theorem step_cA_of (hJ : Start J) (hp : Placed code k) {q : Nat} (hq : q < 8) {lv : List Leaf}
    (hw : run code jt cuts (cA q).i (cA q).S = some lv) (hck : AOk q lv = true)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 (cA q) (AAt J q) g st) :
    Eventually (step1 Host.exe) (fun st' => (q + 1 < 8 ∧ ∃ g', At2 k J.m0 8 J.Out H0 (cGr (q + 1)) (GrAt J (q + 1) false) g' st') ∨
      ∃ g', At2 k J.m0 8 J.Out H0 cR (fun g m => OAt J (4 * (J.n / 4)) g m ∧ R14At J g) g' st') st := by
  obtain ⟨hO, hq4, h101, h114, -⟩ := hA.p
  obtain ⟨⟨hC, hlt, hW, hbuf⟩, hL, -, -⟩ := hO
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨-, hn32, -⟩ := Job.n_bounds hJ hlt
  have hn32' : J.n ≤ 32 := hn32
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have hv4 : 4 ≤ 4 * (J.n / 4) - 4 * q := by omega
  have hv32 : 4 * (J.n / 4) - 4 * q ≤ 32 := by omega
  have hck' := List.all_eq_true.mp hck
  set E := (cA q).envAt k g st.data with hE
  have hcond := aCond_eval (E := E) hv4 hv32 h101
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hH => ?_)
  · have h := hck' lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · rw [beq_iff_eq.mp h.1.1]; trivial
    · rw [beq_iff_eq.mp h.1.1.1]; trivial
  obtain ⟨hm, hc, hpc⟩ := hH
  have h := hck' lf hlf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hwr, hwb⟩, hcase⟩ := h
  have hO' : J.Outs (4 * q + 4) st'.data := outs_scatter hJ hA hm hwr hwb
  have hwf := writesWithin_frame hwb fun q' hq' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> exact ⟨rfl, by simp only [frameSize]; omega⟩
  have hs3 : ∀ o, o < frameSize → (o < 1760 ∨ (2560 ≤ o ∧ o < 9992 + 800 * q) ∨ 10792 + 800 * q ≤ o) →
      st'.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
    fun o ho hout => frame_same_l hJ hA rfl hm hwb (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) ho
      (fun q' hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp only <;> omega)
  have hbufK := buf_keep hbuf fun i hi => hs3 _ (by simp only [bufOff, frameSize, runRows] at hi ⊢; omega)
    (.inr (.inr (by simp only [bufOff]; omega)))
  have hLK := lanes_keep hL fun i hi => hs3 _ (by simp only [frameSize]; omega) (.inr (.inl (by omega)))
  rcases hcase with ⟨⟨⟨hs, hcd⟩, hq7 | ⟨⟨hok, hkp⟩, hsv⟩⟩⟩ | ⟨⟨⟨hs, hcd⟩, hok⟩, hkp⟩
  · -- the last group cannot go on
    exfalso
    rw [beq_iff_eq] at hcd
    rw [hcd] at hc
    have h1 := hc.1
    dsimp only at h1
    rw [hcond] at h1
    simp only [decide_eq_true_eq] at hq7
    subst hq7
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
    omega
  · -- to the next group's head
    rw [beq_iff_eq] at hs hcd
    rw [hcd] at hc
    have h1 := hc.1
    dsimp only at h1
    rw [hcond] at h1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1
    rw [hs] at hpc
    have hq1 : q + 1 < 8 := by omega
    set σ := kσ (cA q) (cGr (q + 1)) lf.S
    have ek : ∀ x ∈ grKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hkp (env := E) hx
    have e101 : gOf σ E 101 = BitVec.ofNat 64 (4 * (J.n / 4) - 4 * (q + 1)) := by
      rw [gOf_of_sv (sv_of_svIs hsv (List.mem_singleton_self _)), aSub_eval hv4 hv32 h101,
        show 4 * (J.n / 4) - 4 * q - 4 = 4 * (J.n / 4) - 4 * (q + 1) by omega]
    have hbase : ((cGr (q + 1)).envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
      rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8)
        (by show ((cGr (q + 1)).regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
    refine .done _ (.inl ⟨hq1, gOf σ E, hA.next (B := cGr (q + 1)) (σ := σ) (p := pOf edgeCap (cA q) (cGr (q + 1)))
      (lim := dirtyAll) hm hpc hok (fresh2_none (rs_le_cA_cGr q)) (fun q hq => absurd hq List.not_mem_nil)
      (align_ok h32 h8 hnw hbase)
      (fun a h => .inl (by
        rcases inLim_append.mp (h.resolve_right id) with h | h <;>
          exact inLim_keep (A := cA q) (B := cGr (q + 1)) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h))
      ⟨⟨⟨common_leaf hJ hA rfl hC hm hwf fun x hx => ek x (mem_grKeep (keepG_postKeep hx)), hlt,
          hW.keep fun x hx => ek x (mem_grKeep (mem_postKeep hx)), hbufK⟩, hLK, hO', by omega⟩,
        by omega, e101, (ek 114 (by decide)).trans h114, fun h => nomatch h⟩⟩)
  · -- to `cR`
    rw [beq_iff_eq] at hs hcd
    rw [hcd] at hc
    have h1 := hc.1
    dsimp only at h1
    rw [hcond] at h1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h1
    rw [hs] at hpc
    set σ := kσ (cA q) cR lf.S
    have ek : ∀ x ∈ grKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hkp (env := E) hx
    have hbase : (cR.envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
      rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8)
        (by show (cR.regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
    have hnq : 4 * (J.n / 4) = 4 * q + 4 := by omega
    refine .done _ (.inr ⟨gOf σ E, hA.next (B := cR) (σ := σ) (p := pOf edgeCap (cA q) cR)
      (lim := dirtyAll) hm hpc hok (fresh2_none (rs_le_cA_cR q)) (fun q hq => absurd hq List.not_mem_nil)
      (align_ok h32 h8 hnw hbase)
      (fun a h => .inl (by
        rcases inLim_append.mp (h.resolve_right id) with h | h <;>
          exact inLim_keep (A := cA q) (B := cR) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h))
      ⟨by
        rw [hnq]
        exact ⟨⟨common_leaf hJ hA rfl hC hm hwf fun x hx => ek x (mem_grKeep (keepG_postKeep hx)), hlt,
          hW.keep fun x hx => ek x (mem_grKeep (mem_postKeep hx)), hbufK⟩, hLK, hO', by omega⟩,
        (ek 114 (by decide)).trans h114⟩⟩)

/-- **`cA q`'s step**, from its walk. -/
theorem step_cA (hJ : Start J) (hp : Placed code k) {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop}
    (hf : FactOk fact) {q : Nat} (hq : q < 8) {lv : List Leaf} (hw : run code jt cuts (cA q).i (cA q).S = some lv)
    (hck : AOk q lv = true) : StepOk fact k J (70 + 4 * q) := by
  intro g st hA
  rw [node_cA q hq, hf J _ (by omega), preFact_cA J hq] at hA
  refine (step_cA_of hJ hp hq hw hck hA).mono fun st' h => .inr ?_
  rcases h with ⟨hq1, g', h⟩ | ⟨g', h⟩
  · refine ⟨67 + 4 * (q + 1), g', ?_, ?_⟩
    · rw [node_cGr _ hq1, hf J _ (by omega), preFact_cGr J hq1]
      exact h
    · simp only [μ, preCuts_length, show 67 + 4 * (q + 1) < 100 by omega, show 70 + 4 * q < 100 by omega,
        ↓reduceIte]
      omega
  · refine ⟨99, g', ?_, ?_⟩
    · rw [show node 99 = cR from rfl, hf J 99 (by decide), preFact_cR]
      exact h
    · simp only [μ, preCuts_length, show (99 : Nat) < 100 by decide, show 70 + 4 * q < 100 by omega, ↓reduceIte]
      omega

/-- **The groups' scatters' steps**, groups `0` to `7`. -/
theorem steps_cA (hJ : Start J) (hp : Placed code k) {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop}
    (hf : FactOk fact) : ∀ q < 8, StepOk fact k J (70 + 4 * q) := by
  intro q hq
  interval_cases q
  · exact step_cA hJ hp hf (by decide) wA0 (chk_cA0 _ wA0)
  · exact step_cA hJ hp hf (by decide) wA1 (chk_cA1 _ wA1)
  · exact step_cA hJ hp hf (by decide) wA2 (chk_cA2 _ wA2)
  · exact step_cA hJ hp hf (by decide) wA3 (chk_cA3 _ wA3)
  · exact step_cA hJ hp hf (by decide) wA4 (chk_cA4 _ wA4)
  · exact step_cA hJ hp hf (by decide) wA5 (chk_cA5 _ wA5)
  · exact step_cA hJ hp hf (by decide) wA6 (chk_cA6 _ wA6)
  · exact step_cA hJ hp hf (by decide) wA7 (chk_cA7 _ wA7)

end

end

end ProverAsm.Layout.FillJob.Keccak
