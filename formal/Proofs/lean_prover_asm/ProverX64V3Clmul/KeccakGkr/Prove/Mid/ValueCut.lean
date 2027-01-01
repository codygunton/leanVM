module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSite
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXor
public import ProverAsm.Heavy

/-!
# `AtInstance::value`'s dispatch: its end as a cut (x86-64)

`ValueEnd.cut`: from the dispatch's end, by either path, the cut `c1529` with `P1529`: the frame's words off the site's slots, the run's blocks, the
accumulators' values combining to `accM`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- A word of `c1529`: one of the head's, in the frame off the site's slots or in a region past it, or `TOPOLOGY`'s count in its slot. -/
def endWordOk (w : Write) : Bool :=
  (decide (w ∈ c1406.words) && ((decide (w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 2016 ∧ (w.off + w.n ≤ 32 ∨ 48 ≤ w.off) ∧ (w.off + w.n ≤ 72 ∨ 80 ≤ w.off) ∧
      (w.off + w.n ≤ 88 ∨ 96 ≤ w.off))) ||
    (decide (w.r ≠ 0) && match c1406.rs[w.r]? with
      | some p => decide (w.off + w.n ≤ p.2)
      | none => false))) || decide (w = ⟨0, 72, 8, .var 128⟩)

end

public section

theorem words1529_ok : c1529.words.all endWordOk = true := by decide +kernel

theorem labels1406_ok : (c1406.labels.all fun p ↦ decide (c1406.labels.lookup p.1 = some p.2)) = true := by decide +kernel

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64}

/-- **The cut after the value dispatch** (`c1529`), with `P1529`. -/
theorem ValueEnd.cut (he : Entry c) {st0 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st0 (rtRel (RelC c)))
    {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState} (hr : RunAt c lines (valBl c g) (sp1 c) σc st0.data) {st : MachineState}
    (E : ValueEnd k c g st0 lines σc lines' σ' st) : At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g st (rtRel (RelC c)) := by
  have hB := hA.p.1
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hap := hB.run.2.2
  have hv : ∀ o < 2016, (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := fun o ho ↦ toNat_add_ofNat _ _ (by omega)
  have hfr : ∀ i, 16 ≤ i → i < 2016 → (i < 32 ∨ 48 ≤ i) → (i < 72 ∨ 80 ≤ i) → (i < 88 ∨ 96 ≤ i) →
      st.data.dmem.get? (c.base + BitVec.ofNat 64 i) = st0.data.dmem.get? (c.base + BitVec.ofNat 64 i) := fun i h1 h2 h3 h4 h5 ↦ by
    have hst := he.frame_stack (i := i) h2
    refine E.same _ fun hx ↦ ?_
    have hno := off_disp (K := kitK3) hr (hr.stackX _ (.inl hst)) (KeccakGkr.Frame.not_own he.rt hr.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst)
      (hr.stackMapped he hst) (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv i h2]; omega) (fun s hs ↦ by
        have e : s = (32, 8, .lock) ∨ s = (72, 8, .kept .rbx) := by simpa [kitK3] using hs
        rcases e with rfl | rfl
        · change ¬ InRange (c.base + BitVec.ofNat 64 32) 8 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide), hv i h2]; omega
        · change ¬ InRange (c.base + BitVec.ofNat 64 72) 8 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide), hv i h2]; omega)
      (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv i h2]; omega)
    rcases hx with hx | hx | hx | hx | hx
    · exact hno (.inl hx)
    · exact he.block_not_stack hr (b := (g 131, 128 * c.X.T)) List.mem_cons_self hx hst
    · exact hno (.inr (.inl hx))
    · exact hno (.inr (.inr hx))
    · rcases hx with hx | hx <;>
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hv _ (by decide)]; omega), hv _ (by decide), hv i h2] at hx <;> omega
  have hbl : AgreeBl (blk1239 c g) st0.data.dmem st.data.dmem := fun b hb i hi ↦ by
    have hb' : b ∈ valBl c g := List.mem_cons_of_mem _ hb
    have hin := inRange_of_lt b.1 hi
    have hno := (jobByte_block (K := kitK3) he slotsIn3 hr hb' hin).disp
    refine E.same _ fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx | hx
    · exact hno (.inl hx)
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hap).1 b hb) hB.nw (hr.blockNw hb') hin hx
    · exact hno (.inr (.inl hx))
    · exact hno (.inr (.inr hx))
    · refine he.block_not_stack hr hb' hin ?_
      rcases hx with hx | hx <;> obtain ⟨j, hj, e⟩ := eq_add_of_inRange hx <;> rw [e, add_add_ofNat] <;> exact he.frame_stack (by omega)
  have hdf := E.away.df
  have hmu : AgreeOn st0.data.dmem st.data.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length) := fun i hi ↦ by
    rw [show (firstM c).mu.length = 16 from muM_length he] at hi
    rw [ofNat_fr, add_add_ofNat]
    exact hfr _ (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))
  have hP : P1529 c g st.data := {
    k := hB.k.keep (hbl.of_sub fun b hb ↦ by simp [blk1239, hb]) hmu hdf
    ai := hB.ai.keep hbl
    T := hB.T
    T57 := hB.T57
    T1 := hB.T1
    cnt := hB.cnt
    run := ⟨⟨lines', σ', E.away.run⟩, hB.run.2.1, hap⟩
    acc := E.acc }
  have hb0 : (c1406.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hregs : (c1529.envAt k g st.data).regions = (c1406.envAt k g st0.data).regions := rfl
  have hbase : ∀ r, (c1529.envAt k g st.data).base r = (c1406.envAt k g st0.data).base r := fun r ↦ by unfold Env.base; rw [hregs]
  have hbase0 : (c1406.envAt k g st0.data).base 0 = c.base := Env.base_eq hb0
  -- A byte of a region past the frame is as at the head.
  have hreg : ∀ {p}, InRegs (c1406.envAt k g st0.data) p → ¬ Out c p ∧ (c.m0.dmem.get? p).isSome := topo_regByte he hA rfl rfl
  have hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c1406.envAt k g st0.data).regions[r]? = some (b, n) → Mapped st.data.dmem b n :=
    fun r b n hrb i hi ↦ by
      obtain ⟨hno, hm⟩ := hreg ⟨r, b, n, hrb, inRange_of_lt b hi⟩
      refine E.kept _ (fun hx ↦ ?_) (hA.wf.mapped r b n hrb i hi)
      have h3 : c.σ.own (b + BitVec.ofNat 64 i) ∨ Unm c.m0 (b + BitVec.ofNat 64 i) ∨ oldLine c (b + BitVec.ofNat 64 i) := by
        rcases hx with hx | hx | ⟨w, hw, hx⟩
        · exact hr.born (.inl hx)
        · exact hr.born (.inr hx)
        · exact hr.linesFrom w hw _ hx
      exact (born3_out h3).elim hno (not_unm_of_isSome hm)
  have hvals : ∀ w ∈ c1406.words, w.v.eval (c1529.envAt k g st.data) = w.v.eval (c1406.envAt k g st0.data) := fun w hw ↦ by
    have hg : ∀ w ∈ c1406.words, w.v.ghostOff (fun _ ↦ false) = true := by decide +kernel
    have hvars : ∀ i, (fun _ ↦ false : Nat → Bool) i = false → (c1529.envAt k g st.data).vars i = (c1406.envAt k g st0.data).vars i := fun _ _ ↦ rfl
    exact Sym.eval_ghostOff hvars hregs w.v (hg w hw)
  refine Away.enter he E.away (B := c1529) E.pc rfl rfl rfl rfl (fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp labels1406_ok p hp)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) rfl rfl rfl (by decide) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    (bound_frame (B := c1529) (d := st.data) he hA rfl rfl rfl) hmap hP
  · obtain rfl : p = (.rsp, .ptr 0 16) := by simpa [c1529, topoCut, topoCut0, base] using hp
    show reg st.data .rsp = (c1529.envAt k g st.data).base 0 + BitVec.ofInt 64 16
    rw [hbase, hbase0]
    exact E.rsp
  · have hok := List.all_eq_true.mp words1529_ok w hw
    unfold endWordOk at hok
    rcases Bool.or_eq_true_iff.mp hok with hok | hok
    · obtain ⟨h1, hok⟩ := Bool.and_eq_true_iff.mp hok
      have h1 := of_decide_eq_true h1
      have hkn := hA.m.known w h1 i hi
      rw [hbase, hvals w h1]
      refine Eq.trans ?_ hkn
      rcases Bool.or_eq_true_iff.mp hok with hok | hok
      · obtain ⟨h0, o1, o2, o3, o4, o5⟩ := of_decide_eq_true hok
        rw [h0, hbase0]
        exact hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨h0, h4⟩ := Bool.and_eq_true_iff.mp hok
        have h0 := of_decide_eq_true h0
        split at h4
        swap
        · cases h4
        next p hrp =>
        have h4 := of_decide_eq_true h4
        have hrb : (c1406.envAt k g st0.data).regions[w.r]? = some (g p.1, p.2) := by
          show (c1406.regions g)[w.r]? = _
          rw [Cut.regions_get, hrp]
          rfl
        rw [show (c1406.envAt k g st0.data).base w.r = g p.1 from Env.base_eq hrb]
        have hin : InRange (g p.1) p.2 (g p.1 + BitVec.ofNat 64 (w.off + i)) := inRange_of_lt _ (by omega)
        obtain ⟨hno, hm⟩ := hreg ⟨w.r, _, _, hrb, hin⟩
        refine E.away.same _ fun hx ↦ ?_
        rcases hx with (hx | hx) | hx | hx
        · exact hx
        · have hap := hA.wf.disjointOf 0 w.r c.base (g p.1) 2016 p.2 (show 0 ∉ c1406.ro by decide) (Ne.symm h0) hb0 hrb
          exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (hA.wf.noWrap 0 _ _ hb0) (hA.wf.noWrap w.r _ _ hrb) hin
            (Nat.lt_of_lt_of_le hx (by decide))
        · exact hno hx
        · exact not_unm_of_isSome hm hx
    · obtain rfl := of_decide_eq_true hok
      rw [hbase, hbase0]
      show st.data.dmem.get? (c.base + BitVec.ofNat 64 (72 + i)) = some (Sym.byteOf (g 128) i)
      have hi : i < 8 := hi
      rw [← add_add_ofNat]
      exact ProverX64V3Clmul.BitFold.bytes_of_wordAt E.slot i hi

end

#guard_axioms ValueEnd.cut

end ProverX64V3Clmul.KeccakGkr.Prove
