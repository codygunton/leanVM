module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Loop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.CallRule
-- The walk's state at the stop, whose RDI the proof reads.
import all ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Plan::new::{closure#0}` (x86-64): the ids' growth

- `go_grow` (212 to 219): `realloc`. `go_grown` (219 to 159): its failure stops the run.
- `go_ids`: the loop, `4 r + 4` segment ends for `r` hints left.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

public section

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {t : Nat}

/-- **`realloc` of the ids' block** (212 to 219). -/
theorem go_grow (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code k) {r n : Nat} (hA : c.x.At k cur grow (P_grow c t r cur) g st)
    (ih : ∀ cur' g' st2, c.x.At k cur' grown (P_grown c t r cur') g' st2 → GO rt tb stop c n cur' st2) : GO rt tb stop c (n + 1) cur st := by
  obtain ⟨hs, h, names, pr, p, ids, hC, h29, hN, hrl, hI, h45, hMr, hf, h54, h34⟩ := hA.at2.p
  refine .runs (hA.walk hp wGrow ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  have hw := callOk2_within ok_grow
  have hk1 := hm.kept_ro hA.at2.wf
  have hsame : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hC1 := hC.frame he (g' := g) hm.df hk1 (fun _ _ ↦ rfl) rfl rfl rfl hsame
  have hN1 := hN.leaf he hA rfl hC hm hw (by decide) (by decide)
  have hI1 := hI.frame he hC hsame
  have b0 := base0 (B := grow) (more := []) rfl hC.bg k st.data
  obtain ⟨r1, r2, r3⟩ := call_grow
  have hsp : rspOf st'.data = c.base := by
    refine (hm.regs .rsp _ r1).trans ?_
    show (grow.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [b0]
    exact BitVec.add_zero _
  have hdi : reg st'.data .rdi = g 43 := hm.regs .rdi _ r2
  have hsi : (reg st'.data .rsi).toNat = 4 * (g 54).toNat := by
    refine toNat_of_ofNat ((hm.regs .rsi _ r3).trans ?_) (by omega)
    show BinOp.apply .mul .W64 (g 54) (BitVec.ofNat 64 4) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hgg : ∀ d : MachineData, (∀ j, j < 41 ∨ j = 45 → gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) d j = g j) ∧
      gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) d 47 = reg d .rax ∧ gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) d 44 = g 54 := fun d ↦
    ⟨fun j hj ↦ by
      have h : List.find? (fun q : Reg64 × Nat ↦ q.2 == j) [(.rax, 47)] = none := by
        rw [List.find?_eq_none]
        intro q hq
        obtain rfl := List.mem_singleton.mp hq
        simp only [beq_iff_eq]
        omega
      have h2 : gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) d j = gOf σRealloc (grow.envAt k g st.data) j := by
        unfold gC
        rw [h]
        rfl
      rw [h2]
      rcases hj with hj | rfl
      · exact gOf_lt (m := 41) (by decide) hj _
      · rfl, rfl, rfl⟩
  have hmem : (g 43, 4 * (g 44).toNat) ∈ cur := hC1.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hpos := hI.pos
  refine go_call (.realloc (hA.heap (CC.ok he) (show 0 < frameSize by decide) hbud hk1 hsp (by call_rule hC1.df)) hpc.1 hmem hdi (by omega) fun st2 bs' hres ↦ ?_)
  obtain ⟨g1, g2, g3⟩ := hgg st2.data
  have hat : ∀ {cs' rest : List Region} {X : BitVec 64 → Prop}, CallBack (c.S + frameSize) c.S c.R c.W c.m0 rest X st' st2 →
      Framed (c.S + frameSize) c.R c.W c.m0 rest c.S (fun _ ↦ False) st'.data st'.data.dmem cs' st2.data.dmem → BaseG c (gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) st2.data) →
      P_grown c t r (cs' ++ rest) (gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) st2.data) st2.data → GO rt tb stop c n (cs' ++ rest) st2 :=
    fun hb hf hbg hP ↦ ih _ _ st2 (hA.call (cur := cur) (CC.ok he) hm rfl ok_grow (hb.pc.trans hpc.2) hsp hb.rsp hb.regs hf (fun _ h ↦ h.elim) rfl hC.bg.base rfl
      (show ∀ r < 6, r ∈ grown.ro ↔ r ∈ baseRo by decide) hbg.base (fun q hq ↦ by cases hq)
      (fun q hq ↦ align_ok he (base_at (B := grown) (more := []) rfl hbg k _ (r := 0) (by decide) rfl) q hq) hP)
  rcases hres with ⟨h0, hb, rfl, hcs⟩ | ⟨hb, hnew, -, hby, rfl⟩
  · -- it failed
    obtain ⟨hf', hC2, -, -⟩ := heap_back (cs := []) (cs' := []) (own' := h.blocks ++ idsBlk (g 43) (g 44).toNat) he hA hk1 hsp hC1 (.refl _) hb
      (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil hC1.perm (fun q hq ↦ (InWords.right hq).perm hC1.perm.symm)
      (g' := gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) st2.data) fun j hj ↦ g1 j (.inl (by omega))
    exact hat (cs' := []) hb hf' hC2.bg ⟨hC2.bg, fun _ ↦ hcs, .inl (g2.trans h0)⟩
  · -- the new block
    rw [hsi] at hnew hby ⊢
    have hpe : cur.Perm ([(g 43, 4 * (g 44).toNat)] ++ cur.erase (g 43, 4 * (g 44).toNat)) := List.perm_cons_erase hmem
    have hpr : (cur.erase (g 43, 4 * (g 44).toNat)).Perm (h.blocks ++ prevBlocks hs c.start t) := by
      have h1 : cur.Perm ((g 43, 4 * (g 44).toNat) :: (h.blocks ++ prevBlocks hs c.start t)) := hC1.perm.trans (by
        rw [idsBlk, List.append_assoc]
        exact List.perm_middle)
      have := h1.erase (g 43, 4 * (g 44).toNat)
      rwa [List.erase_cons_head] at this
    obtain ⟨hf', hC2, h1, h2⟩ := heap_back (cs := [(g 43, 4 * (g 44).toNat)]) (cs' := [(reg st2.data .rax, 4 * (g 54).toNat)])
      (own' := h.blocks ++ idsBlk (reg st2.data .rax) (g 54).toNat) he hA hk1 hsp hC1 hpe hb
      (fun q ⟨b, hb, hq⟩ ↦ by obtain rfl := List.mem_singleton.mp hb; exact hnew.off q hq)
      (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact ⟨hnew.ne, hnew.pos, hnew.mapped, hnew.noWrap, hnew.top⟩) (List.pairwise_singleton _ _)
      ((List.Perm.append_left _ hpr).trans (by rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
      (fun q hq ↦ (InWords.right hq).perm hpr.symm)
      (g' := gC σRealloc [(.rax, 47)] [] (grow.envAt k g st.data) st2.data) fun j hj ↦ g1 j (.inl (by omega))
    refine hat (cs' := [(reg st2.data .rax, 4 * (g 54).toNat)]) hb hf' hC2.bg ⟨hC2.bg, fun h0 ↦ absurd (g2.symm.trans h0) hnew.ne, .inr ⟨hs, h, names, pr, p, ids, by rw [g2, g3]; exact hC2,
      (g1 _ (.inl (by decide))).trans h29, hN1.back he hC1 hC2 (by omega) h1 fun q hq ↦ h2 q ((InWords.left hq).perm hpr.symm), hrl, ?_,
      (g1 _ (.inr rfl)).trans h45, by rw [g3]; omega, ?_⟩⟩
    · rw [g2, g3]
      refine ⟨by omega, by omega, by omega, fun i hi ↦ Next.word_copy (hI1.vals i hi) fun j hj ↦ ?_⟩
      rw [addr_add, addr_add]
      have hj' : 4 * i + j < 4 * (g 44).toNat := by have := hI.len; omega
      have hmn : min (4 * (g 44).toNat) (4 * (g 54).toNat) = 4 * (g 44).toNat := by omega
      rw [hmn] at hby
      rw [hby (4 * i + j) (by simpa [NativeRustcX64.bytesOf] using hj')]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((hC1.held.own _ hmem).1 (4 * i + j) hj')
      rw [hb]
      rfl
    · obtain ⟨v, v1, v2⟩ := hMr
      exact ⟨v, (congrArg (BitVec.setWidth 32) (g1 35 (.inl (by decide)))).trans v1, v2⟩

/-- **After `realloc`** (219 to 159). -/
theorem go_grown (he : c.Entry) (hp : Placed code k) (hstp : ∀ st, Runtime.AllocAbort st → stop st) {r n : Nat}
    (hA : c.x.At k cur grown (P_grown c t r cur) g st) (ih : ∀ g' st2, c.x.At k cur store (P_store c t r cur) g' st2 → GO rt tb stop c n cur st2) :
    GO rt tb stop c n cur st := by
  obtain ⟨hbg, hcz, hP⟩ := hA.at2.p
  have hz : ((SBool.cmp .eq .W64 (.bin .and .W64 (.var 47) (.var 47)) (.lit 0)).not).eval (grown.envAt k g st.data) = decide (g 47 ≠ 0#64) := by
    rw [eval_not, eval_isZero, decide_not]
    rfl
  refine .runs (hA.walk hp wGrown ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (ih (gOf σGrown (grown.envAt k g st.data)) st' ?_)),
    fun st' ⟨hm, hc2, hpc⟩ ↦ .done _ (.inl (hstp _ (.of_raw hpc.1 (by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 4) (by decide +kernel)]
      exact (by decide : (4#64 : BitVec 64) ≠ 0)) (hcz (Decidable.of_not_not (of_decide_eq_false (hz.symm.trans hc2.1))))))), trivial⟩)
  obtain ⟨hs, h, names, pr, p, ids, hC, h29, hN, hrl, hI, h45, hlt, v, v1, v2⟩ := hP.resolve_left (fun h0 ↦ (of_decide_eq_true (hz.symm.trans hc.1)) h0)
  have hw := edgeOk2_within ok_grown
  have hg : ∀ j < 43, gOf σGrown (grown.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 43) (by decide) hj _
  have hsm : ∀ q, ¬ InRange c.base (frameSize + 8) q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  have hC' := hC.frame he (g' := gOf σGrown (grown.envAt k g st.data)) hm.df (hm.kept_ro hA.at2.wf) (fun j hj ↦ hg j (by omega)) (hg _ (by decide))
    (hg _ (by decide)) (hg _ (by decide)) hsm
  refine at_store he hA hm hpc ok_grown ⟨hs, h, names, pr, p, ids, hC', (hg _ (by decide)).trans h29, hN.leaf he hA rfl hC hm hw (by decide) (by decide), hrl,
    hI.frame he hC hsm, h45, ⟨v, ?_, v2⟩, hlt, store_eval (E := grown.envAt k g st.data) (b := .var 47) rfl h45⟩
  rw [← v1]
  show BitVec.setWidth 32 (UnOp.apply .trunc .W32 (g 35)) = BitVec.setWidth 32 (g 35)
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BitVec.toNat_setWidth, toNat_ext, toNat_low, Width.bits]
  exact Nat.mod_mod _ _

/-- **The loop over the task's hints**, `r` left. -/
theorem go_ids (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code k) (hstp : ∀ st, Runtime.AllocAbort st → stop st)
    (hNx : NextFn rt c.S tb stop) {E : Nat} (hEnd : ∀ m, E ≤ m → ∀ cur' g' st2, c.x.At k cur' freed (P_end c t cur') g' st2 → GO rt tb stop c m cur' st2) :
    ∀ (r m : Nat), 4 * r + 4 + E ≤ m → ∀ cur g st, c.x.At k cur loop (P_loop c t r cur) g st → GO rt tb stop c m cur st
  | r, m, hm, cur, g, st, hA => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    refine go_loop he hp hNx hA fun cur' g' st2 h ↦ go_next2 he hbud hp h hEnd (fun r' hr g2 st3 h2 ↦ ?_) (fun r' hr g2 st3 h2 ↦ ?_) (by omega)
    · exact .runs ((run_store he hp h2).monoR fun st4 ⟨g4, h4⟩ ↦ .inr (go_ids he hbud hp hstp hNx hEnd r' m (by omega) _ g4 st4 h4))
    · refine .runs ((run_hint2 he hp h2).monoR fun st4 ⟨g4, h4⟩ ↦ .inr ?_)
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      refine go_grow he hbud hp h4 fun cur5 g5 st5 h5 ↦ go_grown he hp hstp h5 fun g6 st6 h6 ↦ ?_
      exact .runs ((run_store he hp h6).monoR fun st7 ⟨g7, h7⟩ ↦ .inr (go_ids he hbud hp hstp hNx hEnd r' m (by omega) _ g7 st7 h7))

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
