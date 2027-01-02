module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.End
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `open`: the result and the return (x86-64)

- `en_out`: from `3164` to `3181`: the result's `48` bytes are written and the steps' point is freed;
- `en_frees`: to `3201`: the slots' point, the two tables of weights and the inputs' weights are freed;
- `en_ret`: the saved registers and the return;
- `end_run`: from `3058` to the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive vecBlock)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

public section

section
variable [Host] {k S Sa Sr i j : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {inP ptP ob : BitVec 64} {sl np wt : BitVec 64 × Nat} {f g h p : Nat → E} {sp sp2 : Sponge} {pf pf2 : List UInt8} {pv : VecHdr} {σ σ' : RtState} {st st' : MachineState}
  {bl : List Region}

/-- The result's bytes as a region of a walk. -/
theorem out_reg (he : OEntry c) {d : MachineData} (R : ORun c lines bl sp pf pv σ d) : Reg1 c.dc d (c.out, 48) := by
  have hr : ∀ q, InRange c.out 48 q → ¬Born σ d.dmem q := fun q hq ↦ R.fix_off he (.inr (.inr (out_rs hq)))
  refine ⟨by show 0 < 48; decide, fun t ht ↦ ?_, (he.rsOk (c.out, 48) (List.mem_cons_self ..)).1, fun q hq hin ↦ (he.rsOff q (out_rs hq)).1 (he.stk_ret (he.frameOk.1.frame_stk hin))⟩
  have := hr _ (inRange_of_lt c.out (show t < 48 from ht))
  refine Classical.byContradiction fun hn ↦ this (.inr ?_)
  cases hq : d.dmem.get? (c.out + BitVec.ofNat 64 t) <;> simp_all

/-- A word of the result stays when a block is freed. -/
theorem out_word (he : OEntry c) (R : ORun c lines bl sp pf pv σ st.data) {b : Region} (hb : b ∈ bl) {rs : List Reg64} {dr : List (Nat × Nat)} (K : Ke c rs dr (InRange b.1 b.2) (fun _ ↦ False) σ σ' st st') {o v : Nat} (ho : o + 8 ≤ 48)
    (hw : WordAt st.data.dmem (c.out + BitVec.ofNat 64 o) 8 v) : WordAt st'.data.dmem (c.out + BitVec.ofNat 64 o) 8 v := K.lst.wordX (fun t ht ↦ by
  rw [Prove.add_add_ofNat]
  have hin : InRange c.out 48 (c.out + BitVec.ofNat 64 (o + t)) := inRange_of_lt _ (by omega)
  have hn := R.fix_off he (.inr (.inr (out_rs hin)))
  exact ⟨⟨(out_reg he R).2.1 (o + t) (show o + t < 48 by omega), fun h ↦ hn (.inl h), fun h ↦ (he.rsOff _ (out_rs hin)).1 (he.stk_ret h)⟩, fun h ↦ (R.block_off he hb h).2.2 (out_rs hin), id⟩) hw

/-- **What holds of the result stays when another block is freed.** -/
theorem EnOut.step (he : OEntry c) (Q : EnOut c inP ptP ob sl f p st.data.dmem) (R : ORun c lines bl sp pf pv σ st.data) {b : Region} (hb : b ∈ bl) {rs : List Reg64} (K : Ke c rs [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σ σ' st st') {bl' : List Region}
    (B : BlSame bl' st.data.dmem st'.data.dmem) (h1 : (ob, 24 * (c.nv + 6)) ∈ bl') (h2 : vecBlock sl ∈ bl') (hs : 64 ≤ sl.2) : EnOut c inP ptP ob sl f p st'.data.dmem :=
  ⟨K.fw Q.words, fun w hw ↦ out_word he R hb K (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)) (Q.out w hw), Q.point.same B h1 (Nat.le_refl _), Q.slices.same B (m := 24 * sl.2) h2 (by omega)⟩

/-- **The result is written**, and the steps' point is freed: `3164` to `3181`. -/
theorem en_out (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) (Q : EnAt k c inP ptP sl np f g h [(ob, 24 * (c.nv + 6))] [(192, BitVec.ofNat 64 (c.nv + 6)), (200, ob), (80, 6#64), (480, 64#64), (24, sl.1)] lines sp pf pv 3164 σ st)
    (hj : EsF st.data.dmem ob (c.nv + 6) p) (r12 : reg st.data .r12 = 6#64) (r13 : reg st.data .r13 = BitVec.ofNat 64 c.nv) (r14 : reg st.data .r14 = np.1) (hs : 64 ≤ sl.2) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k c lines ((ob, 24 * (c.nv + 6)) :: (inP, 98304) :: vecBlock sl :: vecBlock np :: c.tabs) sp pf pv σ' 3181 st' ∧ EnOut c inP ptP ob sl f p st'.data.dmem ∧ reg st'.data .rbx = BitVec.ofNat 64 np.2 ∧ reg st'.data .r14 = np.1) st := by
  have H := Q.at_
  obtain ⟨n9, n56⟩ := nv_lt he H.run (ptP := ptP) (by simp)
  have hw := Q.words
  have g0 := H.got he (f := "free") (by decide)
  have Ro := out_reg he H.run
  have hap : Apart c.out 48 (gotAddr "free") 8 := apartB (a := (c.out, 48)) (b := (gotAddr "free", 8)) Ro.2.2.1 g0.1.2.2.1 (show 0 < 48 by decide) (show 0 < 8 by decide) fun q h1 h2 ↦ by
    obtain ⟨t, ht, rfl⟩ := eq_add_of_inRange h2
    exact (H.run.got_off he (l := "free") (by decide) ht).2.1 (out_rs h1)
  refine H.go hp he [(gotAddr "free", 8), (c.out, 48)] [1] (vals [BitVec.ofNat 64 c.nv, ptP, BitVec.ofNat 64 (c.nv + 6), ob, BitVec.ofNat 64 sl.2, sl.1, 64#64]) (Host.addrOf (k + 3181)).toBitVec (known := [(.r12, .lit 6)]) (walkOk.ex okenH) ⟨rfl, rfl, trivial⟩ ⟨g0.1, Ro, trivial⟩ (ap_two hap) ⟨r12, trivial⟩
    ⟨g0.2, by have := hw.get 6 rfl; rwa [show c.out = c.out + BitVec.ofInt 64 0 from (BitVec.add_zero _).symm] at this, hw.get 14 rfl, hw.get 15 rfl, hw.get 0 rfl, hw.get 1 rfl, hw.get 17 rfl, hw.get 4 rfl, hw.get 3 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩
    ⟨fun q hq ↦ .inl (heap1 rfl rfl hq), trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_var, env_var, ev_lit, show vals [BitVec.ofNat 64 c.nv, ptP, BitVec.ofNat 64 (c.nv + 6), ob, BitVec.ofNat 64 sl.2, sl.1, 64#64] 0 = BitVec.ofNat 64 c.nv from rfl, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp
  have hB : ∀ q, toEnH.Heap (VEnv st.data c.dc [(gotAddr "free", 8), (c.out, 48)] [1] (vals [BitVec.ofNat 64 c.nv, ptP, BitVec.ofNat 64 (c.nv + 6), ob, BitVec.ofNat 64 sl.2, sl.1, 64#64]) (Host.addrOf (k + 3181)).toBitVec) q → Ours c ([(ob, 24 * (c.nv + 6))] ++ ((inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock np :: c.tabs)) q :=
    fun q hq ↦ .inl (heap1 rfl rfl hq)
  have H1 := W1.call he H hB (l := "free") (j := 3181) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun b hb q hq hh ↦ (H.run.block_off he hb hq).2.2 (out_rs (heap1 rfl rfl hh))
  have out1 : ∀ w ∈ [(0, BitVec.ofNat 64 (c.nv + 6)), (8, ob), (16, BitVec.ofNat 64 (c.nv + 6)), (24, BitVec.ofNat 64 sl.2), (32, sl.1), (40, 64#64)], WordAt st1.data.dmem (c.out + BitVec.ofNat 64 w.1) 8 w.2.toNat := fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact W1.words (2, 0, .var 2) (by simp [toEnH])
    · exact W1.words (2, 8, .var 3) (by simp [toEnH])
    · have := W1.words (2, 16, .bin .add .W64 (.lit 6) (.reg .r13)) (by simp [toEnH])
      dsimp only at this
      rw [ev_bin, ev_lit, ev_reg, env_reg, r13, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, Nat.add_comm 6] at this
      exact this
    · exact W1.words (2, 24, .var 4) (by simp [toEnH])
    · exact W1.words (2, 32, .var 5) (by simp [toEnH])
    · exact W1.words (2, 40, .var 6) (by simp [toEnH])
  have f1 := W1.fwKeep hw
  have Q1 : EnOut c inP ptP ob sl f p st1.data.dmem := ⟨f1.sub fun x hx ↦ List.mem_append_right _ hx, out1, hj.same B1 (m := 24 * (c.nv + 6)) (by simp) (Nat.le_refl _), Q.slices.same B1 (m := 24 * sl.2) (by simp [vecBlock]) (by omega)⟩
  refine H1.freeMid (l1 := [(ob, 24 * (c.nv + 6)), (inP, 98304)]) (b := (ptP, 24 * c.nv)) (l2 := vecBlock sl :: vecBlock np :: c.tabs) L he W1.reach (W1.reg (v := .var 1) (by simp [toEnH]) rfl) fun st2 σ2 H2 K2 B2 ↦ .done _ ⟨σ2, H2, ?_, (K2.regs .rbx rfl).trans (W1.sam Q.rbx (by simp [toEnH, OpenFn.same])),
    (K2.regs .r14 rfl).trans (W1.sam r14 (by simp [toEnH, OpenFn.same]))⟩
  exact Q1.step he H1.run (by simp) (K2.ke []) B2 (by simp) (by simp) hs

/-- **The other blocks are freed**: `3181` to `3201`. -/
theorem en_frees (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) (H : AtL k c lines ((ob, 24 * (c.nv + 6)) :: (inP, 98304) :: vecBlock sl :: vecBlock np :: c.tabs) sp pf pv σ 3181 st) (Q : EnOut c inP ptP ob sl f p st.data.dmem) (rbx : reg st.data .rbx = BitVec.ofNat 64 np.2)
    (r14 : reg st.data .r14 = np.1) (hs : 64 ≤ sl.2) : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k c lines [(ob, 24 * (c.nv + 6)), vecBlock sl] sp pf pv σ' 3201 st' ∧ EnOut c inP ptP ob sl f p st'.data.dmem) st := by
  have g0 := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 3186)).toBitVec (known := []) (walkOk.ex okenJ) ⟨rfl, trivial⟩ ⟨g0.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g0.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩
    (zeroR_ne (by rw [rbx]; exact cap_ne H.run (by simp))) ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "free") (j := 3186) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have cw : BitVec.ofNat 64 c.mv.cb.2 ≠ 0 := cap_ne H.run (by simp [OCall.tabs])
  have bw : BitVec.ofNat 64 c.mv.bb.2 ≠ 0 := cap_ne H.run (by simp [OCall.tabs])
  have Q1 : EnOut c inP ptP ob sl f p st1.data.dmem := ⟨W1.fwKeep Q.words, fun w hw ↦ W1.lst.wordX (fun t ht ↦ by
      rw [Prove.add_add_ofNat]
      have hin : InRange c.out 48 (c.out + BitVec.ofNat 64 (w.1 + t)) := inRange_of_lt _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      have hn := H.run.fix_off he (.inr (.inr (out_rs hin)))
      refine ⟨⟨?_, fun h ↦ hn (.inl h), fun h ↦ (he.rsOff _ (out_rs hin)).1 (he.stk_ret h)⟩, id, heap0 rfl⟩
      obtain ⟨t', ht', e⟩ := eq_add_of_inRange hin
      rw [e]
      exact (out_reg he H.run).2.1 t' ht') (Q.out w hw), Q.point.same B1 (m := 24 * (c.nv + 6)) (by simp) (Nat.le_refl _), Q.slices.same B1 (m := 24 * sl.2) (by simp [vecBlock]) (by omega)⟩
  refine H1.freeMid (l1 := [(ob, 24 * (c.nv + 6)), (inP, 98304), vecBlock sl]) (b := vecBlock np) (l2 := c.tabs) L he W1.reach ((W1.reg (v := .reg .r14) (by simp [toEnJ]) rfl).trans r14) fun st2 σ2 H2 K2 B2 ↦ ?_
  have Q2 := Q1.step he H1.run (by simp) (K2.ke []) B2 (by simp) (by simp) hs
  refine (free_vec hp L he okenK (l1 := [(ob, 24 * (c.nv + 6)), (inP, 98304), vecBlock sl, vecBlock c.mv.cb]) (b := vecBlock c.mv.bb) (l2 := []) H2 bw (Q2.words.pick [8, 7] (by rfl))).bind fun st3 ⟨σ3, H3, K3, B3⟩ ↦ ?_
  have Q3 := Q2.step he H2.run (by simp [OCall.tabs]) K3 B3 (by simp) (by simp) hs
  refine (free_vec hp L he okenL (l1 := [(ob, 24 * (c.nv + 6)), (inP, 98304), vecBlock sl]) (b := vecBlock c.mv.cb) (l2 := []) H3 cw (Q3.words.pick [6, 5] (by rfl))).bind fun st4 ⟨σ4, H4, K4, B4⟩ ↦ ?_
  have Q4 := Q3.step he H3.run (by simp) K4 B4 (by simp) (by simp) hs
  refine (free_vec hp L he okenM (l1 := [(ob, 24 * (c.nv + 6))]) (b := (inP, 98304)) (l2 := [vecBlock sl]) H4 (x0 := 4096#64) (by decide) (Q4.words.pick [2, 3] (by rfl))).mono fun st5 ⟨σ5, H5, K5, B5⟩ ↦ ⟨σ5, H5, ?_⟩
  exact Q4.step he H4.run (by simp) K5 B5 (by simp) (by simp) hs

/-- **The return.** -/
theorem en_ret (hp : Placed openCode k) (he : OEntry c) (H : AtL k c lines [(ob, 24 * (c.nv + 6)), vecBlock sl] sp pf pv σ 3201 st) (Q : EnOut c inP ptP ob sl f p st.data.dmem) (ha : ob.toNat % 8 = 0) :
    Eventually (step1 Host.exe) (EnRet c ob sl f p lines sp pf pv σ) st := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := he.rsp_toNat
  obtain ⟨-, l2⟩ := he.l_ok
  let env : Env := { Env.ofMachine st.data [(c.l, 896)] (fun _ ↦ 0) 0 with roRegions := [] }
  have e0 : env.regions[0]? = some (c.l, 896) := rfl
  have hwf : env.WFRo := by
    refine ⟨fun i b n hi ↦ ?_, fun i b n hi ↦ ?_, fun i i' b b' n n' _ hne hi hi' ↦ ?_⟩
    · match i, hi with
      | 0, hi => cases hi; exact (by omega : c.l.toNat + 896 ≤ 2 ^ 64)
    · match i, hi with
      | 0, hi => cases hi; exact fun t ht ↦ H.run.stackMapped he (he.stack_iff.mpr (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega))
    · match i, i', hi, hi' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hm : Match env enR st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨H.rsp, trivial⟩ trivial trivial trivial
  have hr := okenR
  split at hr
  · next lf hw =>
    simp only [okRet, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at hr
    obtain ⟨⟨⟨⟨h1, -⟩, h2⟩, h3⟩, g1, g2, g3, g4, g5, g6⟩ := hr
    refine walk_cases hp hw hwf (fun lf' h' ↦ by rw [List.mem_singleton.mp h', h1]; trivial) H.pc hm fun lf' h' st' ⟨hm1, _, hpc⟩ ↦ .done _ ?_
    obtain rfl := List.mem_singleton.mp h'
    rw [h1] at hpc
    have hk : Kept st.data.dmem st'.data.dmem := hm1.kept_ro hwf
    have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ ProverX64V3Clmul.Trace.get?_of_unwritten hm1 hwf h2 fun r hr ↦ absurd hr List.not_mem_nil
    have ld : ∀ {o v : Nat}, WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 v → (Sym.load 0 o 8).eval env = BitVec.ofNat 64 v := fun hw ↦ ProverX64V3Clmul.Trace.eval_load (env := env) (r := 0) hw
    have sv : ∀ (r : Reg64) (o : Nat), (r, c.l + BitVec.ofNat 64 o) ∈ c.slots → lf'.S.reg r = some (.load 0 o 8) → reg st'.data r = reg c.m0 r := fun r o hs hl ↦ by
      refine (hm1.regs r _ hl).trans ((ld (H.saved _ hs)).trans ?_)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have pl : ∀ (o : Nat), 840 ≤ o → o ≤ 888 → c.l + BitVec.ofNat 64 o = rspOf c.m0 - BitVec.ofNat 64 (888 - o) := fun o h1 h2 ↦ by
      apply BitVec.eq_of_toNat_eq
      rw [Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨?_, ?_, fun r hr ↦ ?_, hm1.df.trans H.df, H.run.write he hk (Wk := fun _ ↦ False) (fun q _ ↦ hsame q) fun _ h ↦ h.elim, ha, fun w hw ↦ (Q.out w hw).of_agree fun t _ ↦ hsame _, Q.point.agree fun t _ ↦ hsame _, Q.slices.agree fun t _ ↦ hsame _⟩
    · rw [← H.run.ret]
      refine hpc.trans ?_
      have hmp : Mapped st.data.dmem (rspOf c.m0) 8 := fun t ht ↦ H.run.stackMapped he (he.ret_byte ht).1
      have hw8 : WordAt st.data.dmem (rspOf c.m0) 8 (wordOf st.data.dmem (rspOf c.m0) 8) := ⟨hmp, rfl⟩
      have e8 : c.l + BitVec.ofNat 64 888 = rspOf c.m0 := (pl 888 (by decide) (by decide)).trans (BitVec.sub_zero _)
      rw [ld (o := 888) (by rw [e8]; exact hw8), retOf_eq_word]
      exact congrArg Int64.ofBitVec (ProverAsm.Runtime.word_of_wordAt hw8).symm
    · refine (hm1.regs .rsp _ h3).trans ?_
      show c.l + BitVec.ofInt 64 ((896 : Nat) : Int) = _
      rw [BitVec.ofInt_natCast, show (896 : Nat) = 888 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, pl 888 (by decide) (by decide)]
      simp
    · have sl : ∀ (r : Reg64) (o : Nat), 840 ≤ o → o ≤ 888 → (r, rspOf c.m0 - BitVec.ofNat 64 (888 - o)) ∈ c.slots → (r, c.l + BitVec.ofNat 64 o) ∈ c.slots := fun r o h1 h2 h ↦ by rw [pl o h1 h2]; exact h
      cases r <;> try cases hr
      · exact sv .rbx 840 (sl _ _ (by decide) (by decide) (by simp [OCall.slots])) g1
      · exact sv .rbp 880 (sl _ _ (by decide) (by decide) (by simp [OCall.slots])) g6
      · exact sv .r12 848 (sl _ _ (by decide) (by decide) (by simp [OCall.slots])) g2
      · exact sv .r13 856 (sl _ _ (by decide) (by decide) (by simp [OCall.slots])) g3
      · exact sv .r14 864 (sl _ _ (by decide) (by decide) (by simp [OCall.slots])) g4
      · exact sv .r15 872 (sl _ _ (by decide) (by decide) (by simp [OCall.slots])) g5
  · cases hr

/-- **From the end of the rounds to the return**: the slices are sent and the result is the joined point with the slices; or an allocation was refused. -/
theorem end_run (hp : Placed openCode k) (L : Lib c S) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (he : OEntry c)
    (H : AtL k c lines ((inP, 98304) :: (ptP, 24 * c.nv) :: vecBlock sl :: vecBlock wt :: vecBlock np :: c.tabs) sp pf pv σ 3058 st) (fw : FWs c st.data.dmem (Wen c inP ptP sl)) (rax : reg st.data .rax = wt.1) (rcx : reg st.data .rcx = BitVec.ofNat 64 wt.2)
    (rbx : reg st.data .rbx = BitVec.ofNat 64 np.2) (rbp : reg st.data .rbp = 6#64) (r12 : reg st.data .r12 = np.1) (r13 : reg st.data .r13 = 64#64) (r14 : reg st.data .r14 = sl.1) (hf : EsF st.data.dmem sl.1 64 f) (hg : EsF st.data.dmem ptP c.nv g)
    (hh : EsF st.data.dmem np.1 6 h) (hs : 64 ≤ sl.2) (hn : 6 ≤ np.2) (hgr : sp.ground = none) (hl : pf.length + 1536 < 2 ^ 61) (hd : drive (Script.sendList ((List.range 64).map f)) sp pf = some ((), sp2, pf2)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ ob pv' σ', EnRet c ob sl f (joinF c.nv g h) lines sp2 pf2 pv' σ' st') st := by
  have hlm : ((List.range 64).map f).length = 64 := by simp
  refine bindR ((en_start hp L he H fw rax rcx rbx rbp r12 r13 r14 hf hg hh hs hn).mono fun _ h ↦ .inl h) fun s1 ⟨σ1, Q1, a1, a2, a3, a4, a5⟩ _ ↦ ?_
  refine bindR (en_send hp hadd hSa he hs ((List.range 64).map f) 0 (by rw [hlm]) (fun t ht ↦ by rw [List.getElem_map, List.getElem_range, Nat.zero_add]) Q1 (by rfl) hgr (by rw [hlm]; omega) hd a2.symm a1 a3 a4 (a5.trans (BitVec.add_zero _).symm) hn) fun s2 ⟨pv2, σ2, Q2, b1, b2, b3⟩ _ ↦ ?_
  refine bindR (en_alloc hp hra hSr he Q2 b1 b2 b3 hn hs) fun s3 ⟨ob, σ3, Q3, hal, c1, c2, c3⟩ _ ↦ ?_
  refine bindR ((en_join hp L he Q3 c1 c2 c3 hn hs).mono fun _ h ↦ .inl h) fun s4 ⟨Q4, d1, d2, d3, d4⟩ _ ↦ ?_
  refine bindR ((en_out hp L he Q4 d1 d2 d3 d4 hs).mono fun _ h ↦ .inl h) fun s5 ⟨σ5, H5, Q5, e1, e2⟩ _ ↦ ?_
  refine bindR ((en_frees hp L he H5 Q5 e1 e2 hs).mono fun _ h ↦ .inl h) fun s6 ⟨σ6, H6, Q6⟩ _ ↦ ?_
  exact (en_ret hp he H6 Q6 hal).mono fun _ h ↦ .inl ⟨ob, pv2, σ6, h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.end_run
