module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.RunDrops
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OnceOk
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OncePost
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the return of the run to the function's return, `Ok(false)`

`segments::run` returned `Ok(false)`: `execute_once` writes `Ok(None)` and gives back all that the run left but the caller's `Vec`.

- `res_step`: a leaf from the return of the run that writes the result, with the test of `streams`' capacity and the `free` of its buffer (1230 to 1273);
- `fail_run`: from 1273 to the caller: the blocks `rb` of the result (an error's) and `keep` stay;
- **`once_none`**: from the state that `segments::run` returned to, to the caller with `Ok(None)`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.DropGlue (RowSetDropSpecH)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (MemDropSpec)
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt RowsHdr RowSetAt rowSetBlocks)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The run returned `Ok(false)`**: the niche `-1` at `216(%rsp)` and the `bool` after it. -/
structure ResFalse (c : Call) (d : DataMem) : Prop where
  tag : WordAt d (c.fr.base + BitVec.ofNat 64 216) 8 (2 ^ 64 - 1)
  val : WordAt d (c.fr.base + BitVec.ofNat 64 224) 1 0

/-- **What the run left for the drops**, in the memory `d`: `streams`' and `bytecode_count`'s headers, `run.prof` `None`, the `RowSet` and the `Mem`. -/
structure LeftObjs (c : Call) (d : DataMem) (hm : MemHdrs) (y : Mem GPow) (hs hc : VecHdr) (rh : List RowsHdr) : Prop where
  full : MemFullAt d (memA c) hm y
  streams : ∃ n, VecHdrAt d (runA c) hs n
  counts : ∃ n, VecHdrAt d (runA c + 24#64) hc n
  prof : WordAt d (runA c + 240#64) 8 (2 ^ 64 - 1)
  rows : RowSetAt d (runA c + 48#64) rh

/-- **The function's blocks** there, in the order of the drops: the run's, the plan's, then those that stay. -/
def failBlk (hm : MemHdrs) (y : Mem GPow) (hc : VecHdr) (rh : List RowsHdr) (g0 : Nat → BitVec 64) (n1 n2 n3 : Nat) (rest : List Region) : List Region :=
  hc.block 4 ++ (rowSetDrop rh ++ (hm.blocks y ++ planBlk g0 n1 n2 n3 rest))

/-- The ranges that a leaf which writes the result may write. -/
def limRes : List (Nat × Nat × Nat) := [(0, 0, 8), (1, 0, 296)]

end

public section

theorem fail_writes : writesWithin wv1230.S0 limRes = true ∧ writesWithin wv1230.S1 limRes = true := by decide +kernel

/-- `Ok(None)`'s niche, in the result's first word. -/
theorem fail_none : (∀ j < 8, findWrite 1 (0 + j) wv1230.S0.mem = some (.lit 18446744073709551615, j)) ∧
    ∀ j < 8, findWrite 1 (0 + j) wv1230.S1.mem = some (.lit 18446744073709551615, j) := by decide +kernel

variable [Host] {k : Nat} {c : Call} {X R : BitVec 64 → Prop} {Lr : Others} {bl bl' : List Region} {g0 g : Nat → BitVec 64}
  {d0 d1 : MachineData} {st : MachineState}

/-- **The facts after a leaf that writes the result**: all but the result is as at the run's return `d0`; the later drops start from the leaf's memory. -/
theorem res_leaf (he : Entry c) (hX : XOff c X R) {A : Cut2} (hT : DropA A) (hA : AtX k c X A (PG c X Lr (KRun c R) g0 d0 bl) g st) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) (hW : writesWithin S limRes = true) :
    PX c X R Lr g0 st1.data bl g st1.data ∧ ∀ a, KRun c R a ∨ InRegions bl a → st1.data.dmem.get? a = d0.dmem.get? a := by
  have h := PG.leaf he hX hA hm hW (krun_lim he hX hT.cutX hA (L := limRes) (by decide)) fun _ _ ↦ rfl
  exact ⟨⟨h.df, h.rt, h.ghosts, fun _ _ ↦ rfl⟩, h.same⟩

/-- **A leaf that writes the result, with `streams`' drop**: from the two leaves of the test of its capacity to 1273. -/
theorem res_step (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S) {A B : Cut2} {p : Nat} (hT : DropA A) (hN : DropB B p) {n : Nat}
    (hA : AtX k c X A (PG c X Lr (KRun c R) g0 d0 (capBlock (g0 180) (g0 181, n) ++ bl')) g st) {S0 S1 : SState}
    (hk : edgeOk2 [] A B p S0 limE = true ∧ callOk2 [] [] [] A B p S1 limE [] [] = true)
    (hW : writesWithin S0 limRes = true ∧ writesWithin S1 limRes = true)
    (hr : S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.var 181)) :
    (∀ st', Match (A.envAt k g st.data) S0 st'.data → (capZero 180).eval (A.envAt k g st.data) = true → st'.pc = Host.addrOf (k + B.i) →
      ∃ d1, AtX k c X B (PX c X R Lr g0 d1 bl') g st' ∧ (∀ a, KRun c R a ∨ InRegions bl' a → d1.dmem.get? a = d0.dmem.get? a) ∧
        Match (A.envAt k g st.data) S0 d1) ∧
    ∀ st1, Match (A.envAt k g st.data) S1 st1.data → (capZero 180).eval (A.envAt k g st.data) = false →
      Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i) →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ d1, AtX k c X B (PX c X R Lr g0 d1 bl') g st' ∧
        (∀ a, KRun c R a ∨ InRegions bl' a → d1.dmem.get? a = d0.dmem.get? a) ∧ Match (A.envAt k g st.data) S1 d1) st1 := by
  have hP : PG c X Lr (KRun c R) g0 d0 (capBlock (g0 180) (g0 181, n) ++ bl') g st.data := hA.p
  have hg : gOf [] (A.envAt k g st.data) = g := funext fun _ ↦ rfl
  refine ⟨fun st' hm hc hpc ↦ ?_, fun st1 hm hc hpc ↦ ?_⟩
  · have hz : g0 180 = 0 := (hP.ghosts 180 (by decide)).symm.trans (of_decide_eq_true (capZero_eval.symm.trans hc))
    have e : capBlock (g0 180) (g0 181, n) = [] := by
      unfold capBlock
      rw [ite_eq_left hz]
    rw [e, List.nil_append] at hA
    obtain ⟨h1, h2⟩ := res_leaf he hX hT hA hm hW.1
    obtain ⟨mB, hB⟩ := hN.rs
    refine ⟨st'.data, ?_, h2, hm⟩
    have h := At2.next (H' := heap c) (P' := PX c X R Lr g0 st'.data bl') hA hm hpc hk.1 (fresh2_none hN.len)
      (fun q hq ↦ by rw [hN.aliases] at hq; cases hq) (by rw [hg]; exact drop_bounds hT hN hA st'.data) (fun a ha ↦ by
        rw [hN.dirty]
        rw [hT.dirty] at ha
        exact ha.imp_left (lim_ret (mA := [(52, 32), (156, 16)]) hT.rs hB (fun _ _ ↦ rfl) (by decide))) (by rw [hg]; exact h1)
    rwa [hg] at h
  · have hz : g0 180 ≠ 0 := fun h ↦ of_decide_eq_false (capZero_eval.symm.trans hc) ((hP.ghosts 180 (by decide)).trans h)
    have e : capBlock (g0 180) (g0 181, n) = [(g0 181, n)] := by
      unfold capBlock
      rw [ite_eq_right hz]
    rw [e] at hA
    obtain ⟨h1, h2⟩ := res_leaf he hX hT hA hm hW.2
    obtain ⟨mB, hB⟩ := hN.rs
    have h := call_core he hl hX hT.cutX hB hN.len hN.dirty hN.aliases (σ := []) rfl hA hm hpc rfl (clim := []) hk.2 (by rw [hg]; exact h1) (by decide) hr.1
      (by rw [hg]; exact drop_bounds hT hN hA) (fun r b n hr hb ↦ absurd hb (by
        show ¬(A.regions g)[r]? = some (b, n)
        rw [Cut.regions_get, hT.rs, List.getElem?_eq_none (show rs2.length ≤ r from hr)]
        simp)) fun _ hrt hpre ↦ free_gives he hX hfree hrt hpre h1.df (drop_rsp hT.cutX hA hm hr.1)
          (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr.2]; exact hP.ghosts 181 (by decide))
    rw [hg] at h
    exact h.mono fun st' h ↦ ⟨st1.data, h, fun a ha ↦ h2 a (ha.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_right _ hb, hin⟩), hm⟩

variable {hm : MemHdrs} {y : Mem GPow} {hs hc : VecHdr} {rh : List RowsHdr} {n1 n2 n3 : Nat} {rb keep : List Region}

omit [Host] in
/-- A byte of the `Mem` or of the `Run` is one that the leaves after the run keep. -/
theorem krun_obj {o n : Nat} (ho : 808 ≤ o) (hon : o + n ≤ 2264) {a : BitVec 64} (ha : InRange (c.fr.base + BitVec.ofNat 64 o) n a) : KRun c R a := by
  obtain ⟨i, hi, rfl⟩ := inRange_addr ha
  exact .inl ⟨o + i, by omega, by omega, addr_add _ _ _⟩

/-- **From 1273 to the caller**: the run's and the plan's blocks given back, `rb` and `keep` the function's. -/
theorem fail_run (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S)
    (hrows : RowSetDropSpecH Lr.rt c.S) (hmem : MemDropSpec Lr.rt c.S) (hO : LeftObjs c d0.dmem hm y hs hc rh) (hW : RunWds c g0 d0.dmem)
    (hs1 : ∀ a, KRun c R a ∨ InRegions (failBlk hm y hc rh g0 n1 n2 n3 (rb ++ keep)) a → d1.dmem.get? a = d0.dmem.get? a)
    (hA : AtX k c X c1273 (PX c X R Lr g0 d1 (failBlk hm y hc rh g0 n1 n2 n3 (rb ++ keep))) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ OnceRet c X R Lr keep rb d0 st' ∧ ∀ a, InRange c.res 296 a ∨ InRegions (rb ++ keep) a →
      st'.data.dmem.get? a = d1.dmem.get? a) st := by
  have hE : EndRun c g0 d1 rh hm y := by
    refine ⟨?_, ?_, ?_⟩
    · rw [(endRunW hW (o := 240) (j := 185) (by decide)).eq hO.prof]
      decide
    · have h := hO.rows
      rw [show runA c + 48#64 = c.fr.base + BitVec.ofNat 64 856 from addr_add _ 808 48] at h
      refine WalkMem.rowSetAt_of_agree h fun a ha ↦ hs1 a (ha.imp (krun_obj (by decide) (by decide)) fun ⟨b, hb, hin⟩ ↦ ⟨b, ?_, hin⟩)
      simp only [failBlk, List.mem_append]
      exact .inr (.inl ((rowSetDrop_perm rh).mem_iff.mpr hb))
    · refine ⟨d0.dmem, hO.full, fun a ha ↦ hs1 a (ha.imp (krun_obj (o := 1496) (n := 768) (by decide) (by decide)) fun ⟨b, hb, hin⟩ ↦ ⟨b, ?_, hin⟩)⟩
      simp only [failBlk, List.mem_append]
      exact .inr (.inr (.inl hb))
  obtain ⟨nc, hcc⟩ := hO.counts
  have hcp := hcc.2.1
  rw [show runA c + 24#64 + 8#64 = runA c + BitVec.ofNat 64 32 from addr_add _ 24 8] at hcp
  have e : failBlk hm y hc rh g0 n1 n2 n3 (rb ++ keep) = runBlk g0 (4 * hc.cap.toNat) rh hm y (planBlk g0 n1 n2 n3 (rb ++ keep)) := by
    unfold failBlk runBlk
    rw [capBlock_hdr ((endRunW hW (o := 24) (j := 182) (by decide)).eqv hcc.1) ((endRunW hW (o := 32) (j := 183) (by decide)).eqv hcp)]
  have hsub : ∀ b ∈ rb ++ keep, b ∈ failBlk hm y hc rh g0 n1 n2 n3 (rb ++ keep) := fun b hb ↦ by
    simp only [failBlk, planBlk, List.mem_append] at hb ⊢
    tauto
  rw [e] at hA
  refine (end_run hp he hl hX hfree hrows hmem hE hA).bind fun st2 hA2 ↦ ?_
  refine (end_plan hp he hl hX hfree hA2).bind fun st3 hA3 ↦ ?_
  refine (once_ret hp he hX hA3).mono fun st' h ↦ ?_
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
  refine ⟨⟨e1, e2, e3, e4, e5, e6, fun a ha ↦ ?_⟩, fun a ha ↦ e7 a (ha.imp_right fun ha ↦ .inr (.inr ha))⟩
  rcases ha with ha | ha | ⟨b, hb, hi⟩
  · exact (e7 a (.inr (.inl ha))).trans (hs1 a (.inl (.inr (.inl ha))))
  · exact (e7 a (.inr (.inr (.inl ha)))).trans (hs1 a (.inl (.inr (.inr ha))))
  · have hb := List.mem_append_right rb hb
    exact (e7 a (.inr (.inr (.inr ⟨b, hb, hi⟩)))).trans (hs1 a (.inr ⟨b, hsub b hb, hi⟩))

/-! ## `Ok(None)` -/

/-- The `bool` is false. -/
theorem val_false {E : Env} (h : E.load 0 224 1 = 0#64)
    (hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 0 224 1)) (.lit 1)) (.lit 0)).eval E = false) : False := by
  simp only [SBool.eval, Sym.eval, h] at hc
  revert hc
  decide

/-- **The niche of `Ok(None)`** in the result's first word. -/
theorem none_word {A : Cut2} (hrs : A.rs = rs2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtX k c X A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S d1) (hf : ∀ j < 8, findWrite 1 (0 + j) S.mem = some (.lit 18446744073709551615, j)) :
    ProverAsm.Model.End.fieldOf d1.dmem c.res 0 = 2 ^ 64 - 1 := by
  have hb : (A.envAt k g st.data).regions[1]? = some (c.res, 296) := by
    show (A.regions g)[1]? = _
    rw [Cut.regions_get, hrs]
    show some (g Reg64.rdi.idx, _) = _
    rw [hA.fixed.regs .rdi]
  exact (LibcWitness.wordAt_of_byteOf (hm.bytesAt_write (o := 0) (n := 8) hb (by decide) hf)).2

/-- **From the return of `segments::run`, `Ok(false)`, to the caller**, which gets `Ok(None)`. `keep`: the caller's `Vec`'s buffer. -/
theorem once_none (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hX : XOff c X R) (hfree : FreeSpec Lr.rt c.S)
    (hrows : RowSetDropSpecH Lr.rt c.S) (hmem : MemDropSpec Lr.rt c.S) (hO : LeftObjs c st.data.dmem hm y hs hc rh) (hr : ResFalse c st.data.dmem)
    (hW : RunWds c g0 st.data.dmem)
    (hA : AtX k c X c1230 (PG c X Lr (KRun c R) g0 st.data (hs.block 40 ++ failBlk hm y hc rh g0 n1 n2 n3 keep)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ OnceRet c X R Lr keep [] st.data st' ∧ ProverAsm.Model.End.fieldOf st'.data.dmem c.res 0 = 2 ^ 64 - 1) st := by
  obtain ⟨ns, hss⟩ := hO.streams
  have hb : (c1230.envAt k g st.data).base 0 = c.fr.base :=
    (env_bases (more := []) (show c1230.rs = _ from (List.append_nil _).symm) g st.data).1.trans (hA.fixed.base_eq.trans rfl)
  have h1 : (c1230.envAt k g st.data).load 0 216 8 = 18446744073709551615#64 := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show wordOf (c1230.envAt k g st.data).mem0 _ 8 = _ from hr.tag.2]
    decide
  have h2 : (c1230.envAt k g st.data).load 0 224 1 = 0#64 := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show wordOf (c1230.envAt k g st.data).mem0 _ 1 = _ from hr.val.2]
  rw [← capBlock_hdr (s := 40) ((endRunW hW (o := 0) (j := 180) (by decide)).eqv (by rw [BitVec.add_zero]; exact hss.1))
    ((endRunW hW (o := 8) (j := 181) (by decide)).eqv hss.2.1)] at hA
  have a1 : DropA c1230 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have s1 := res_step he hl hX hfree a1 (dropA_run.1.to rfl) hA ⟨ok_c1230.1, ok_c1230.2.1⟩ fail_writes call_c1230_1
  have h3 : Eventually (step1 Host.exe) (fun st' ↦ ∃ d1, AtX k c X c1273 (PX c X R Lr g0 d1 (failBlk hm y hc rh g0 n1 n2 n3 keep)) g st' ∧
      (∀ a, KRun c R a ∨ InRegions (failBlk hm y hc rh g0 n1 n2 n3 keep) a → d1.dmem.get? a = st.data.dmem.get? a) ∧
      ProverAsm.Model.End.fieldOf d1.dmem c.res 0 = 2 ^ 64 - 1) st := by
    refine At2.walk hp hA wv1230 ⟨trivial, rfl, trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm', hc', hpc⟩ ↦ .done _ ?_,
      fun st1 ⟨hm', hc', hpc⟩ ↦ (s1.2 st1 hm' hc'.1 hpc).mono fun _ ⟨d1, q1, q2, q3⟩ ↦ ⟨d1, q1, q2, none_word rfl hA q3 fail_none.2⟩,
      fun _ ⟨_, hc', _⟩ ↦ (val_false h2 hc'.1).elim, fun _ ⟨_, hc', _⟩ ↦ (tag_ok h1 hc'.2.1).elim, fun _ ⟨_, hc', _⟩ ↦ (tag_ok h1 hc'.2.1).elim, trivial⟩
    obtain ⟨d1, q1, q2, q3⟩ := s1.1 st' hm' hc'.1 hpc
    exact ⟨d1, q1, q2, none_word rfl hA q3 fail_none.1⟩
  refine h3.bind fun st2 ⟨d1, hA2, hs2, hn⟩ ↦ ?_
  refine (fail_run (rb := []) hp he hl hX hfree hrows hmem hO hW hs2 hA2).mono fun st' ⟨q1, q2⟩ ↦ ⟨q1, ?_⟩
  refine (wordOf_congr fun i hi ↦ ?_).trans hn
  refine q2 _ (.inl ?_)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
  exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)

#guard_axioms once_none

end

end ProverX64V3Clmul.Execute.ExecOnce
