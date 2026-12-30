module

public import ProverX64V3Clmul.Execute.ExecOnce.Head
import ProverX64V3Clmul.Execute.ExecOnce.Glue0
import ProverAsm.Heavy

/-!
# `execute_once`'s early error leaves the lanes' `Vec` as it was (x86-64)

`EarlyErr` lets the 24 bytes of the lanes' `Vec` change, because every return of the function goes through one cut (`ret`), whose writes include them. On the way of an early error no code writes them. So here is that
way with the fact:

- `EarlyErrKept`: `EarlyErr` with the `Vec` as at the entry;
- `errRet_step_same`, `err_run_kept`: `errRet_step` and `err_run`, with what the step writes and with the `Vec`;
- **`early_run`**: the whole of a call that has an early error, from its entry.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **`EarlyErr` with the lanes' `Vec` as at the entry** (`vec`): this function writes its 24 bytes only in the return after a run, never for an early error. `within`: `EarlyErr.same` without the
return address, which this function does not write. -/
structure EarlyErrKept [Kraken.Labels] (c : Call) (st : MachineState) : Prop extends EarlyErr c st where
  within : SameOutside c.m0.dmem st.data.dmem fun q ↦ InRange c.fr.base frameSize q ∨ InRange c.res 296 q ∨ InRange c.vec 24 q ∨ c.fr.Heapish q ∨ c.fr.Out q
  vec : ∀ q, InRange c.vec 24 q → st.data.dmem.get? q = c.m0.dmem.get? q

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **A byte of the `Vec`** is outside the frame and the result, whichever of their bytes are written. -/
theorem vec_out (he : Entry c) {g : Nat → BitVec 64} (h17 : g 17 = c.fr.base)
    (hrdi : g Reg64.rdi.idx = c.res) {d : MachineData} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q = (0, 0, frameSize) ∨ q.1 = 1 ∧ q.2.2 ≤ 296) {t : Nat} (ht : t < 24) :
    ¬InLim (errRet.envAt k g d) l (c.vec + BitVec.ofNat 64 t) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  rcases hl q hq with rfl | ⟨e1, e2⟩
  · have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
    rw [env_region0 (more := []) (List.append_nil _).symm, Option.some.injEq, Prod.mk.injEq, h17] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact Apart.not_inRange (Apart.symm' (he.ok.area_frame he.vec)) he.vec.2.1 hfn ht
      (by rw [inRange_iff hfn]; dsimp only at h1 h2; omega)
  · have hb' : (errRet.envAt k g d).regions[1]? = some (c.res, 296) := by
      show (errRet.regions g)[1]? = _
      rw [Cut.regions_get]
      show some (g Reg64.rdi.idx, 296) = _
      rw [hrdi]
    rw [e1, hb', Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact Apart.not_inRange (Apart.symm' he.args.2.2.1) he.vec.2.1 he.res.2.1 ht
      (by rw [inRange_iff he.res.2.1]; omega)

/-- **`errRet`'s step**: the return's cut, the result holding the error, which `Res` accepts; the step writes the frame and the result's first
word alone. -/
theorem errRet_step_same (hp : Placed code k) (he : Entry c) {Res : DataMem → List Region → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errRet (PR c) g st)
    (hres : ∀ d bl e, SameOutside st.data.dmem d (InLim (errRet.envAt k g st.data) limR) → P0Err c e → ErrOut c e d bl → Res d bl) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c ret (PRet Res c) g' st') st := by
  have hP : PR c g st.data := hA.p
  obtain ⟨σ', bl, e, hrt, he0, hea⟩ := hP.rt
  obtain ⟨hok, hcv, hwr⟩ := ok_errRet
  refine At2.walk hp hA wErrRet ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hm : Match (errRet.envAt k g st.data) wErrRet.S0 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + ret.i) := hpc
  have hW := edgeOk2_within hok
  have h17 : g 17 = c.fr.base := hA.fixed.base_eq.trans rfl
  have hrdi : g Reg64.rdi.idx = c.res := hA.fixed.regs .rdi
  have hb1 : (errRet.envAt k g st.data).regions[1]? = some (c.res, 296) := by
    show (errRet.regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g Reg64.rdi.idx, 296) = _
    rw [hrdi]
  have hw0 : WordAt st'.data.dmem c.res 8 (2 ^ 64 - 2) := by
    have h := ProverX64V3Clmul.Hints.wordAt_of_kword (hm.bytesAt_write hb1 (o := 0) (n := 8) (by decide) hwr)
    rw [BitVec.add_zero] at h
    exact h
  have hs := hm.sameOutside_within hA.wf hW
  have hea' : ErrAtRes (c.res + 8#64) e st'.data.dmem bl := errAtRes_of_agree hea fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (res_out he h17 hrdi (by omega) (by omega))
  have hrt' : c.fr.RtNow σ' bl st'.data := by
    refine rtNow_leaf hA hrt hm hW fun q hq b n hb => ?_
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact frame_writes he rfl hA hrt _ (List.mem_singleton_self _) b n hb
    · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine ⟨by decide, fun i hi => ⟨Fr.not_own_clean hrt.own (he.ok.clean_of_area he.res) hi,
        fun ⟨l, hl, j, hj, heq⟩ => he.resGot l hl j hj ?_⟩⟩
      rw [← heq]
      show ((c.res + BitVec.ofNat 64 i) - c.res).toNat < 296
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
  exact .done _ ⟨_, At2.next hA hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (covered_cov (fun _ _ => rfl) hcv fun _ h => h)
    ⟨hm.df.trans hP.df, σ', bl, hrt', hres _ bl e hs he0 ⟨hw0, hea'⟩⟩⟩

/-- **An early error**: `ExecError::new`, the error's word, the return, with the lanes' `Vec` as at the entry. -/
theorem err_run_kept_of {Stp : MachineState → Prop} (hp : Placed code k) (he : Entry c) (hnew : ErrNewAt c Stp) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ EarlyErrKept c st' ∨ Stp st') st := by
  refine (errNew_step_of hp he hnew hA).bind fun s1 h ↦ ?_
  rcases h with ⟨g1, h1⟩ | h
  swap
  · exact .done _ (.inr h)
  -- the result is apart from the frame, so the return's pops leave it
  have hap : ∀ {i}, i < 296 → ¬ InRange c.fr.base (frameSize + 8) (c.res + BitVec.ofNat 64 i) := fun hi h ↦
    Apart.not_inRange (Apart.symm' (he.ok.area_frame he.res)) he.res.2.1 he.ok.frame_clean.1 hi h
  -- so is the `Vec`; and the call of `ExecError::new` does not write it
  have hvap : ∀ {i}, i < 24 → ¬ InRange c.fr.base (frameSize + 8) (c.vec + BitVec.ofNat 64 i) := fun hi h ↦
    Apart.not_inRange (Apart.symm' (he.ok.area_frame he.vec)) he.vec.2.1 he.ok.frame_clean.1 hi h
  have h17 : g1 17 = c.fr.base := h1.fixed.base_eq.trans rfl
  have hrdi : g1 Reg64.rdi.idx = c.res := h1.fixed.regs .rdi
  have hv1 : ∀ i < 24, s1.data.dmem.get? (c.vec + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.vec + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hcl := he.ok.clean_of_area he.vec
    refine h1.frame _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact vec_out he h17 hrdi (by simp [errRet]) hi h
    · exact ProverX64V3Clmul.Execute.SegRun.Fr.heapish_not_clean h hcl hi rfl
    · exact hcl.2.2 i hi h
    · have := hcl.2.1 i hi
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  refine (errRet_step_same hp he (Res := fun d bl ↦ (∃ e, P0Err c e ∧ ErrOut c e d bl) ∧
    ∀ i < 24, d.get? (c.vec + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.vec + BitVec.ofNat 64 i)) h1
    (fun d bl e hs h1 h2 ↦ ⟨⟨e, h1, h2⟩, fun i hi ↦ (hs _ (vec_out he h17 hrdi (by simp [limR]) hi)).trans (hv1 i hi)⟩)).bind fun s2 ⟨g2, h2⟩ ↦ ?_
  have hstab : ∀ (d d' : DataMem) (bl : List Region), SameOutside d d' (InRange c.fr.base (frameSize + 8)) →
      ((∃ e, P0Err c e ∧ ErrOut c e d bl) ∧ ∀ i < 24, d.get? (c.vec + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.vec + BitVec.ofNat 64 i)) →
        (∃ e, P0Err c e ∧ ErrOut c e d' bl) ∧ ∀ i < 24, d'.get? (c.vec + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.vec + BitVec.ofNat 64 i) := by
    rintro d d' bl hs ⟨⟨e, h3, h4, h5⟩, hv⟩
    refine ⟨⟨e, h3, h4.of_agree fun i hi ↦ hs _ (hap (by omega)), errAtRes_of_agree h5 fun t ht ↦ ?_⟩, fun i hi ↦ (hs _ (hvap hi)).trans (hv i hi)⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (hap (by omega))
  refine (ret_step hp he hstab h2).mono fun s3 ⟨h3, h4, h5, h6, h7⟩ ↦ .inl ?_
  obtain ⟨σ', bl, hrt, ⟨e, he0, heo⟩, hv⟩ := h7.rt
  have hin : SameOutside c.m0.dmem s3.data.dmem fun q ↦ InRange c.fr.base frameSize q ∨ InRange c.res 296 q ∨ InRange c.vec 24 q ∨ c.fr.Heapish q ∨ c.fr.Out q := h6.mono fun q hq ↦ ?_
  · refine ⟨⟨h3, h4, h5, hin.mono fun q hq ↦ hq.imp_left fun h ↦ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _), h7.df, σ', bl, e, hrt, he0, heo⟩, hin, fun q hq ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Execute.SegRun.inRange_addr hq
    exact hv i hi
  rcases hq with ⟨r, hr, b, sz, hb, q1, q2⟩ | hq | hq | hq
  · have h0 : (ret.envAt k g2 s2.data).regions = [(g2 17, frameSize + 8), (g2 Reg64.rdi.idx, 296),
        (g2 Reg64.rsi.idx, 216), (g2 Reg64.r8.idx, 48), (g2 Reg64.r9.idx, 24), (g2 18, 8), (g2 19, 8), (g2 20, 8),
        (g2 21, 8), (g2 22, 8)] := rfl
    rw [h0, h2.fixed.base_eq.trans (rfl : _ = c.fr.base), h2.fixed.regs .rdi, h2.fixed.regs .r9] at hb
    have hin : ∀ {a : BitVec 64} {n lo hi : Nat}, NoWrap a n → hi ≤ n → a.toNat + lo ≤ q.toNat →
        q.toNat < a.toNat + hi → InRange a n q := fun hn hi h1 h2 ↦ (inRange_iff hn).mpr ⟨by omega, by omega⟩
    have hr : r = (0, 0, frameSize) ∨ r = (1, 0, 296) ∨ r = (4, 0, 24) := by
      have hr : r = (0, 0, frameSize) ∨ r = (1, 0, 296) ∨ r = (4, 0, 24) ∨ r = (0, 0, frameSize) := by
        simpa [ret, lim0] using hr
      exact hr.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr h)) .inl
    rcases hr with rfl | rfl | rfl <;> cases hb
    · exact .inl ((inRange_iff (show NoWrap _ frameSize from Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) he.ok.frame_clean.1)).2 ⟨by omega, by omega⟩)
    · exact .inr (.inl (hin he.res.2.1 le_rfl q1 q2))
    · exact .inr (.inr (.inl (hin he.vec.2.1 le_rfl q1 q2)))
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inr (.inr hq)))
  · exact .inr (.inr (.inr (.inl (.inr hq))))

/-- **An early error**: `ExecError::new`, the error's word, the return, with the lanes' `Vec` as at the entry. -/
theorem err_run_kept (hp : Placed code k) (he : Entry c) (hnew : ExecErrorNewAllocSpec c.rt c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ EarlyErrKept c st' ∨ HeadStop c st') st := by
  have herr : c.GivenTwice ∨ ProverAsm.Model.Execute.maxCells ≤ c.mf := by
    obtain ⟨_, _, _, h⟩ := hA.p.rt
    exact h.elim (fun h ↦ .inr h.2.1) fun h ↦ .inl h.2.2.1
  exact (err_run_kept_of hp he (fun σ m hm _ _ ↦ hnew σ m hm) hA).mono fun _ h ↦ h.imp_right fun h ↦ .inr ⟨herr, h⟩

/-- **The whole of a call that has an early error**: from the entry to the caller, with the lanes' `Vec` as at the entry, or to a stop of the error's contract, or of the message for a name given twice. `h`: a name given twice, or a main frame that is too large. -/
theorem early_run_of {Stp : MachineState → Prop} (hp : Placed code k) (he : Entry c) (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hfmt : TwiceFormatSpec c.rt c.S)
    (hnew : ErrNewAt c Stp) (h : c.GivenTwice ∨ ProverAsm.Model.Execute.maxCells ≤ c.mf) :
    Eventually (step1 Host.exe) (fun st ↦ EarlyErrKept c st ∨ Stp st ∨ c.GivenTwice ∧ ProverAsm.Statement.AtAllocFailure st) ⟨c.m0, Host.addrOf k⟩ := by
  refine (checks_run_twice hp he hbcmp hdk hfmt (entry_at he)).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | ⟨g1, h1⟩ | h1
  · exact (h.elim h1.p.none (Nat.not_le.2 h1.p.mf)).elim
  · exact (err_run_kept_of hp he hnew h1).mono fun _ h ↦ h.imp_right .inl
  · exact .done _ (.inr (.inr h1))

/-- **The whole of a call that has an early error**: from the entry to the caller, with the lanes' `Vec` as at the entry, or to a stop. `h`: a name given twice, or a main frame that is too large. -/
theorem early_run (hp : Placed code k) (he : Entry c) (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hfmt : TwiceFormatSpec c.rt c.S)
    (hnew : ExecErrorNewAllocSpec c.rt c.S) (h : c.GivenTwice ∨ ProverAsm.Model.Execute.maxCells ≤ c.mf) :
    Eventually (step1 Host.exe) (fun st ↦ EarlyErrKept c st ∨ HeadStop c st) ⟨c.m0, Host.addrOf k⟩ :=
  (early_run_of hp he hbcmp hdk hfmt (fun σ m hm _ _ ↦ hnew σ m hm) h).mono fun _ h1 ↦ h1.imp_right fun h1 ↦ .inr ⟨h, h1.elim id (·.2)⟩

end

#guard_axioms err_run_kept
#guard_axioms early_run

end ProverX64V3Clmul.Execute.ExecOnce
