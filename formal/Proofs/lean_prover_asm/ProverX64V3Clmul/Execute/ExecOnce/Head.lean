module

public import ProverX64V3Clmul.Execute.ExecOnce.Err0
public import ProverX64V3Clmul.Execute.ExecOnce.Steps5
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64), from the entry to `Plan::new`'s dispatch

The steps of `Steps0` to `Steps5`, `Fmt0` and `Err0` as one run:

- `checks_run`: the two early tests (`main_frame ≥ MAX_CELLS`; a witness name given twice), to `ok` or to `errNew`;
- `err_run`: from `errNew`, `ExecError::new` and the return, with the error in the result (`P0Err`, `ErrOut`);
- `hints_run`: the loop over the program's hint map, to the chunks' buffer (`p231`);
- `head_run`: from the entry, to `tlsC` (directive 244, the dispatch's head) after `__tls_get_addr`, or to the caller with
  an early error, or to an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **An early error's return**: to the caller, with `P0Err`'s error in the result (`ErrOut`), the callee-saved registers
kept, the entry's data memory still mapped but the runtime's, and memory changed only in the frame, the result, the `Vec`,
and where the function may write (`Fr.Heapish`, `Fr.Out`). -/
structure EarlyErr [Kraken.Labels] (c : Call) (st : MachineState) : Prop where
  pc : st.pc = retOf c.m0
  rsp : rspOf st.data = rspOf c.m0 + 8#64
  saved : SavedRel c.fr.rel c.m0 st.data
  same : SameOutside c.m0.dmem st.data.dmem (fun q ↦ InRange c.fr.base (frameSize + 8) q ∨ InRange c.res 296 q ∨
    InRange c.vec 24 q ∨ c.fr.Heapish q ∨ c.fr.Out q)
  df : st.data.df = false
  err : ∃ σ' bl e, c.fr.RtNow σ' bl st.data ∧ P0Err c e ∧ ErrOut c e st.data.dmem bl

/-- **A stop before `Plan::new`'s dispatch**: a failed allocation; or, for a call that has an early error, any allocation failure's entry, for the contracts of
`format_inner` and of `ExecError::new` say no more. -/
def HeadStop [Kraken.Labels] (c : Call) (st : MachineState) : Prop :=
  AllocAbort st ∨ (c.GivenTwice ∨ ProverAsm.Model.Execute.maxCells ≤ c.mf) ∧ AtAllocFailure st

end

public section

theorem HeadStop.alloc [Kraken.Labels] {c : Call} {st : MachineState} (h : HeadStop c st) : AtAllocFailure st :=
  h.elim (·.1) (·.2)

/-- **With no early error each stop is a failed allocation.** -/
theorem HeadStop.abort [Kraken.Labels] {c : Call} {st : MachineState} (h : HeadStop c st) (h1 : ¬ c.GivenTwice)
    (h2 : c.mf < ProverAsm.Model.Execute.maxCells) : AllocAbort st :=
  h.resolve_right fun h ↦ h.1.elim h1 (Nat.not_le.2 h2)

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}

/-- **The two early tests**: every witness name compared with each earlier one. They stop only in the message for a name given twice. -/
theorem checks_run_twice (hp : Placed code k) (he : Entry c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hfmt : TwiceFormatSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c entry (Pe c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨ (∃ g', AtC k c errNew (PE c) g' st') ∨
      (c.GivenTwice ∧ AtAllocFailure st')) st := by
  -- the inner loop, from stream `j`
  have inner : ∀ n, ∀ g st, AtC k c headJ (PJ c) g st → 48 * (g 23).toNat - (g 26).toNat ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦ ((∃ g', AtC k c ok (POk c) g' st') ∨ (∃ g', AtC k c errNew (PE c) g' st') ∨
        (c.GivenTwice ∧ AtAllocFailure st')) ∨ ∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) st := by
    intro n
    induction n with
    | zero => exact fun g st hA hn ↦ absurd (PJ.jlt hA.p) (by omega)
    | succ n ih =>
      intro g st hA hn
      have hlt := PJ.jlt hA.p
      have next : ∀ g' st', AtC k c headJ (PJ c) g' st' → g' 23 = g 23 → (g' 26).toNat = (g 26).toNat + 48 →
          Eventually (step1 Host.exe) (fun st' ↦ ((∃ g', AtC k c ok (POk c) g' st') ∨
            (∃ g', AtC k c errNew (PE c) g' st') ∨ (c.GivenTwice ∧ AtAllocFailure st')) ∨
              ∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) st' := fun g' st' hA' h1 h2 ↦ by
        rw [← h1]
        exact ih g' st' hA' (by rw [h1, h2]; omega)
      refine (headJ_step hp he hbcmp hdk hA).bind fun s1 h ↦ ?_
      rcases h with h | ⟨g', h1, h2⟩ | ⟨g', h1, h2, h3⟩ | ⟨g', h1, h2, h3⟩
      · exact .done _ (.inl (.inl h))
      · exact .done _ (.inr ⟨g', h1, h2⟩)
      · exact next g' s1 h1 h2 h3
      refine (cmp_step hp he hfmt h1).bind fun s2 h ↦ ?_
      rcases h with h | ⟨g2, h4, h5⟩ | ⟨g2, h4, h5, h6⟩ | ⟨g2, h4⟩ | h
      · exact .done _ (.inl (.inl h))
      · exact .done _ (.inr ⟨g2, h4, by rw [h5, h2]⟩)
      · exact next g2 s2 h4 (h5.trans h2) (by rw [h6, h3])
      · exact (fmt_step hp he h4).mono fun _ h ↦ .inl (.inr (.inl h))
      · exact .done _ (.inl (.inr (.inr h)))
  -- the outer loop, from stream `i`
  have outer : ∀ n, ∀ g st, AtC k c headI (PI c) g st → c.n - (g 23).toNat ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨ (∃ g', AtC k c errNew (PE c) g' st') ∨
        (c.GivenTwice ∧ AtAllocFailure st')) st := by
    intro n
    induction n with
    | zero => exact fun g st hA hn ↦ absurd (PI.lt hA.p) (by omega)
    | succ n ih =>
      intro g st hA hn
      have hlt := PI.lt hA.p
      refine (headI_step hp he hA).bind fun s1 ⟨g', h1, h2, _⟩ ↦ ?_
      refine (inner _ g' s1 h1 le_rfl).bind fun s2 h ↦ ?_
      rcases h with h | ⟨g2, h3, h4⟩
      · exact .done _ h
      · exact ih g2 s2 h3 (by rw [h4, h2]; omega)
  refine (entry_step hp he hA).bind fun s1 h ↦ ?_
  rcases h with h | h | ⟨g', h, -⟩
  · exact .done _ (.inr (.inl h))
  · exact .done _ (.inl h)
  · exact outer _ g' s1 h le_rfl

/-- **The two early tests**: every witness name compared with each earlier one. -/
theorem checks_run (hp : Placed code k) (he : Entry c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hfmt : TwiceFormatSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c entry (Pe c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨ (∃ g', AtC k c errNew (PE c) g' st') ∨
      HeadStop c st') st :=
  (checks_run_twice hp he hbcmp hdk hfmt hA).mono fun _ h ↦ h.imp_right (·.imp_right fun h ↦ .inr ⟨.inl h.1, h.2⟩)

/-- **An early error**: `ExecError::new`, the error's word, the return. -/
theorem err_run (hp : Placed code k) (he : Entry c) (hnew : ExecErrorNewAllocSpec c.rt c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ EarlyErr c st' ∨ HeadStop c st') st := by
  have herr : c.GivenTwice ∨ ProverAsm.Model.Execute.maxCells ≤ c.mf := by
    obtain ⟨_, _, _, h⟩ := hA.p.rt
    exact h.elim (fun h ↦ .inr h.2.1) fun h ↦ .inl h.2.2.1
  refine (errNew_step hp he hnew hA).bind fun s1 h ↦ ?_
  rcases h with ⟨g1, h1⟩ | h
  swap
  · exact .done _ (.inr (.inr ⟨herr, h⟩))
  -- the result is apart from the frame, so the return's pops leave it
  have hap : ∀ {i}, i < 296 → ¬ InRange c.fr.base (frameSize + 8) (c.res + BitVec.ofNat 64 i) := fun hi h ↦
    Apart.not_inRange (Apart.symm' (he.ok.area_frame he.res)) he.res.2.1 he.ok.frame_clean.1 hi h
  refine (errRet_step hp he (Res := fun d bl ↦ ∃ e, P0Err c e ∧ ErrOut c e d bl)
    (fun d bl e h1 h2 ↦ ⟨e, h1, h2⟩) h1).bind fun s2 ⟨g2, h2⟩ ↦ ?_
  have hstab : ∀ (d d' : DataMem) (bl : List Region), SameOutside d d' (InRange c.fr.base (frameSize + 8)) →
      (∃ e, P0Err c e ∧ ErrOut c e d bl) → ∃ e, P0Err c e ∧ ErrOut c e d' bl := by
    rintro d d' bl hs ⟨e, h3, h4, h5⟩
    refine ⟨e, h3, h4.of_agree fun i hi ↦ hs _ (hap (by omega)), errAtRes_of_agree h5 fun t ht ↦ ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (hap (by omega))
  refine (ret_step hp he hstab h2).mono fun s3 ⟨h3, h4, h5, h6, h7⟩ ↦ .inl ?_
  obtain ⟨σ', bl, hrt, e, he0, heo⟩ := h7.rt
  refine ⟨h3, h4, h5, h6.mono fun q hq ↦ ?_, h7.df, σ', bl, e, hrt, he0, heo⟩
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
    · exact .inl (hin he.ok.frame_clean.1 (Nat.le_add_right _ _) q1 q2)
    · exact .inr (.inl (hin he.res.2.1 le_rfl q1 q2))
    · exact .inr (.inr (.inl (hin he.vec.2.1 le_rfl q1 q2)))
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inr (.inr hq)))
  · exact .inr (.inr (.inr (.inl (.inr hq))))

/-- **The loop over the hint map**, from its first group: every entry's event and `at[pc]` written. -/
theorem hints_run (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc hs.length) (he2 : Entry2 c nc hs ctrl N)
    (hmal : MallocSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c grp0 (PGrp0 c nc hs ctrl) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c mr2 (PMr2 c nc hs ctrl N) g' st') st := by
  -- the groups without a full bucket
  have grps : ∀ n, ∀ t G g st, AtC k c grp (PGrp c nc hs ctrl N t G) g st → N - 16 * G ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ G' b g', AtC k c bkt (PBkt c nc hs ctrl N t G' b) g' st') st := by
    intro n
    induction n with
    | zero => exact fun t G g st hA hn ↦ absurd hA.p.2.2 (by omega)
    | succ n ih =>
      intro t G g st hA hn
      have := hA.p.2.2
      refine (grp_step hp he he2 hA).bind fun s1 h ↦ ?_
      rcases h with ⟨g', h⟩ | ⟨b, g', h⟩
      · exact ih t (G + 1) g' s1 h (by omega)
      · exact .done _ ⟨G + 1, b, g', h⟩
  -- the entries left
  have items : ∀ n, ∀ t G j0 g st, AtC k c item (PItem c nc hs ctrl N t G j0) g st → hs.length - t ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c mr2 (PMr2 c nc hs ctrl N) g' st') st := by
    intro n
    induction n with
    | zero => exact fun t G j0 g st hA hn ↦ absurd hA.p.2.1 (by omega)
    | succ n ih =>
      intro t G j0 g st hA hn
      have := hA.p.2.1
      have next : ∀ G' b g' st', AtC k c bkt (PBkt c nc hs ctrl N t G' b) g' st' →
          Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c mr2 (PMr2 c nc hs ctrl N) g' st') st' := by
        intro G' b g' st' h
        refine (bkt_step hp he he1 he2 h).bind fun s1 ⟨g1, h1⟩ ↦ ?_
        refine (put_step hp he he2 hmal h1).bind fun s2 h2 ↦ ?_
        rcases h2 with ⟨g2, h2⟩ | h2
        · exact ih (t + 1) G' (b + 1) g2 s2 h2 (by omega)
        · exact .done _ h2
      refine (item_step hp he he2 hA).bind fun s1 h ↦ ?_
      rcases h with ⟨b, g1, h⟩ | ⟨g1, h⟩
      · exact next G b g1 s1 h
      · exact (grps _ t G g1 s1 h le_rfl).bind fun s2 ⟨G', b, g2, h2⟩ ↦ next G' b g2 s2 h2
  exact (grp0_step hp he he2 hA).bind fun s1 ⟨g1, h1⟩ ↦ items _ 0 0 0 g1 s1 h1 le_rfl

/-- **From the entry to `Plan::new`'s dispatch** (`tlsC`), or an early error's return, or a stop (`HeadStop`). -/
theorem head_run (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc hs.length) (he2 : Entry2 c nc hs ctrl N)
    (hidx : TlsIdx c) (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hfmt : TwiceFormatSpec c.rt c.S)
    (hnew : ExecErrorNewAllocSpec c.rt c.S) (hcal : CallocSpec c.rt c.S) (hmal : MallocSpec c.rt c.S) {tb : BitVec 64}
    (htls : TlsGetAddrSpec c.rt c.S tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtC k c tlsC (PTls c nc hs ctrl N tb) g st) ∨ EarlyErr c st ∨
      HeadStop c st) ⟨c.m0, Host.addrOf k⟩ := by
  refine (checks_run hp he hbcmp hdk hfmt (entry_at he)).bind fun s1 h ↦ ?_
  rcases h with ⟨g1, h1⟩ | ⟨g1, h1⟩ | h
  rotate_left
  · exact (err_run hp he hnew h1).mono fun _ h ↦ .inr h
  · exact .done _ (.inr (.inr h))
  -- the index table and the events' buffer
  have hsz : ∀ g st, AtC k c sz (PSz c nc) g st → Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', AtC k c hloop (PHm c nc hs.length) g' st') ∨ AllocAbort st') st := fun g st h ↦ by
    refine (sz_step hp he he1 h).bind fun s2 ⟨g2, h2⟩ ↦ (mal_step hp he he1 hmal h2).bind fun s3 h ↦ ?_
    rcases h with h | ⟨g3, h3⟩
    · exact .done _ (.inl h)
    · exact malRet_step hp he h3
  have hbuf : Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c hloop (PHm c nc hs.length) g' st') ∨
      AllocAbort st') s1 := by
    refine (ok_step hp he he1 hcal h1).bind fun s2 h ↦ ?_
    rcases h with ⟨g2, h2⟩ | ⟨g2, h2⟩
    · exact hsz g2 s2 h2
    refine (calRet_step hp he h2).bind fun s3 h ↦ ?_
    rcases h with ⟨g3, h3⟩ | h
    · exact hsz g3 s3 h3
    · exact .done _ (.inr h)
  have htlsC : ∀ g st, AtC k c p231 (P231 c nc hs ctrl N) g st → Eventually (step1 Host.exe) (fun st ↦
      (∃ g, AtC k c tlsC (PTls c nc hs ctrl N tb) g st) ∨ EarlyErr c st ∨ HeadStop c st) st := fun g st h ↦
    (tls_step hp he htls hplt hidx h).mono fun _ h ↦ .inl h
  refine hbuf.bind fun s2 h ↦ ?_
  rcases h with ⟨g2, h2⟩ | h
  swap
  · exact .done _ (.inr (.inr (.inl h)))
  refine (hloop_step hp he he2 h2).bind fun s3 h ↦ ?_
  rcases h with ⟨g3, h3⟩ | ⟨g3, h3⟩
  swap
  · exact htlsC g3 s3 h3
  refine (hints_run hp he he1 he2 hmal h3).bind fun s4 ⟨g4, h4⟩ ↦ (mr2_step hp he h4).bind fun s5 h ↦ ?_
  rcases h with ⟨g5, h5⟩ | h
  · exact htlsC g5 s5 h5
  · exact .done _ (.inr (.inr (.inl h)))

end

#guard_axioms head_run

end ProverX64V3Clmul.Execute.ExecOnce
