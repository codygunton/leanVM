module

public import ProverX64V3Clmul.Ntt.HandOver.OwnWalk
public import ProverAsm.Runtime.LocalJob
public import ProverAsm.Contract.Commit.SinkMachine
public import Elf.X64.Sym.WalkIn

/-!
# TRIAL (held text): the hand-over closure's own code against `CodeSteps` version 3

Each field of `ProverAsm.Runtime.CodeSteps` at the own code's boundaries, for any representation `Rep` that gives
`RepOk`. The boundaries: `Mid` (the start of block `i`'s own code), `Sent` (the sink's entry) and `Back` (the claim's
return).
-/

namespace ProverX64V3Clmul.Ntt.HandOver.OwnH

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 LeanVM.Parameters
open ProverX64V3Clmul.Ntt.HandOver ProverAsm.Contract.Commit.SinkRealized

@[expose] public section

/-- A claim's closure context. -/
def cc (D : Disp) (y : HoArgs) (cl : Claim) (m0 : MachineData) : CCtx :=
  { toHoArgs := y, S := D.S, cell := D.cell, c := cl, σ0 := D.σ, lines := D.lines, m0 := m0 }

/-- The own code's writes: the closure's frame. -/
def OWr (m0 : MachineData) (q : BitVec 64) : Prop := InRange (rspOf m0 - 32#64) 40 q
/-- The own code's reads: the frame and the job's regions. -/
def ORd (y : HoArgs) (m0 : MachineData) (q : BitVec 64) : Prop := OWr m0 q ∨ InRegions y.rs q

section
variable [Host]

/-- The job's facts at `drain`'s entry. -/
structure JobOk (D : Disp) (y : HoArgs) (kH : Nat) : Prop where
  entry : LocalJob.EntryOk D
  placed : Placed TwiddlesAdditiveNttF64Closure0.code kH
  job : D.job.entry = Host.addrOf (kH + 0)
  data : D.job.data = y.env
  tasks : D.job.tasks = y.held / 2 ^ y.lr
  lr : y.lr ≤ 63
  dvd : 2 ^ y.lr ∣ y.held
  fh : y.firstRow + y.held < 2 ^ 64
  s32 : 32 ≤ D.S
  nw : ∀ r ∈ y.rs, NoWrap r.1 r.2
  rs : ∀ q, InRegions y.rs q → ¬ D.Local q ∧ ¬ D.Barred q
  stk : ∀ q, D.Stacks q → ¬ D.Barred q ∧ ¬ D.Fixed q
  /-- The claims may reach each of the stop entries. -/
  stop : ∀ st, AtStop st → D.stop st

/-- `JobOk.stop` can hold: all stop entries are stops that a dispatch may allow, a claim's panic among them. -/
theorem stopsOk_atStop : StopsOk AtStop :=
  ⟨fun _ h ↦ h, .inr fun _ h ↦ ⟨resumeUnwindLabel, by decide, h⟩⟩

variable {Loc : Type}

/-- What the own code needs of the representation. -/
structure RepOk (D : Disp) (y : HoArgs) (Rep : DataMem → Hand → DataMem × (Claim → Loc) → Prop) : Prop where
  loc : ∀ M γ s, Rep M γ s → ∀ q, D.Local q → (M.get? q).isSome
  pool : ∀ M M' γ s, Rep M γ s → D.View M M' → Rep M' γ s
  off : ∀ M γ s q, Rep M γ s → D.Local q ∨ InRegions y.rs q → ¬ γ.rt.own q
  env : ∀ M γ s, Rep M γ s → y.Env M

section
variable (D : Disp) (y : HoArgs) (kH : Nat) (Rep : DataMem → Hand → DataMem × (Claim → Loc) → Prop)
  (Mo : Claim → Nat → DataMem × (Claim → Loc) → Prop)

/-- What holds of a claim at each own boundary. -/
structure Base (cl : Claim) (m0 : MachineData) (γ : Hand) (st : MachineState) (s : DataMem × (Claim → Loc)) :
    Prop where
  of : ClaimOf D.T D.job.tasks cl
  stk : rspOf m0 = D.stk cl.worker
  wok : (cc D y cl m0).WOk
  rep : Rep st.data.dmem γ s
  al : (rspOf m0).toNat % 16 = 8

/-- **The start of block `i`'s own code.** -/
def Mid (cl : Claim) (m0 : MachineData) (i : Nat) (γ : Hand) (st : MachineState) (s : DataMem × (Claim → Loc)) :
    Prop :=
  Base D y Rep cl m0 γ st s ∧ Mo cl i s ∧
    ((i = cl.start ∧ st.pc = Host.addrOf (kH + 0) ∧ st.data = { m0 with dmem := st.data.dmem } ∧
        ∀ q, OWr m0 q → st.data.dmem.get? q = m0.dmem.get? q) ∨
      (st.pc = Host.addrOf (kH + site.ret) ∧ ∃ t, i = t + 1 ∧ ∃ mf, (cc D y cl m0).Pushed mf ∧
        (∀ j < 8, mf.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
        LoopAt ((cc D y cl m0).loopCtx mf) t (t + 1) st.data))

/-- What the claim keeps across block `i`'s call, entered at `m1`. -/
def Call (cl : Claim) (m0 : MachineData) (i : Nat) (m1 : MachineData) : Prop :=
  ∃ mf d, (cc D y cl m0).Pushed mf ∧
    (∀ j < 8, mf.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
    LoopAt ((cc D y cl m0).loopCtx mf) i i d ∧ CallW ((cc D y cl m0).loopCtx mf) kH i d m1

end

variable {D : Disp} {y : HoArgs} {kH : Nat} {Rep : DataMem → Hand → DataMem × (Claim → Loc) → Prop}
  {Mo : Claim → Nat → DataMem × (Claim → Loc) → Prop} {cl : Claim} {m0 : MachineData} {i : Nat} {γ : Hand}
  {st : MachineState} {s : DataMem × (Claim → Loc)}

theorem owr_stack (h : (cc D y cl m0).WOk) {q : BitVec 64} (hq : OWr m0 q) : scratchRet m0 D.S q := by
  obtain ⟨e, hi⟩ := inRange_base hq
  rw [← e]
  exact h.frame_stack hi

omit [Host] in
/-- The claim's stack is one of the claims' stacks. -/
theorem stk_of (h : rspOf m0 = D.stk cl.worker) {q : BitVec 64} (hq : scratchRet m0 D.S q) : D.Stk cl.worker q := by
  unfold scratchRet at hq
  rw [h] at hq
  exact hq

theorem Base.loc (h : Base D y Rep cl m0 γ st s) {q : BitVec 64} (hq : scratchRet m0 D.S q) : D.Local q :=
  .inl (.inl ⟨_, h.of.2.2, stk_of h.stk hq⟩)

theorem Base.local_ (h : Base D y Rep cl m0 γ st s) {q : BitVec 64} (hq : OWr m0 q) : D.Local q :=
  h.loc (owr_stack h.wok hq)

/-- Memory changed on the claim's frame only, with `Local` still mapped, is another view. -/
theorem view_of_frame (h : Base D y Rep cl m0 γ st s) (hr : RepOk D y Rep) {M : DataMem}
    (hs : SameOutside st.data.dmem M (OWr m0)) (hk : Kept st.data.dmem M) : D.View st.data.dmem M := fun q ↦
  ⟨fun hq ↦ hs q fun h1 ↦ hq (h.local_ h1), fun hq ↦ hk q (hr.loc _ _ _ h.rep q hq)⟩

/-- The claim's boundary facts in a view of its memory. -/
theorem Base.view (hr : RepOk D y Rep) (h : Base D y Rep cl m0 γ st s) {st' : MachineState}
    (hv : D.View st.data.dmem st'.data.dmem) : Base D y Rep cl m0 γ st' s :=
  ⟨h.of, h.stk, h.wok, hr.pool _ _ _ _ h.rep hv, h.al⟩

/-- The walks' hypotheses hold from any machine that has the entry's registers and the job's words. -/
theorem wok_of (h : (cc D y cl m0).WOk) {d : MachineData} (hd : d = { m0 with dmem := d.dmem })
    (hm : ∀ q, scratchRet m0 D.S q → (d.dmem.get? q).isSome) (he : y.Env d.dmem) : (cc D y cl d).WOk := by
  have hso := h.stackOk
  refine ⟨h.lr, h.dvdHeld, h.fh, h.s32, h.nw, h.lt, h.stop_le, ?_, ?_, ?_, ?_, ?_, he, ?_⟩
  · rw [hd]; exact h.rdi
  · rw [hd]; exact h.rsi
  · rw [hd]; exact h.rdx
  · have e : rspOf d = rspOf m0 := by rw [hd]; rfl
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · change D.S ≤ (rspOf d).toNat
      rw [e]; exact hso.1
    · change (rspOf d).toNat + 8 ≤ 2 ^ 64
      rw [e]; exact hso.2.1
    change (d.dmem.get? (rspOf d - BitVec.ofNat 64 D.S + BitVec.ofNat 64 j)).isSome
    rw [e]
    exact hm _ (inRange_add' hj)
  · rw [hd]; exact h.stackRs
  · rw [hd]; exact h.df

/-- A walk's step is a step of the machine's segment. -/
theorem lift (mf : DataMem) : ∀ s P, step1Acc ((cc D y cl m0).loopCtx mf).ORd ((cc D y cl m0).loopCtx mf).OWr
    Host.exe s P → RunStepIn Host.exe D.rt (ORd y m0) (OWr m0) s P :=
  fun _ _ h ↦ .inl (step1Acc_iff.mp h)

/-- **The own code's walk** from the start of block `i`: only the frame changed, to the sink's entry or the claim's
return. -/
theorem walk (J : JobOk D y kH) (hr : RepOk D y Rep) (h : Mid D y kH Rep Mo cl m0 i γ st s) :
    Eventually (RunStepIn Host.exe D.rt (ORd y m0) (OWr m0)) (fun st₁ ↦ D.stop st₁ ∨
      (SameOutside st.data.dmem st₁.data.dmem (OWr m0) ∧ Kept st.data.dmem st₁.data.dmem ∧
        ((i < cl.stop ∧ st₁.pc = y.s.entry ∧ Call D y kH cl m0 i st₁.data) ∨
          (i = cl.stop ∧ st₁.pc = retOf m0 ∧ rspOf st₁.data = rspOf m0 + 8#64 ∧
            (∀ g, calleeSaved g = true → st₁.data.regs.get64 g = m0.regs.get64 g) ∧ st₁.data.df = false)))) st := by
  obtain ⟨hb, -, hcase⟩ := h
  have hw := hb.wok
  have hF32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
  have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
  have hs32 : 32 ≤ (rspOf m0).toNat := Nat.le_trans hw.s32 hw.S_le
  rcases hcase with ⟨rfl, hpc, hst, hfr⟩ | ⟨hpc, t, rfl, mf, hpush, hret, hl⟩
  · obtain ⟨d, pc⟩ := st
    simp only at hpc hst hfr ⊢
    subst hpc
    have hr' : rspOf d = rspOf m0 := by rw [hst]; rfl
    have hw' := wok_of hw hst (fun q hq ↦ hr.loc _ _ _ hb.rep q (hb.loc hq)) (hr.env _ _ _ hb.rep)
    have e1 : ORd y d = ORd y m0 := by unfold ORd OWr; rw [hr']
    have e2 : OWr d = OWr m0 := by unfold OWr; rw [hr']
    rw [← e1, ← e2]
    refine (entryW hw' J.placed (lift _)).bindR fun st1 ⟨hpc1, hpush, hsame, hk1, hd1⟩ ↦ ?_
    refine (taskW (hw'.loop st1.data.dmem) hoCode J.placed (lift _) hd1 hpc1).monoR fun st2 h2 ↦ h2.imp (J.stop _)
      fun ⟨hpc2, hc⟩ ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ hc.kept q (hk1 q hq), .inl ⟨hw.lt, hpc2, st1.data.dmem, st1.data,
        ?_, fun j hj ↦ ?_, ?_, ?_⟩⟩
    · rw [hc.same q fun hin ↦ hq (by unfold OWr; unfold InRange at hin ⊢; exact Nat.lt_trans hin (by decide))]
      exact hsame q fun hin ↦ hq (by unfold OWr; unfold InRange at hin ⊢; exact Nat.lt_trans hin (by decide))
    · rw [hst] at hpush; exact hpush
    · have hin : OWr m0 (rspOf m0 + BitVec.ofNat 64 j) := by
        unfold OWr
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      rw [← hfr _ hin]
      refine hsame _ fun hin' ↦ ?_
      change InRange (rspOf d - 32#64) 32 _ at hin'
      rw [hr', ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hin'
      omega
    · rw [hst] at hd1
      exact ⟨hd1.lo, hd1.hi, hd1.rc, hd1.rb, hd1.re, hd1.rsp, hd1.saved, hd1.frame, hd1.env, hd1.frMapped, hd1.df⟩
    · rw [hst] at hc
      exact ⟨hc.c0, hc.rdi, hc.rsi, hc.rdx, hc.rcx, hc.rsp, hc.regs, hc.rc, hc.re, hc.same, hc.kept, hc.df, hc.ret⟩
  · refine (retW (hw.loop mf) hoCode J.placed (lift _) hl hpc).bindR fun st2 ⟨hd2, h2⟩ ↦ ?_
    rcases h2 with ⟨hpc2, hl2⟩ | ⟨hpc2, hlast, hl2⟩
    · refine (taskW (hw.loop mf) hoCode J.placed (lift _) hl2 hpc2).monoR fun st3 h3 ↦ h3.imp (J.stop _)
        fun ⟨hpc3, hc⟩ ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ hc.kept q (by rw [hd2]; exact hq),
          .inl ⟨hl2.hi, hpc3, mf, st2.data, hpush, hret, hl2, hc⟩⟩
      rw [hc.same q fun hin ↦ hq (by unfold OWr; unfold InRange at hin ⊢; exact Nat.lt_trans hin (by decide)), hd2]
    · exact (exitWR hw J.placed (lift _) hpush hret hpc2 hl2).monoR
        fun st3 ⟨hpc3, hrsp3, hsv3, hdf3, hd3⟩ ↦ .inr ⟨fun q _ ↦ by rw [hd3, hd2],
          fun q hq ↦ by rw [hd3, hd2]; exact hq,
          .inr ⟨hlast.symm, hpc3, hrsp3, hsv3, hdf3⟩⟩

end

end

end ProverX64V3Clmul.Ntt.HandOver.OwnH
