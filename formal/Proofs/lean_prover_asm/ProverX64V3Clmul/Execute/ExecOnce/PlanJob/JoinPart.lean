module

public import ProverAsm.Contract.Prove.ReadyAfterPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.DonePart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.InlWalkPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.LockJob
public import ProverAsm.Heavy

/-!
# Part of `Join` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Join`:
`At378`, `frame_ok`, `r13_word`, `site_378`, `clear_run`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.DispKit (isNone_of_kept ColdStop)
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK initKr)

@[expose] public section

/-- **Before the clear of `IN_TASK`** (378), from the head `d1`. -/
structure At378 [Host] (k : Nat) (c : Call) (tb : BitVec 64) (d1 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 378)
  rsp : rspOf st.data = siteF c
  df : st.data.df = false
  regs : ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st.data x = reg d1 x
  stk : ∀ q, OnStk c q → (st.data.dmem.get? q).isSome
  slot : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 16) 8 (tb + addrOf inTaskDtpoffLabel).toNat
  it : (st.data.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData}
    {r1 : RtState} {H1 : BitVec 64 → Prop}
  {d1 : MachineData}

/-- **The kit's frame.** -/
theorem frame_ok (he : Entry c) (hS : 8 ≤ c.S) (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r1 H1 d1.dmem)
    {d : DataMem} (hd : ∀ q, OnStk c q → (d.get? q).isSome) :
    NoWrap (c.fr.base - 8#64) 2912 ∧ Mapped d (c.fr.base - 8#64) 2912 ∧ ¬ InRange (c.fr.base - 8#64) 2912
        (tb + addrOf inTaskDtpoffLabel) := by
  obtain ⟨h1, h2, h3⟩ := base_nums he
  obtain ⟨h4, -⟩ := kit_base he hS
  have hnw : NoWrap (c.fr.base - 8#64) 2912 := by unfold NoWrap; rw [h4]; omega
  have num : ∀ {x s y : Nat}, s + 2896 ≤ x → 8 ≤ s → x - 2904 ≤ y → y < x - 2904 + 2912 → x - (s + 2896) ≤ y ∧
      y < x + 8 := by omega
  have key : ∀ q, InRange (c.fr.base - 8#64) 2912 q → OnStk c q := fun q hq ↦ by
    rw [Sym.inRange_iff hnw, h4] at hq
    exact (onStk_iff he).2 (num h2 hS hq.1 hq.2)
  refine ⟨hnw, fun i hi ↦ hd _ (key _ (ProverAsm.Runtime.inRange_add hi)), fun hq ↦ it_offstk R (key _ hq)⟩

end

section
variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
    {N : Nat} {tb cell : BitVec 64} {off T n Sd Sc : Nat}
  {σs : RtState} {ms : MachineData} {r r1 σ1 : RtState} {H H1 M Hq : BitVec 64 → Prop} {g : Nat → BitVec 64}
      {st s st1 : MachineState} {d1 : MachineData} {t : Option GPowHdr}
  {p wp : BitVec 64} {sc : Scratches} {bl : List Region} {hp : Nat → BitVec 64} {l1 : Nat → BitVec 64 × Nat}
      {q : BitVec 64} {R : BitVec 64 → Prop} {d : DataMem}

/-- **R13 at the head** is the frame's word at 48. -/
theorem r13_word (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (hd : ∀ o, 48 ≤ o → o < 56 →
    d.get? (c.fr.base + BitVec.ofNat 64 o) = st.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o)) :
    BitVec.ofNat 64 (wordOf d (siteF c + BitVec.ofNat 64 40) 8) = reg st.data .r13 := by
  have hw : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 48) 8 (nS.eval (tlsC.envAt k g st.data)).toNat :=
      tls_word hA (v := nS) (by simp [tlsC, tlsWords])
  have e : siteF c + BitVec.ofNat 64 40 = c.fr.base + BitVec.ofNat 64 48 := addr_add _ 8 40
  rw [e, (ProverX64V3Clmul.Execute.ExecOnce.PlanJob.wordAt_move hw fun i hi ↦ ?_ : WordAt d (c.fr.base + BitVec.ofNat 64
      48) 8 _).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (hA.m.regs .r13 nS rfl).symm
  · rw [addr_add]
    exact hd _ (by omega) (by omega)

/-- **From the pool's site to 378.** -/
theorem site_378 (he : Entry c) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (E : Entered rt c tb off
    (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (A : AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t s) (hSd : Sd + drainFrame ≤ c.S)
    {J Wr : BitVec 64 → Prop}
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} (hWr : ∀ q, Wr q → ¬ OnStk c q)
    (X : SiteTo site k rt T p wp cell sc (siteF c) Sd sc.lines r1 J End Wr s.data σ1 l1 st1) : At378 k c tb d1 st1 := by
  have R1 := E.real
  have hv := A.voc
  have hm := A.mem
  have hn := A.names
  have hS := A.st
  obtain ⟨i1, i2, i3⟩ := it_img R1
  have lineM : ∀ {q}, InLines sc.lines T q → H1 q := fun {q} ⟨i, hi, hq⟩ ↦
    names_held hm hn (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _
        List.mem_cons_self⟩, hq⟩))
  have nrt : ∀ {q}, (d1.dmem.get? q).isSome → ¬ r1.own q → ¬ InLines sc.lines T q → ¬ RtMem r1 T sc.lines s.data.dmem
      q := fun h1 h2 h3 hx ↦
    hx.elim h2 fun hx ↦ hx.elim (isNone_absurd (hS.kept _ h1)) h3
  obtain ⟨b1, b2, b3⟩ := base_nums he
  obtain ⟨n1, -, -⟩ := siteF_nums he
  have hF : frameSize = 2896 := rfl
  refine ⟨X.pc, X.rsp, X.df, fun x hx ↦ ?_, fun q hq ↦ ?_, wordAt_move hS.slot fun i hi ↦ ?_, ?_⟩
  · have hr := hS.regs
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (X.regs (.rbx, .kept) (by simp [site])).trans (hr .rbx (by simp [initKr]))
    · exact (X.regs (.rbp, .sav 32) (by simp [site])).trans (hr .rbp (by simp [initKr]))
    · refine (X.regs (.r13, .rel 40) (by simp [site])).trans ((r13_word hA fun o h1 h2 ↦ ?_).trans ?_)
      · exact (hS.frame o h1 (by omega)).trans (E.frame o h1 (by omega))
      · show reg st.data .r13 = d1.regs.get64 .r13
        rw [E.regs]
  · obtain ⟨a1, a2, a3, -⟩ := R1.stk q hq
    exact X.kept q (nrt a1 a2 fun hx ↦ a3 (lineM hx)) (hS.kept q a1)
  · rw [addr_add]
    have e : (c.fr.base + BitVec.ofNat 64 (16 + i)).toNat = (rspOf c.m0).toNat - 2896 + (16 + i) :=
        by rw [toNat_add_ofNat _ _ (by omega), b1]
    have hs : OnStk c (c.fr.base + BitVec.ofNat 64 (16 + i)) :=
        he.ok.frame_scratch (ProverAsm.Runtime.inRange_add (show 16 + i < frameSize + 8 by omega))
    obtain ⟨a1, a2, a3, -⟩ := R1.stk _ hs
    refine X.off _ (fun hx ↦ a3 (names_held hm hn (.inl ⟨A.T2, .inl hx⟩))) (fun hx ↦ ?_) (fun hx ↦ by
        rw [e, n1] at hx; omega) (nrt a1 a2 fun hx ↦ a3 (lineM hx)) (fun hx ↦ hWr _ hx hs) ?_
    · rcases (lateFree_held hm hn A.T2 hx).1 with hx | ⟨l, hl, hx⟩
      · exact a3 (names_held hm hn hx)
      · exact a3 ((hm _).2 (.inl (obj_held hv R1.img.loader.scratch (start_obj l hl) hx)))
    · rintro ⟨w, hw, hx⟩
      have hb : 16 ≤ w.1 ∧ w.1 + w.2 ≤ 40 := (show ∀ w ∈ site.frW, 16 ≤ w.1 ∧ w.1 + w.2 ≤ 40 by decide) w hw
      have e2 : (siteF c + BitVec.ofNat 64 w.1).toNat = (siteF c).toNat + w.1 := toNat_add_ofNat _ _ (by omega)
      rw [Sym.inRange_iff (by rw [e2]; omega), e2, e] at hx
      omega
  · refine X.kept _ (nrt i1 i2 fun hx ↦ ?_) (hS.kept _ i1)
    obtain ⟨i, hi, hx⟩ := hx
    exact stat_off_live R1 hv (.inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_self Nat.one_pos))))) _
        (line_live hn hi hx) hx

/-- **The clear of `IN_TASK`.** -/
theorem clear_run (hp' : Placed code k) (he : Entry c) (hS : 8 ≤ c.S) (R1 : RealAt rt c tb off (readyVocab tb cell off
    σs ms).Sh r1 H1 d1.dmem) (A : At378 k c tb d1 st1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 381) ∧ rspOf st'.data = siteF c ∧
        st'.data.df = false ∧
      (∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st'.data x = reg d1 x) ∧ st'.data.dmem.get?
          (tb + addrOf inTaskDtpoffLabel) = some 0 ∧
      ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → st'.data.dmem.get? q = st1.data.dmem.get? q) st1 := by
  obtain ⟨h1, h2, h3⟩ := frame_ok he hS R1 A.stk
  refine (clear_walk (B := c.fr.base - 8#64) hp' h1 h2 A.pc (A.rsp.trans (kit_rsp c).symm) A.it h3 (by
      rw [← kit_off c 16]; exact A.slot)).mono fun st' ⟨a1, a2, a3, a4, a5, a6⟩ ↦
    ⟨a1, a2.trans (kit_rsp c), a3.trans A.df, fun x hx ↦ (a4 x hx).trans (A.regs x hx), a5, a6⟩

end

end

#guard_axioms site_378
#guard_axioms clear_run

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
