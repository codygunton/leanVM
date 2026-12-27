module

public import ProverX64V3Clmul.Trace.Append.Body.XDropEnd
public import ProverX64V3Clmul.Trace.Append.Body.XClearR
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XDropEnd

/-!
# The frees after the `XOR` table's inline dispatch, with R14 (x86-64)

`append_xdropR` is `append_xdrop` with R14 kept: the tests' walks (`wXq44`, `wXq103`, as `wXd44` and `wXd103`) keep it, and
`free` keeps the callee-saved registers. From `AtXClearedR` (R14 the parts' array) it reaches `AtXDroppedR`: `AtXDropped`, and R14
the parts' array, which the `MUL` table's tasks' loop reads at its first part.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **`AtXDropped`, and R14 the parts' array.** -/
def AtXDroppedR (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  AtXDropped K0 rt S C m st ∧ reg st.data .r14 = (C.Q .xor).pp

end

end

set_option Elab.async false

sym_walk wXq44 := run xDropSeg (jumpTable xDropSeg) [7, 13] 2 xdS
sym_walk wXq103 := run xDropSeg (jumpTable xDropSeg) [13] 7 xdS

public section

section
variable [Host] {rt : Runtime} {S : Nat} {m0 : MachineData} {F hb : BitVec 64}

/-- **`dst`'s free, R14 kept** (`xd_44`; directive 2 of `xDropSeg`, `cmpq $0, 104(%rsp)`): its capacity `c` at `F + 104`, its pointer `p` at
`F + 112`; to `.LBB507_103` (directive 7), with `free` of the live block `(p, n)` unless `c` is `0`. -/
theorem xe_44 {k : Nat} (hp : Placed xDropSeg k) (hfree : FreeSpec rt S) (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState}
    {st : MachineState} (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 2))
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) {c : Nat} {p : BitVec 64} {n : Nat} (hc : c < 2 ^ 64)
    (hcw : WordAt st.data.dmem (slot F 104) 8 c) (hpw : WordAt st.data.dmem (slot F 112) 8 p.toNat)
    (hl : c ≠ 0 → (p, n) ∈ σ.live) :
    Eventually (step1 Host.exe) (fun st' ↦ XdOut k 7 rt S m0 F hb σ st.data.dmem c (p, n) (reg st.data .rbx) st' ∧
      reg st'.data .r14 = reg st.data .r14) st := by
  have hwf := xd_wf hy hr (Host.addrOf (k + 7)).toBitVec
  have hm0 := xd_match hr hrsp (Host.addrOf (k + 7)).toBitVec
  have hcv := xd_cond (ret := (Host.addrOf (k + 7)).toBitVec) (o := 104) hc hcw
  refine walk_then hp wXq44 hwf.toWFRo ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcv] at hc1
    exact .done _ ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, hm'.regs .rbx _ rfl,
      .inl ⟨of_decide_eq_true hc1, hm'.dmem_eq hwf rfl⟩⟩, hm'.regs .r14 _ rfl⟩
  · rintro ⟨d1, pc1⟩ ⟨hm1, ⟨hc1, -⟩, hpc1, hret1⟩
    rw [hcv] at hc1
    have hc0 : c ≠ 0 := of_decide_eq_false hc1
    have hrsp1 : rspOf d1 = F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    have hrdi : reg d1 .rdi = p := by
      refine (hm1.regs .rdi (.load 0 120 8) rfl).trans ?_
      show (xdEnv st.data F (Host.addrOf (k + 7)).toBitVec).load 0 (112 + 8) 8 = p
      rw [frame_load rfl rfl hpw, ofNat_toNat']
    refine xd_free hfree hy hr hpc1 hrsp1 (hm1.df.trans hdf) (hm1.kept hwf) (xd_push hm1 hwf rfl rfl) hrdi
      (hl hc0) fun st2 σ' h1 h2 h3 h4 x hr2 ↦ .done _ ⟨⟨h1.trans hret1, h2, h4, (h3 .rbx rfl).trans (hm1.regs .rbx _ rfl),
        .inr ⟨hc0, σ', x, hr2⟩⟩, (h3 .r14 rfl).trans (hm1.regs .r14 _ rfl)⟩

/-- **The tasks' free, R14 kept** (`xd_103`; `.LBB507_103`, directive 7 of `xDropSeg`, `cmpq $0, 56(%rsp)`): their capacity `c` at `F + 56`, their
pointer `p` at `F + 64`; to `.LBB507_105` (directive 13), with `free` of the live block `(p, n)` unless `c` is `0`. -/
theorem xe_103 {k : Nat} (hp : Placed xDropSeg k) (hfree : FreeSpec rt S) (hy : RHyp S F (fun _ ↦ False) hb) {σ : RtState}
    {st : MachineState} (hr : RsRt rt S m0 F (fun _ ↦ False) hb σ st.data.dmem) (hpc : st.pc = Host.addrOf (k + 7))
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) {c : Nat} {p : BitVec 64} {n : Nat} (hc : c < 2 ^ 64)
    (hcw : WordAt st.data.dmem (slot F 56) 8 c) (hpw : WordAt st.data.dmem (slot F 64) 8 p.toNat)
    (hl : c ≠ 0 → (p, n) ∈ σ.live) :
    Eventually (step1 Host.exe) (fun st' ↦ XdOut k 13 rt S m0 F hb σ st.data.dmem c (p, n) (reg st.data .rbx) st' ∧
      reg st'.data .r14 = reg st.data .r14) st := by
  have hwf := xd_wf hy hr (Host.addrOf (k + 13)).toBitVec
  have hm0 := xd_match hr hrsp (Host.addrOf (k + 13)).toBitVec
  have hcv := xd_cond (ret := (Host.addrOf (k + 13)).toBitVec) (o := 56) hc hcw
  refine walk_then hp wXq103 hwf.toWFRo ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [hcv] at hc1
    exact .done _ ⟨⟨hpc', (hm'.regs .rsp _ rfl).trans (fb_add8 F), hm'.df.trans hdf, hm'.regs .rbx _ rfl,
      .inl ⟨of_decide_eq_true hc1, hm'.dmem_eq hwf rfl⟩⟩, hm'.regs .r14 _ rfl⟩
  · rintro ⟨d1, pc1⟩ ⟨hm1, ⟨hc1, -⟩, hpc1, hret1⟩
    rw [hcv] at hc1
    have hc0 : c ≠ 0 := of_decide_eq_false hc1
    have hrsp1 : rspOf d1 = F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    have hrdi : reg d1 .rdi = p := by
      refine (hm1.regs .rdi (.load 0 72 8) rfl).trans ?_
      show (xdEnv st.data F (Host.addrOf (k + 13)).toBitVec).load 0 (64 + 8) 8 = p
      rw [frame_load rfl rfl hpw, ofNat_toNat']
    refine xd_free hfree hy hr hpc1 hrsp1 (hm1.df.trans hdf) (hm1.kept hwf) (xd_push hm1 hwf rfl rfl) hrdi
      (hl hc0) fun st2 σ' h1 h2 h3 h4 x hr2 ↦ .done _ ⟨⟨h1.trans hret1, h2, h4, (h3 .rbx rfl).trans (hm1.regs .rbx _ rfl),
        .inr ⟨hc0, σ', x, hr2⟩⟩, (h3 .r14 rfl).trans (hm1.regs .r14 _ rfl)⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The frees, with R14** (x86-64): `append_xdrop` from `AtXClearedR` to `AtXDroppedR`, R14 kept. -/
theorem append_xdropR (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) (hfree : FreeSpec rt S) {st : MachineState}
    (hs : AtXClearedR K0 rt S C m st) : Eventually (step1 Host.exe) (AtXDroppedR K0 rt S C m) st := by
  obtain ⟨⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, hfew, r, hk, hm, hx⟩, hr14⟩ := hs
  have hx' := hx
  obtain ⟨hpc, hrsp, hdf, hrbx, hk2, hs2, -⟩ := hx'
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨hkE, hsE, hW⟩ := r.endW h hk hm hk2 hs2
  have ht := (append_call_pre h).rtab .xor
  have hyy := (append_call_pre h).thyp .xor
  have hry : RHyp S C.F (fun _ ↦ False) (rszCtx C m σT dT).hb :=
    ⟨hyy.frame, hyy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hyy.keepLow q (hyy.zKeep q (ht.zHdr q hq)),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ' st.data.dmem :=
    ⟨RtAt.of_same r.rs.rt hkE hsE (fun q hq ↦ (hW q hq).2.1)
      (fun l hl i hi hq ↦ (hW _ hq).2.2.1 l hl i hi (by simp [InRange])),
      fun q hq ↦ ⟨hkE q (r.rs.lowOk q hq).1, (r.rs.lowOk q hq).2⟩, fun q hq ↦ ⟨hkE q (r.rs.hdrOk q hq).1, (r.rs.hdrOk q hq).2⟩,
      fun _ h ↦ h.elim⟩
  -- The frame's words at the dispatch's end: as at the head's end.
  have fw : ∀ {o v : Nat}, 48 ≤ o → o + 8 ≤ 168 → WordAt m0.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o v} ho1 ho2 hw ↦ hw.of_agree fun i hi ↦ hsE _ fun hq ↦ by
      have hlow : low C.F S (slot C.F o + BitVec.ofNat 64 i) :=
        slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
      rcases (hW _ hq).2.2.2 with hs | hs
      · have e1 := hF.slot_toNat (o := 32) (by omega)
        have e2 := hF.slot_toNat (o := o) (by omega)
        have hh := hF.hi
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), e1, e2] at hs
        omega
      · exact hs hlow
  set Cn := chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) with hCn
  have hEn : C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0 < 2 ^ 62 := h.rowsLt .xor
  have hc64 : Cn < 2 ^ 64 := by rw [hCn]; unfold chunksOf; omega
  have hcw : WordAt st.data.dmem (slot C.F 104) 8 Cn := fw (by omega) (by omega) r.words.dcap
  have hpw : WordAt st.data.dmem (slot C.F 112) 8 dp.toNat := fw (by omega) (by omega) r.words.dptr
  have htc : WordAt st.data.dmem (slot C.F 56) 8 hv.cap.toNat := fw (by omega) (by omega) r.frame.cap
  have htp : WordAt st.data.dmem (slot C.F 64) 8 hv.ptr.toNat := fw (by omega) (by omega) r.frame.ptr
  have hl1 : Cn ≠ 0 → (dp, 8 * Cn) ∈ σ'.live := fun h0 ↦ r.dst.live (Nat.pos_of_ne_zero h0)
  have hp := xDropSeg_placed hcode
  have e44 : b119Offset + 44 = b125Offset + 2 := by decide
  have hpc' : st.pc = Host.addrOf (K0 + b125Offset + 2) := by rw [hpc, Nat.add_assoc, e44, ← Nat.add_assoc]
  have stkLow : ∀ {q}, ¬ low C.F S q → ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q :=
    fun hl hs ↦ hl (inRange_le hs (by omega))
  refine (xe_44 hp hfree hry hrE hpc' hrsp hdf hc64 hcw hpw hl1).bind fun st1 hst1 ↦ ?_
  obtain ⟨⟨hpc1, hrsp1, hdf1, hrbx1, hcase1⟩, hr141⟩ := hst1
  -- After `dst`'s free: the runtime at `σ1`.
  obtain ⟨σ1, hr1, hdst⟩ : ∃ σ1, RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ1 st1.data.dmem ∧
      ((Cn = 0 ∧ σ1 = σ' ∧ st1.data.dmem = st.data.dmem) ∨
        (Cn ≠ 0 ∧ XFree rt S C.F σ' st.data.dmem σ1 st1.data.dmem (dp, 8 * Cn))) := by
    rcases hcase1 with ⟨h0, hd⟩ | ⟨h0, σ1, x, hr1⟩
    · exact ⟨σ', hd ▸ hrE, .inl ⟨h0, rfl, hd⟩⟩
    · exact ⟨σ1, hr1, .inr ⟨h0, x⟩⟩
  have htc1 : WordAt st1.data.dmem (slot C.F 56) 8 hv.cap.toNat := by
    rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact htc
    · exact x.frameWord hF hrE (hl1 h0) (by omega) htc
  have htp1 : WordAt st1.data.dmem (slot C.F 64) 8 hv.ptr.toNat := by
    rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact htp
    · exact x.frameWord hF hrE (hl1 h0) (by omega) htp
  have hl2 : hv.cap.toNat ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := fun h0 ↦ by
    obtain ⟨h1, -, h3⟩ := r.tasksIn h h0
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact h1
    · rw [x.live]; exact (List.mem_erase_of_ne h3).mpr h1
  -- The table's bytes after `dst`'s free.
  have tab1 : ∀ q, XTab C hc cp q → st1.data.dmem.get? q = st.data.dmem.get? q ∧ (st1.data.dmem.get? q).isSome ∧
      ¬ σ1.own q ∧ ¬ low C.F S q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := r.tabOff h hkE hq
    rcases hdst with ⟨-, rfl, hd⟩ | ⟨-, x⟩
    · rw [hd]; exact ⟨rfl, h1, h2, h3, h5⟩
    · obtain ⟨e1, e2, e3⟩ := x.keepAt h1 h2 (stkLow h3) h4
      exact ⟨e1, e2, e3, h3, h5⟩
  refine (xe_103 hp hfree hry hr1 hpc1 hrsp1 hdf1 (hv.cap.isLt) htc1 htp1 hl2).mono
    fun st2 hst2 ↦ ?_
  obtain ⟨⟨hpc2, hrsp2, hdf2, hrbx2, hcase2⟩, hr142⟩ := hst2
  have e13 : b125Offset + 13 = b129Offset := by decide
  obtain ⟨σF, hrtF, htask, tab2⟩ : ∃ σF, RtAt rt σF st2.data.dmem ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st2.data.dmem = st1.data.dmem) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 st1.data.dmem σF st2.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      ∀ q, XTab C hc cp q → st2.data.dmem.get? q = st1.data.dmem.get? q := by
    rcases hcase2 with ⟨h0, hd⟩ | ⟨h0, σF, x, hrF⟩
    · exact ⟨σ1, hd ▸ hr1.rt, .inl ⟨h0, rfl, hd⟩, fun q _ ↦ by rw [hd]⟩
    · refine ⟨σF, x.rt, .inr ⟨h0, x⟩, fun q hq ↦ ?_⟩
      obtain ⟨-, h2, h3, h4, h5⟩ := tab1 q hq
      exact (x.keepAt h2 h3 (stkLow h4) h5).1
  refine ⟨⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, st, σ1, st1.data.dmem, σF, hfew, r, hk, hm, hx, ?_, htask,
    ?_, hrsp2, hdf2, hrbx2.trans (hrbx1.trans hrbx), hrtF, fun q hq ↦ (tab2 q hq).trans (tab1 q hq).1⟩,
    hr142.trans (hr141.trans hr14)⟩
  · rcases hdst with ⟨h0, e, hd⟩ | ⟨h0, x⟩
    · exact .inl ⟨h0, e, hd⟩
    · exact .inr ⟨h0, x⟩
  · rw [hpc2, Nat.add_assoc, e13]


end

end

#guard_axioms xe_44
#guard_axioms xe_103
#guard_axioms append_xdropR

end ProverX64V3Clmul.Trace.Append.Body
