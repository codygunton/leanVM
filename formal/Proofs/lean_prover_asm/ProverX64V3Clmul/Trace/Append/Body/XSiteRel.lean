module

public import ProverX64V3Clmul.Trace.Append.Body.XSiteView
public import ProverX64V3Clmul.Trace.Append.Body.XRelSel
public import ProverX64V3Clmul.Trace.Append.Body.SetRelease

/-!
# A table's release, from the dispatch's result at the wait's end (x86-64)

For a `PSite` `P`: `PSite.At.vals`, the bytes that the release tests, at the view (`XVals`); `PSite.dispatch_out`, what the release
starts from at the wait's end (`PSite.Out`) and these bytes there, from the pool's contract's `DrainEnd` and the wait's invariant.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **At the wait's end**, for the `Pool` `p` and the frame `F`: RSP the frame, the pool's register and the guard's as `GuardedL`,
DF clear, the memory the release's walk needs (`RelMem`), the guard's word. -/
structure PSite.Out (P : PSite) (K0 : Nat) (p F : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (K0 + P.ret + P.last)
  rsp : reg st.data .rsp = F
  pr : reg st.data P.L.pr = p
  fr : reg st.data P.L.guard.fr = P.L.guard.val (p + BitVec.ofNat 64 poolDispatchLock)
  df : st.data.df = false
  mem : RelMem P.L.gs p F st.data.dmem
  guard : WordAt st.data.dmem (slot F P.L.gs) P.L.guard.n (P.L.guard.word (p + BitVec.ofNat 64 poolDispatchLock))

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {P : PSite} {σ : RtState}
  {l : Nat → BitVec 64 × Nat} {st o : MachineState} {mL : MachineData} {n : Nat}

/-- **At the end of a wait**, for any site whose table has the registers `rs` there as at the call: they are, RSP is past the return
address, the direction flag is clear, and the slots' bytes are as at the call. -/
theorem quiet_out {K : Quiet.Ctx} {f : List Directive} {k0 o : Nat} {tb : List (Nat × Quiet.AS)} {rs : List Reg64}
    (hf : Quiet.Frag f k0) {st : MachineState} (h : Quiet.Inv K k0 tb st) (hpc : st.pc = Host.addrOf (k0 + o))
    (hlast : Quiet.isInstr f[o - 1]? = true)
    (htb : tb.all (fun x ↦ decide (x.1 ≤ o) && (decide (x.1 ≠ o) || (decide (x.2.ph = .waited) &&
      ((.rsp, .ini .rsp 0) :: rs.map fun r ↦ (r, Quiet.AV.ini r 0)).all fun y ↦
        decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true) :
    rspOf st.data = rspOf K.m + 8#64 ∧ (∀ r ∈ rs, r ≠ .rsp → st.data.regs.get64 r = K.m.regs.get64 r) ∧
      st.data.df = false ∧ ∀ q, K.Slot q → st.data.dmem.get? q = K.m.dmem.get? q := by
  have hall := List.all_eq_true.mp htb
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := o) hf h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hlast
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y hy ↦ hs.regs y (Quiet.getR_mem
    (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  refine ⟨?_, fun r hr hne ↦ ?_, hs.df, hs.slots⟩
  · have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini K .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) List.mem_cons_self
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
    exact h
  · have h : st.data.regs.get64 r = Quiet.Ctx.ini K r + BitVec.ofNat 64 0 :=
      hreg (r, .ini r 0) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]

/-- **The guard's word at the view** (`WinL.guard` at `xmWr`), not the return slot. -/
theorem PSite.At.view_guard (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o) :
    WordAt (P.view K0 C Sd o.data).dmem (slot C.F P.L.gs) P.L.guard.n
      (P.L.guard.word (C.p + BitVec.ofNat 64 poolDispatchLock)) := by
  have hF : FrameFit S C.F := h.frameFit
  have wg := ho.win hX h
  have hgs := hX.gs
  refine wg.guard.of_agree fun i hi ↦ ?_
  rw [PSite.view_mem hX]
  refine Open.put_off fun hr ↦ ?_
  have := hF.lo
  have := hF.hi
  have hq : InRange (slot C.F P.L.gs) 8 (slot C.F P.L.gs + BitVec.ofNat 64 i) :=
    Nat.lt_of_lt_of_le (inRange_ofLt hi) P.L.guard_n
  have hr : InRange (C.F - 8#64) 8 (slot C.F P.L.gs + BitVec.ofNat 64 i) := hr
  unfold InRange at hr hq
  unfold slot at hq hr
  bv_omega

/-- **The `Pool`'s bytes from `p + 540` to `p + 560` at the view are `POOL`'s test's** (the lock's poison byte, the result
mutex, the payload): off the lock's word, the guard's, the window's words and the return slot. -/
theorem PSite.At.view_pool (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o)
    {o' k : Nat} (h1 : 540 ≤ o') (h2 : o' + k ≤ 560) : ∀ i < k, (P.view K0 C Sd o.data).dmem.get? (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) =
      st.data.dmem.get? (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) := fun i hi ↦ by
  have hF : FrameFit S C.F := h.frameFit
  have hT := ho.two
  have hgs := hX.gs
  have hq : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) :=
    BarFix.sub (Cfg.inRange_base_add hi) (show o' + k ≤ ProverAsm.Runtime.poolBytes by
      unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  rw [PSite.view_mem hX, Open.put_off fun hr ↦ pool_notLow h hT hq (low_of_frame hF (by unfold InRange at *; omega))]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? _ = _
  rw [Open.put_off (by unfold InRange; bv_omega), Open.put_off (by unfold InRange poolEntry; bv_omega)]
  refine (ho.same _ fun hw ↦ ?_).trans (by rw [ho.dmem])
  rcases hw with hw | hw | hw
  · unfold InRange poolDispatchLock at hw; bv_omega
  · exact pool_notLow h hT hq (slot_range_low hF (by omega) hw)
  · unfold WinP InRange poolCounter poolExited poolJob at hw; bv_omega

/-- **The tested bytes at the view** (`XVals`): the dispatch lock `1` (`WinL.lock`), `GLOBAL_PANIC_COUNT` `0` (the entry's
`NoPanic`, a static where `PoolWayNew` holds), and the result mutex with its poison byte and the payload `0` as at `POOL`'s test
(`PoolWayFreeNew.result`), none of them written by the lock, the guard, the window's head, `xmWr` or the return slot. -/
theorem PSite.At.vals (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o) :
    XVals C.p (P.view K0 C Sd o.data).dmem := by
  have wf := ho.free
  have w := wf.way
  have hT := ho.two
  have hd := ho.dmem
  have hgs := hX.gs
  have hF : FrameFit S C.F := h.frameFit
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have wg := ho.win hX h
  have hmem := PSite.view_mem (C := C) (Sd := Sd) hX K0 o.data
  -- A byte off the frame's stack: the view's is `xmWr`'s.
  have toX : ∀ q, ¬ low C.F S q → (P.view K0 C Sd o.data).dmem.get? q = (xmWr P.L.wb C o.data).dmem.get? q := fun q hl ↦ by
    rw [hmem]; exact Open.put_off fun hr ↦ hl (low_of_frame hF (by unfold InRange at *; omega))
  -- A byte off the `Pool`'s first word and `Pool::entry`: `xmWr`'s is the opening's.
  have toO : ∀ q, ¬ InRange C.p 8 q → ¬ InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q →
      (xmWr P.L.wb C o.data).dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ by
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off h1, Open.put_off h2]
  refine ⟨?_, wf.result.mutex.of_agree (ho.view_pool hX h (by omega) (by omega)),
    wf.result.payload.of_agree (ho.view_pool hX h (by omega) (by omega)), ?_⟩
  · exact wg.lock.of_agree fun i hi ↦ toX _ (pool_notLow h hT (BarFix.sub (Cfg.inRange_base_add hi)
      (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)))
  · -- `GLOBAL_PANIC_COUNT`: a static, the entry's where `PoolWayNew` holds; off the `Pool` and the frame.
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnp⟩ := (h.pool hT).pool
    refine (hnp : WordAt m.dmem (addrOf globalPanicCountLabel) 8 0).of_agree fun i hi ↦ ?_
    have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      Cfg.inRange_base_add hi
    have offP : ¬ InRange C.p ProverAsm.Runtime.poolBytes (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun hp ↦
      (h.pool hT).not_statics ⟨hT, .inl hp⟩ (.inr (.inr hq))
    rw [toX _ (gpc_notLow h w hi), toO _ (fun h0 ↦ offP (xoff_in0 hnw h0)) (fun h1 ↦ offP (xoff_in hnw (by decide) h1))]
    have hst : mL.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
        m.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := by
      rw [hd]; exact (static_at h w (.inr (.inr hq))).1
    refine (ho.same _ fun hw ↦ ?_).trans hst
    rcases hw with hw | hw | hw
    · exact offP (BarFix.sub hw (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
    · exact gpc_notLow h w hi (slot_range_low hF (by omega) hw)
    · exact offP hw.win.pool.1

end

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData}
  {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
  {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {Jb : BitVec 64 → Prop}

/-- **What the release reads is mapped at the wait's `out`**: the guard's word at `F + gs`, the `Pool`'s 32 bytes
from `p + 536` and `GLOBAL_PANIC_COUNT`, for the site's `I` (`PSite.quiet`) and what `ClaimRunIn.dispatch` returns there. -/
theorem PSite.post_mapped {P : PSite} {k : Nat}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m (P.waitCtx (reg m .rdi) m).Slot priv out J₀ I stop)
    (hc : Confined eff W R cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m (P.waitCtx (reg m .rdi) m).Slot priv stop stk mem) Jb R W)
    {st : MachineState} (hI : Quiet.Inv (P.waitCtx (reg m .rdi) m) (k + P.ret) P.waitTable st)
    (hE : ∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ'
      lines') :
    Mapped st.data.dmem (rspOf m + 8#64 + BitVec.ofNat 64 P.L.gs) 8 ∧
      Mapped st.data.dmem (reg m .rdi + BitVec.ofNat 64 536) 32 ∧ Mapped st.data.dmem (addrOf globalPanicCountLabel) 8 := by
  obtain ⟨σ', lines', hE⟩ := hE
  have hpnw : NoWrap (reg m .rdi) poolBytes := hA.pre.2.2.2.1
  have mapOf : ∀ {q : BitVec 64}, st.data.dmem.get? q = m.dmem.get? q ∧ ¬ RtMem σ T lines m.dmem q →
      (st.data.dmem.get? q).isSome := fun {q} ⟨e, hr⟩ ↦ by
    rw [e]
    cases h : m.dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [h]; rfl))) hr
    | some _ => rfl
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨x, -, -, t, hs⟩ := hI
    have hq : (P.waitCtx (reg m .rdi) m).Slot (rspOf m + 8#64 + BitVec.ofNat 64 P.L.gs + BitVec.ofNat 64 i) :=
      ⟨P.L.gs, by simp [PSite.waitCtx, PSite.slots], inRange_off0 hi (by decide)⟩
    rw [hs.slots _ hq]
    exact (hA.slots (fun _ ↦ 0) m.dmem _ (.inl hq)).1
  · refine mapOf (xpost_same hA hc hJ hE (.inl ⟨?_, ?_, ?_⟩))
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold InRange poolBytes
      bv_omega
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold InRange poolCounter
      bv_omega
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold Counts InRange poolEntry poolExited
      bv_omega
  · exact mapOf (xpost_same hA hc hJ hE (.inr (inRange_off0 hi (by decide))))


end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {P : PSite}

/-- **The release's start from the dispatch's result at the wait's end** (x86-64): for the view `md` of `drain`'s call (its registers
`PSite.At.entry`'s, the guard's word, the tested bytes `XVals`) and the dispatch's result at a state `st` (`ClaimRunIn.dispatch`'s
shape), `PSite.Out` holds at `st` and the bytes the release tests are the view's (`xpost_vals`). -/
theorem PSite.dispatch_out (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hcode : Placed code K0) {md : MachineData}
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p) (hpr : reg md P.L.pr = C.p)
    (hfr : reg md P.L.guard.fr = P.L.guard.val (C.p + BitVec.ofNat 64 poolDispatchLock))
    (hguard : WordAt md.dmem (slot C.F P.L.gs) P.L.guard.n (P.L.guard.word (C.p + BitVec.ofNat 64 poolDispatchLock)))
    (hvals : XVals C.p md.dmem)
    {job : Job} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {priv : BitVec 64 → Prop} {out : Int64}
    {J₀ I stop : MachineState → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    {Jb : BitVec 64 → Prop}
    (hA : DispatchAt rt Sd C.T C.tbs C.off job C.cell σ lines C.wp o md (P.waitCtx C.p md).Slot priv out J₀ I stop)
    (hc : Confined eff W R C.cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off job C.cell σ lines 0 md (P.waitCtx C.p md).Slot priv stop
      stk mem) Jb R W)
    {st : MachineState} (hpc : st.pc = Host.addrOf (K0 + P.ret + P.last))
    (hI : Quiet.Inv (P.waitCtx C.p md) (K0 + P.ret) P.waitTable st)
    (hE : ∃ σ' lines', DrainEnd Sd C.T job 0 eff (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off lines md
      { md with dmem := st.data.dmem } σ' lines') :
    P.Out K0 C.p C.F st ∧ XVals C.p st.data.dmem := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hgs := hX.gs
  have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ pool_notLow h hT hq
  have hsp : rspOf md + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eS : (slot C.F P.L.gs).toNat = C.F.toNat + P.L.gs := by
    have := hF.hi
    unfold slot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : P.L.gs < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + P.L.gs < 2 ^ 64 by omega)]
  have eP : (C.p + BitVec.ofNat 64 536).toNat = C.p.toNat + 536 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 536 < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.p.toNat + 536 < 2 ^ 64 by omega)]
  have inPool : ∀ q, InRange (C.p + BitVec.ofNat 64 536) 32 q → InRange C.p ProverAsm.Runtime.poolBytes q := fun q hq ↦ by
    rw [Open.inRange_iff (by rw [eP]; omega), eP] at hq
    rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega)]
    unfold ProverAsm.Runtime.poolBytes
    omega
  have hgnw : (addrOf globalPanicCountLabel).toNat + 8 ≤ 2 ^ 64 := h.pub.panicNw
  obtain ⟨hrsp', hregs, hdf', hsl⟩ := quiet_out (Quiet.Frag.of_placed hcode P.ret (P.last + 1)) hI hpc hX.waitLast hX.waitRegs
  have hpr' := hregs P.L.pr (by simp) fun e ↦ absurd (e ▸ hX.finP.1) (by simp [Open.callee])
  have hfr' := hregs P.L.guard.fr (by simp) fun e ↦ absurd (e ▸ hX.finF.1) (by simp [Open.callee])
  have e : C.p = reg md .rdi := hrdi.symm
  rw [e] at hA hJ hI
  obtain ⟨hmF, hmP, hmG⟩ := PSite.post_mapped (k := K0) hA hc hJ hI hE
  rw [hsp] at hmF
  rw [hrdi] at hmP
  refine ⟨{
    pc := hpc
    rsp := by show rspOf st.data = C.F; rw [hrsp']; exact hsp
    pr := hpr'.trans hpr
    fr := hfr'.trans hfr
    df := hdf'
    mem := {
    frameM := hmF
    frameNw := by show (slot C.F P.L.gs).toNat + 8 ≤ 2 ^ 64; rw [eS]; have := hF.hi; omega
    gpcM := hmG
    gpcNw := h.pub.panicNw
    poolM := hmP
    poolNw := by show (C.p + BitVec.ofNat 64 536).toNat + 32 ≤ 2 ^ 64; rw [eP]; omega
    apF := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) (by rw [eS]; have := hF.hi; omega) fun q hq hs ↦
      poolLow _ (inPool q hq) (slot_range_low hF (by omega) hs)
    apG := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) hgnw fun q hq hg ↦
      (h.pool hT).not_statics ⟨hT, .inl (inPool q hq)⟩ (.inr (.inr hg)) }
    guard := hguard.of_agree fun i hi ↦ by
      have hq : InRange (slot C.F P.L.gs) 8 (slot C.F P.L.gs + BitVec.ofNat 64 i) :=
        Nat.lt_of_lt_of_le (inRange_ofLt hi) P.L.guard_n
      exact hsl _ ⟨P.L.gs, by simp [PSite.waitCtx, PSite.slots], by show InRange (rspOf md + 8#64 + _) 8 _; rw [hsp]; exact hq⟩ }, ?_⟩
  have hv' : XVals (reg md .rdi) md.dmem := by rw [hrdi]; exact hvals
  have := xpost_vals hA hc hJ hE.choose_spec.choose_spec hv'
  rwa [hrdi] at this

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.quiet_out
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.view_guard
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.view_pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.vals
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.post_mapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.dispatch_out
