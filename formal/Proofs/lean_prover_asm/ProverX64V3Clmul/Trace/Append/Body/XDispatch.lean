module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainPre
public import ProverX64V3Clmul.Trace.Append.Body.XDrainFacts
public import ProverX64V3Clmul.Trace.Append.Body.XViewEntry
public import ProverX64V3Clmul.Trace.Append.Body.XViewJob
public import ProverX64V3Clmul.Trace.Append.Body.XReads
public import ProverX64V3Clmul.Trace.Append.Body.XHap
public import ProverX64V3Clmul.Trace.Append.Body.XStopsSlot
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverX64V3Clmul.Trace.Drow

/-!
# The `XOR` table's dispatch under the pool's contract, from its opening (x86-64)

The pool's contract `DrainSpecMachine` starts at `o`, the instruction that opens the dispatch: `movq $0, 256(%r13)`, directive 8
of block 54 (`AtXOpen`, reached by `append_xopen`). Its sequential view of `drain`'s call is `xview K0 C Sd o` (`Open.quietOpen_view`'s
view), a `drain` entry (`AtXOpen.viewEntry`). It is no state of a run: the opening's `QuietOpen` says what the real runs reach.

`xor_dispatch` applies the contract (`Opening.dispatchAt`, `ClaimRunIn.dispatch`) from `o`, for the caller's lock state (`XHead`,
`XOpenSt`: one runtime state `σ'` and one set of lines `C.lines` for the opening, the wake, `PoolWay`, `JobOk` and the end). All of
`Opening` is proved at the view: `PoolWay` (`XHead.wayView`), `SiteOn` (the wait's slots `F + 8` and `F + 24`: `xwait_slots`; no
`priv`), `QuietOpen` (`AtXOpen.quietOpen`), `QuietWait` (`xor_quiet`, its `hJ` by `Open.saved_of`, its site by `xwaitCtx_ok`), the
job's words, the counter, `entry` and `exited` (`AtXDrainEntry.facts`), the counter's room, `StopsOk` (`stopsOk_false`: the claims
have no stop). The claims' side is the `XOR` trampoline's: `ClaimRunIn` (`Drow.trampoline_in`), `Confined` (`XHead.confinedR`), the
claims apart (`XHead.hap`), `JobOk` and the invariant (`XHead.viewJob`).

The premises that remain, each named with its supplier:
- `hd : DrainSpecMachine …`: the pool's contract (the runtime's premise, as in `FinishCall`);
- `hcode : Placed code K0`, `hpT : Placed TraceRowsClosure0.code KT`: the two functions' placement in the linked image (as
  `FinishCall`'s `hp` and `hpC`);
- `h56 : 56 ≤ Sd`: the trampoline's stack within `drain`'s budget for a claim (as `FinishCall`'s `h56`);
- `hbud : rt.budget ≤ Sd + drainFrame`: the runtime's budget (`FinishCall`'s caller gives `rt.budget ≤ F.Sd`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

private theorem sub_ret {F q : BitVec 64} {S Sd : Nat} (_hlo : S + 8 ≤ F.toNat) (_hhi : F.toNat + 224 ≤ 2 ^ 64)
    (hsd : Sd + 128 ≤ S) (hq : InRange (F - 8#64 - BitVec.ofNat 64 (Sd + 128)) (Sd + 128 + 8) q) :
    InRange (F + BitVec.ofNat 64 216 - BitVec.ofNat 64 (S + 224)) (S + 224 + 8) q := by
  unfold InRange at *; bv_omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `XOR` table's `Opening` at the contract's view**, for the caller's lock state, with the job's `JobOk` and the claims'
invariant there (`XHead.viewJob`): what `ClaimRunIn.dispatch` and the release's `xpost_vals` take. -/
theorem xor_opening {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Opening rt S Sd C .xor (slot C.F 96) (xLayout C hv dp cp).n m σ' C.lines o (xview K0 C Sd o.data)
      (xwaitCtx C.p (xview K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + b57Offset + 19))
      (fun st ↦ ∃ r, Open.Pos ((xctx C Sd o.data).seen xfin (Host.addrOf (K0 + xcert.call + 1)) o.data) xfin code K0 xhead 60 r st)
      (Quiet.Inv (xwaitCtx C.p (xview K0 C Sd o.data)) (K0 + b57Offset) xwaitTable) (fun _ ↦ False) ∧
    (∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob .drow (slot C.F 96) (Tbl.vt .xor) (xLayout C hv dp cp).n) C.cell σ'
      C.lines 0 (xview K0 C Sd o.data) (xwaitCtx C.p (xview K0 C Sd o.data)).Slot (fun _ ↦ False) (fun _ ↦ False) stk mem)
      ((xLayout C hv dp cp).J .drow) (fun _ ↦ (xLayout C hv dp cp).Reads .drow)
      (appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n)) ∧
    ∀ c d, ClaimOf C.T (xLayout C hv dp cp).n c →
      (∀ q, (xLayout C hv dp cp).Reads .drow q ∨
        appendW .drow cp (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n c q →
          d.get? q = (xview K0 C Sd o.data).dmem.get? q) →
      (∀ q, (xLayout C hv dp cp).J .drow q → (d.get? q).isSome) → AppendInv .drow (xLayout C hv dp cp) d := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw : NoWrap C.p 640 := (PoolAt.bytes (h.pool hT).pool).2
  have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := hnw
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  obtain ⟨w, wk⟩ := AtXOpen.winW (Sw := Sw) h ho r x
  have hv := AtXOpen.viewEntry (Sw := Sw) h ho
  have f := hv.facts h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, hret, -, -, -, -, -, -, -, hrsp, hrdi, hr13, -, hdf, -⟩ := hv
  -- The view: `xmW` with the return address at `F - 8`.
  have hmem := xview_mem (C := C) (Sd := Sd) K0 o.data
  have hk : Kept (xmW C o.data).dmem (xview K0 C Sd o.data).dmem := fun q hq ↦ by rw [hmem]; exact Open.put_kept hq
  have hsm : SameOutside (xmW C o.data).dmem (xview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [hmem]; exact Open.put_off hq
  -- The wait's site at the view: its slots `F + 8` and `F + 24`, mapped, apart from `Pool::entry`.
  have hsp : rspOf (xview K0 C Sd o.data) + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eF : ∀ o' : Nat, o' + 8 ≤ 168 → (C.F + BitVec.ofNat 64 o').toNat = C.F.toNat + o' := fun o' ho' ↦ by
    have := hF.hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o' < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + o' < 2 ^ 64 by omega)]
  have hK : (xwaitCtx C.p (xview K0 C Sd o.data)).Ok := by
    refine xwaitCtx_ok hr13 hnw (fun o' ho' i hi ↦ ?_) (fun o' ho' ↦ ?_) (fun o' ho' ↦ ?_)
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      have hl : low C.F S (slot C.F o' + BitVec.ofNat 64 i) := slot_range_low hF h8 (inRange_ofLt hi)
      rw [hsp]
      exact hk _ (wk.woken.1 _ (w.kept _ (r.rs.lowOk _ hl).1))
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rw [hsp, eF o' h8]
      have := hF.hi
      omega
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rw [hsp]
      have ea : (C.p + BitVec.ofNat 64 poolEntry).toNat = C.p.toNat + 256 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show poolEntry % 2 ^ 64 = 256 from rfl,
          Nat.mod_eq_of_lt (show C.p.toNat + 256 < 2 ^ 64 by omega)]
      unfold Apart
      rw [ea, eF o' h8]
      by_contra hc
      have hb : max (C.p.toNat + 256) (C.F.toNat + o') < 2 ^ 64 := by
        have := hF.hi; omega
      have hq1 : InRange C.p ProverAsm.Runtime.poolBytes (BitVec.ofNat 64 (max (C.p.toNat + 256) (C.F.toNat + o'))) := by
        rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        unfold ProverAsm.Runtime.poolBytes
        omega
      have hq2 : InRange (slot C.F o') 8 (BitVec.ofNat 64 (max (C.p.toNat + 256) (C.F.toNat + o'))) := by
        have := hF.hi
        rw [Open.inRange_iff (by unfold slot; rw [eF o' h8]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        unfold slot
        rw [eF o' h8]
        omega
      exact poolLow _ hq1 (slot_range_low hF h8 hq2)
  have hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → (xwaitCtx C.p (xview K0 C Sd o.data)).Slot q :=
    fun q hq ↦ ⟨8, by simp, by show InRange (rspOf (xview K0 C Sd o.data) + 8#64 + _) 8 q; rw [hsp]; exact hq⟩
  -- The opening's `QuietOpen` and the wait's `QuietWait`, on one slot set.
  have hopen := AtXOpen.quietOpen hcode h ho xopenCtx_p xopenCtx_wp xopenCtx_F xopenCtx_T xopenCtx_N xopenCtx_thr xopenCtx_C
    xopenCtx_ini hbud hslot r x
  have hvr := Open.viewRegs_get (K := xctx C Sd o.data) (fin := xfin) o.data.regs
  have hal : (reg (xview K0 C Sd o.data) .rdi).toNat % 128 = 0 := by
    rw [hrdi]; exact (h.pool hT).align
  have hwait := xor_quiet (J := fun st ↦ ∃ r, Open.Pos ((xctx C Sd o.data).seen xfin (Host.addrOf (K0 + xcert.call + 1)) o.data)
      xfin code K0 xhead 60 r st) hcode (fun st₀ hj hpc h1 h2 ↦
    Open.saved_of (K := (xctx C Sd o.data).seen xfin (Host.addrOf (K0 + xcert.call + 1)) o.data) (fin := xfin) (f := code)
      (k := K0) (hd := xhead) (M := 60) hal hvr.1 hvr.2.1 st₀ hj hpc
      h1 (h2.trans (xopenCtx_p (C := C) (Sd := Sd) (cert := xcert) (thr := C.σ.thr) (o := o.data)).symm)) hK hret
  -- The counter's room: at most `2 ^ 58` tasks (the tasks' `Vec`), fewer than `2 ^ 61` workers.
  have hroom : CounterRoom C.T ((C.Q .xor).idx (C.Q .xor).P 0) 0 := by
    have h1 := r.frame.le
    have h2 := r.loop.cap
    have h3 : 24 * C.T < 2 ^ 64 := mul24_lt (by
      have := (PoolAt.array (h.pool hT).pool).2; unfold NoWrap workerBytes at this; omega)
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [Nat.max_def]
    split <;> omega
  have hsub : ∀ q, scratchRet (xview K0 C Sd o.data) (Sd + drainFrame) q → scratchRet m (S + 224) q := fun q hq ↦ by
    have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := hP.rsp
    unfold scratchRet at hq ⊢
    rw [hrsp] at hq
    rw [e2]
    exact sub_ret hF.lo hP.frameHi hP.sd hq
  have O : Opening rt S Sd C .xor (slot C.F 96) (xLayout C hv dp cp).n m σ' C.lines o (xview K0 C Sd o.data)
      (xwaitCtx C.p (xview K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + b57Offset + 19))
      (fun st ↦ ∃ r, Open.Pos ((xctx C Sd o.data).seen xfin (Host.addrOf (K0 + xcert.call + 1)) o.data) xfin code K0 xhead 60 r st)
      (Quiet.Inv (xwaitCtx C.p (xview K0 C Sd o.data)) (K0 + b57Offset) xwaitTable) (fun _ ↦ False) :=
    ⟨XHead.wayView h hT r w wk hk hsm, ⟨hrdi, f.stack, hsub, fun q hq ↦ hq.elim (xwait_slots hP hrsp) False.elim⟩, f.align,
      hdf, f.data0, f.data, f.vtable, f.tasks, f.counter, f.entry, f.exited, hroom, ⟨_, hopen⟩, hwait, stopsOk_false⟩
  exact ⟨O, XHead.viewJob h hT r w wk hk hsm hrsp O⟩

/-- **The `XOR` table's dispatch from its opening `o`**, under the pool's contract, for the caller's lock state: the site is at the
wait's end (`.LBB507_55`) in a state of the wait's invariant, the wait over, memory as `DrainEnd` says of the view (but for what the
pool's threads may write), the workers' entries as `Woken` says. -/
theorem xor_dispatch {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (K0 + b57Offset + 19) ∧
      Quiet.Inv (xwaitCtx C.p (xview K0 C Sd o.data)) (K0 + b57Offset) xwaitTable st ∧
      (∃ j, Waited (reg (xview K0 C Sd o.data) .rdi) j st.data.dmem) ∧
      (∃ σ'' lines', DrainEnd Sd C.T (xorJob C) 0
        (appendEff .drow cp (C.bytes .xor) (xLayout C hv dp cp).pos (xLayout C hv dp cp).len (xLayout C hv dp cp).n)
        (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines (xview K0 C Sd o.data)
        { xview K0 C Sd o.data with dmem := st.data.dmem } σ'' lines') ∧
      ProverAsm.Runtime.Woken C.T C.wp σ'.thr (xview K0 C Sd o.data).dmem st.data.dmem) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  have hP := h.toAppendCallPre
  obtain ⟨O, J1, J2⟩ := xor_opening h hcode hbud ho r x
  refine (ClaimRunIn.dispatch hd (O.dispatchAt h hT)
    (Drow.trampoline_in hpT rt h56 (xLayout C hv dp cp) (Parts.tpos_consecutive (C.Q .xor) (C.start .xor)) (Tbl.vt .xor) C.cell)
    (XHead.confinedR hP r) (XHead.hap hP r C.T) J1 J2).mono fun st hst ↦ ?_
  rcases hst with hst | hst
  · exact hst.elim
  · exact hst

end

end

#guard_axioms xor_opening
#guard_axioms xor_dispatch

end ProverX64V3Clmul.Trace.Append.Body
