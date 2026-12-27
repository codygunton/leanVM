module

public import ProverX64V3Clmul.Trace.Append.Body.XWake
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWake
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# `drain`'s call in the `XOR` table's publication, and what the pool's contract asks there (x86-64)

`append_xcall`: from `drain`'s call (`AtXDrain`, `.LBB507_50`, block 56), `RowSet::append` puts the pool `C.p` in RDI and
`IN_TASK`'s address (the frame's word at `F + 8`) in RBX, and calls `parallel::drain`: at its entry (`AtXDrainEntry`) RSP is
`F - 8`, the return address (block 57) at RSP, memory changed only there.

THE POOL'S CONTRACT IS NOT ENTERED HERE. `DrainSpecMachine`'s conclusion starts at `o`, the instruction that opens the dispatch
(`QuietOpen.shut` and `opens`: the store of `0` to `Pool::entry`), which is `movq $0, 256(%r13)`, directive 8 of block 54, inside
the window (`append_xwin`). The machine at `drain`'s entry is the contract's SEQUENTIAL VIEW `m` of the call, not its entry.
`AtXDrainEntry.drainPre`, `.entry0` and `.exited0` prove the contract's premises on that view that our state gives: `DrainPre`
(the stack, its alignment, `TOPOLOGY`, the `Pool`, the counter `0`, the job's words and the vtable's `call` slot, `WORKER_ID` `0`,
the direction flag) and `Pool::entry`, `Pool::exited` `0`. The other premises (`QuietOpen` from `o`, `QuietWait`, and the claims'
safety, `ClaimRunIn` of the `XOR` trampoline) are not proved.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `drain`'s call (block 56) and its return (block 57). -/
def xcallSeg : List Directive := b56 ++ b57

theorem xcallSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xcallSeg (K + b56Offset) :=
  Placed.infix hp (isInfixAt_append_of' b56_in_code b56_next b57_in_code)
    (append_ne_nil (ne_nil_of_length b56_length (by decide)))

/-- The return of `drain` is block 57's first directive. -/
theorem xret_eq : b56Offset + 5 = b57Offset := rfl

/-- The call's start: region 0 the frame (RSP its `8`). -/
def xcallS : SState := initRo [] [176] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

-- `drain`'s call.
sym_walk wXCall := run xcallSeg (jumpTable xcallSeg) [] 0 xcallS

@[expose] public section

section
variable [Host]

/-- **At `drain`'s entry** (the pool's contract's sequential view of the call): the state at the lock (`XHead` at `mL`), the
window (`XWin` to `mW`), the workers woken (`XWoken` to `md0`, the machine at the call), and from `md0` only the return slot
at `F - 8` written; RSP `F - 8`, the return address block 57, RDI the pool, R13 the pool, RBP `0`, the direction flag clear. -/
def AtXDrainEntry (K0 : Nat) (rt : Runtime) (S Sw : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL mW md0 : MachineData, st.pc = Kraken.label! drainLabel ∧
    retOf st.data = Host.addrOf (K0 + b57Offset) ∧ 2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧
    XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧ XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW ∧
    XWoken C Sw mW md0 ∧ Kept md0.dmem st.data.dmem ∧ SameOutside md0.dmem st.data.dmem (InRange (C.F - 8#64) 8) ∧
    rspOf st.data = C.F - 8#64 ∧ reg st.data .rdi = C.p ∧ reg st.data .r13 = C.p ∧ reg st.data .rbp = 0 ∧
    st.data.df = false

end

end

public section

/-! ## Arithmetic -/

private theorem lockIn' {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolDispatchLock) 4 q) :
    InRange p ProverAsm.Runtime.poolBytes q := by
  unfold InRange poolDispatchLock ProverAsm.Runtime.poolBytes at *; bv_omega

private theorem slot8_frame {F q : BitVec 64} (h : InRange (F - 8#64) 8 q) : InRange (F - 8#64) 176 q := by
  unfold InRange at *; omega

private theorem pool_off {p : BitVec 64} {o k i : Nat} (ho : o + k ≤ 640) (hi : i < k) :
    InRange p ProverAsm.Runtime.poolBytes (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange ProverAsm.Runtime.poolBytes; bv_omega

private theorem xstack_low {S n i : Nat} {F : BitVec 64} (hlo : S + 8 ≤ F.toNat) (hhi : F.toNat + 176 ≤ 2 ^ 64)
    (hn : n ≤ S) (hi : i < n + 8) : low F S (F - 8#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
  unfold low InRange; bv_omega

private theorem slot96_ne {F : BitVec 64} (hhi : F.toNat + 176 ≤ 2 ^ 64) : slot F 96 ≠ 0 := fun e ↦ by
  have := congrArg BitVec.toNat e
  unfold slot at this
  bv_omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-! ## The call -/

/-- **`drain`'s call in `RowSet::append`'s `XOR` publication** (x86-64): from `AtXDrain`, the pinned code, placed at `K0`, reaches
`drain`'s entry (`AtXDrainEntry`). -/
theorem append_xcall {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrain K0 rt S Sw C m st) : Eventually (step1 Host.exe) (AtXDrainEntry K0 rt S Sw C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, hpc, hn, hT, r, x, w⟩ := hs
  have hp : Placed xcallSeg (K0 + b56Offset) := xcallSeg_placed hcode
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hfm : Mapped st.data.dmem (C.F - 8#64) 176 := fun i hi ↦
    w.woken.1 _ (x.kept _ (r.rs.lowOk _ (frame_low hF hi)).1)
  let env : Env :=
    Env.ofMachine st.data [(C.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (K0 + b56Offset + 5)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (C.F - 8#64, 176) := rfl
  have hm0 : Match env xcallS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
    rw [w.rsp, fb_add8]
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      keepsOff 0 176 [(0, 8)] S'.mem = true → S'.reg .rsp = some (.ptr 0 0) → S'.reg .rdi = some (.reg .r13) →
      S'.reg .r13 = some (.reg .r13) → S'.reg .rbp = some (.reg .rbp) →
      Kept st.data.dmem d.dmem ∧ SameOutside st.data.dmem d.dmem (InRange (C.F - 8#64) 8) ∧ rspOf d = C.F - 8#64 ∧
        reg d .rdi = C.p ∧ reg d .r13 = C.p ∧ reg d .rbp = 0 ∧ d.df = false := by
    intro S' d hm hwi hko hsp hdi h13 hbp
    refine ⟨hm.kept_ro hwf.toWFRo, fun q hq ↦ frame_same hm hwf.toWFRo hb0 (rs := []) hwi (P := fun i ↦ i < 8)
      (fun i hi hP ↦ keepsOff_none hko hi fun ab hab hab' ↦ hP (by
        rw [List.mem_singleton] at hab
        subst hab
        exact hab'.2)) (fun hin hP ↦ hq (by unfold InRange; exact hP)) fun _ hr ↦ absurd hr List.not_mem_nil,
      (hm.regs .rsp _ hsp).trans (add_ofInt_zero _), (hm.regs .rdi _ hdi).trans w.r13, (hm.regs .r13 _ h13).trans w.r13,
      (hm.regs .rbp _ hbp).trans w.rbp, hm.df.trans w.df⟩
  refine walk_then hp wXCall hwf.toWFRo ⟨rfl, trivial⟩ (hpc.trans (by rw [Nat.add_zero])) hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc', hret⟩
  obtain ⟨hk, hsm, hrsp, hrdi, h13, hbp, hdf⟩ :=
    post hm' (by decide) (by decide) rfl rfl rfl rfl
  exact .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, st.data, hpc',
    hret.trans (by rw [Nat.add_assoc K0 b56Offset 5, xret_eq]), hn, hT, r, x, w, hk, hsm, hrsp, hrdi, h13, hbp, hdf⟩

/-! ## The contract's premises on the view -/

/-- **What memory keeps from the lock to `drain`'s entry**, off the pool's memory and the frame's stack (`low`): the lock's machine's
bytes; and a byte of the `Pool` is the window's. -/
private theorem keepFacts {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {dS dT dJ d2 : DataMem}
    {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {mL mW md0 : MachineData} (hT : 2 ≤ C.T)
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hsm : SameOutside md0.dmem st.data.dmem (InRange (C.F - 8#64) 8)) :
    (∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q → st.data.dmem.get? q = mL.dmem.get? q) ∧
      (∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → st.data.dmem.get? q = mW.dmem.get? q) := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hpa := PP.pool
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have lockIn : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → InRange C.p ProverAsm.Runtime.poolBytes q :=
    fun _ hq ↦ lockIn' hq
  -- The workers' array at the window is the entry's.
  have arrOff : ∀ q, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun q h1 h2 ↦ by
    have hA := PP.workers
    have n1 := (PoolAt.bytes hpa).2
    have n2 := (PoolAt.array hpa).2
    unfold NoWrap at n1 n2
    rw [Sym.inRange_iff n2] at h1
    rw [Sym.inRange_iff n1] at h2
    unfold Apart at hA
    omega
  have hArr : ∀ q, InRange C.wp (workerBytes * C.T) q → mW.dmem.get? q = m.dmem.get? q := fun q hq ↦
    (x.same q fun hw ↦ hw.elim (fun hl ↦ arrOff q hq (lockIn q hl)) fun hw ↦ hw.elim
      (fun hs ↦ poolLow q ⟨hT, .inr (.inl hq)⟩ (slot_range_low hF (by omega) hs)) fun hw ↦ arrOff q hq hw.pool.1).trans
      (r.poolMem h hT q ⟨hT, .inr (.inl hq)⟩)
  have hwk : WakeOk C.p C.wp C.T mW.dmem := PP.wakeOk.of_agree hArr
  have callOff : ∀ q, InRange (C.F - 8#64) 8 q → low C.F S q := fun q hq ↦
    low_of_frame hF (slot8_frame hq)
  -- From the window's machine: off the parker words and the futex wake's stack.
  have kW : ∀ q, ¬ Parkers C.wp C.T mW.dmem q → ¬ low C.F S q → st.data.dmem.get? q = mW.dmem.get? q := fun q hk hl ↦
    (hsm q fun hc ↦ hl (callOff q hc)).trans (w.woken.2 q fun hx ↦ hx.elim hk fun hst ↦ hl (wakeSt_low hF hP.sw hst))
  refine ⟨fun q hpm hl ↦ (kW q (fun ⟨i, hi, ho, hin⟩ ↦ hpm ?_) hl).trans
      (x.same q fun hw ↦ hw.elim (fun hl' ↦ hpm ⟨hT, .inl (lockIn q hl')⟩) fun hw ↦ hw.elim
        (fun hs ↦ hl (slot_range_low hF (by omega) hs)) fun hw ↦ hpm ⟨hT, .inl hw.pool.1⟩),
    fun q hq ↦ kW q (fun ⟨i, hi, ho, hin⟩ ↦ ?_) (poolLow q ⟨hT, .inl hq⟩)⟩
  · have ho0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho
    rw [parkerOf_congr hi hArr] at hin
    exact ⟨hT, .inr (.inr ⟨i, hi, ho0, hin⟩)⟩
  · have := ((hwk.parker i hi ho).2 (q - parkerOf mW.dmem C.wp i).toNat hin).1
    rw [addr_of_sub'] at this
    exact this hq

/-- **`DrainPre` at `drain`'s entry**, for the `XOR` table's job (`appendJob`, the environment `F + 96`, the vtable `Tbl.vt .xor`,
`n` tasks) and `WORKER_ID` `0`: the contract's first premise on its sequential view of the call holds of our state. -/
theorem AtXDrainEntry.drainPre {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) :
    DrainPre Sd C.T (appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) ((C.Q .xor).idx (C.Q .xor).P 0)) C.cell 0 0 st.data ∧
      WordAt st.data.dmem (reg st.data .rdi + BitVec.ofNat 64 poolEntry) 8 0 ∧
      WordAt st.data.dmem (reg st.data .rdi + BitVec.ofNat 64 poolExited) 8 0 := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, md0, -, -, hn, hT, r, x, w, hk, hsm, hrsp, hrdi, -, -, hdf⟩ := hs
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hpa := PP.pool
  have hy := (append_call_pre hP).thyp .xor
  have ht := (append_call_pre hP).rtab .xor
  have he := (append_call_pre hP).pub .xor
  obtain ⟨kL, kP⟩ := keepFacts h hT r x w hsm
  have kK : ∀ q, (C.ghost m.dmem).Krd .xor q → ¬ InRange C.it 1 q → ¬ PoolMem C.p C.wp C.T m.dmem q →
      st.data.dmem.get? q = m.dmem.get? q := fun q hK hit hpm ↦
    (kL q hpm (hy.keepLow _ (hy.zKeep _ (ht.zKr _ hK)))).trans (r.rs.keep q ⟨hK, hit⟩).1
  have poolSt : ∀ {o k v : Nat}, o + k ≤ 640 → WordAt mW.dmem (C.p + BitVec.ofNat 64 o) k v →
      WordAt st.data.dmem (C.p + BitVec.ofNat 64 o) k v := fun ho hw ↦ hw.of_agree fun i hi ↦
    kP _ (pool_off ho hi)
  have hFlo := hF.lo
  have hFhi := hF.hi
  have hsd := hP.sd
  have hal := hP.align
  have hfb := hF.fb
  -- `TOPOLOGY`: kept since the lock.
  have htopo : TopologyAt C.T st.data.dmem := TopologyAt.of_agree r.topo fun i hi ↦ by
    have hq : InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hK := he.pubK _ (.inl (.inl hq))
    exact kL _ (fun hpm ↦ (PP.statics _ hpm).1 (.inl hq)) (hy.keepLow _ (hy.zKeep _ (ht.zKr _ hK)))
  -- `WORKER_ID` and the vtable's `call` slot: the entry's.
  have hc0 : WordAt m.dmem C.cell 8 0 := E.ready.1.2.2.1
  have hcell : WordAt st.data.dmem C.cell 8 0 := hc0.of_agree fun i hi ↦ by
    have hq : InRange C.cell 8 (C.cell + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    refine kK _ (he.pubK _ (.inr (.inr hq))) (fun hit ↦ ?_) (PP.cellApart i hi)
    have e := eq_of_inRange_one hit
    exact h.pub.itCell (e ▸ hq)
  have hvt : WordAt st.data.dmem (Tbl.vt .xor + BitVec.ofNat 64 vtableCall) 8
      (Kraken.label! (Tbl.kind .xor).trampoline).toBitVec.toNat :=
    (h.vt .xor).of_agree fun i hi ↦ kK _ (he.vtK i hi) (he.vtIt i hi) (h.poolVt hT .xor i hi)
  -- The stack below `F - 8`: `low`, mapped since the lock.
  have hst : StackOk st.data (Sd + drainFrame) := by
    have hsd' : Sd + 128 ≤ S := hsd
    refine ⟨by rw [hrsp, hfb, show drainFrame = 128 from rfl]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩
    rw [hrsp]
    have hl : low C.F S (C.F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame) + BitVec.ofNat 64 i) :=
      xstack_low hFlo hFhi (by rw [show drainFrame = 128 from rfl]; omega) hi
    exact hk _ (w.woken.1 _ (x.kept _ (r.rs.lowOk _ hl).1))
  have hd0 : slot C.F 96 ≠ 0 := slot96_ne hFhi
  have hnw : NoWrap (reg st.data .rdi) ProverAsm.Runtime.poolBytes := by rw [hrdi]; exact (PoolAt.bytes hpa).2
  have hctr : WordAt st.data.dmem (reg st.data .rdi + BitVec.ofNat 64 poolCounter) 8 0 := by
    rw [hrdi]; exact poolSt (by decide) x.counter
  have hjob : JobAt (reg st.data .rdi)
      (appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) ((C.Q .xor).idx (C.Q .xor).P 0)) st.data.dmem := by
    rw [hrdi]
    exact ⟨hd0, poolSt (by decide) x.data, poolSt (by decide) x.vtable, poolSt (by decide) x.tasks, hvt, h.vtNw .xor⟩
  have he0 : WordAt st.data.dmem (reg st.data .rdi + BitVec.ofNat 64 poolEntry) 8 0 := by
    rw [hrdi]; exact poolSt (by decide) x.entry
  have hx0 : WordAt st.data.dmem (reg st.data .rdi + BitVec.ofNat 64 poolExited) 8 0 := by
    rw [hrdi]; exact poolSt (by decide) x.exited
  have hal' : (rspOf st.data).toNat % 16 = 8 := by rw [hrsp, hfb]; omega
  exact ⟨⟨hst, hal', htopo, hnw, hctr, hjob, hcell, by omega, hdf⟩, he0, hx0⟩

end

end

#guard_axioms append_xcall
#guard_axioms AtXDrainEntry.drainPre

end ProverX64V3Clmul.Trace.Append.Body
