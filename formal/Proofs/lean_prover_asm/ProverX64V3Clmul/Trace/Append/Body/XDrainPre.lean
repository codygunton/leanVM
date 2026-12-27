module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# What the pool's contract asks of `drain`'s call in the `XOR` table's publication (x86-64)

At `drain`'s entry (`AtXDrainEntry`), the pool's contract's sequential view of the call, our state gives the contract's premises
on the view: `XDrainFacts` (`drain`'s stack and its alignment, `TOPOLOGY`, the job's words in the `Pool` at `C.p`, the counter,
`entry` and `exited` `0`, `WORKER_ID` `0`, the vtable's `call` slot, RDI the pool, the direction flag), and from them `DrainPre`
(`AtXDrainEntry.drainPre`). The job is `xorJob C`. `DrainPre` and `JobAt` are built by generic lemmas (`drainPre_of`, `jobAt_of`),
so no concrete label or table term is unfolded.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- The `XOR` table's job: the environment `F + 96`, the vtable `Tbl.vt .xor`, its tasks. -/
abbrev xorJob [Kraken.Labels] (C : CallG) : Job :=
  appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) ((C.Q .xor).idx (C.Q .xor).P 0)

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


/-! ## Generic forms -/

/-- `JobAt` of an `append` job from its words and its vtable's `call` slot. -/
theorem jobAt_of [Kraken.Labels] {k : RowKind} {data vt p : BitVec 64} {n : Nat} {d : DataMem} (h0 : data ≠ 0)
    (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat) (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n)
    (hs : WordAt d (vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! k.trampoline).toBitVec.toNat)
    (hnw : NoWrap vt (vtableCall + 8)) : JobAt p (appendJob k data vt n) d :=
  ⟨h0, hd, hv, hn, hs, hnw⟩

/-- `DrainPre` from its parts, the pool `p` in RDI. -/
theorem drainPre_of [Kraken.Labels] {S T : Nat} {job : Job} {cell : BitVec 64} {c w0 : Nat} {m : MachineData} {p : BitVec 64}
    (hp : reg m .rdi = p) (hst : StackOk m (S + drainFrame)) (hal : (rspOf m).toNat % 16 = 8) (htopo : TopologyAt T m.dmem)
    (hnw : NoWrap p poolBytes) (hctr : WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 c) (hjob : JobAt p job m.dmem)
    (hcell : WordAt m.dmem cell 8 w0) (hw : w0 < T) (hdf : m.df = false) : DrainPre S T job cell c w0 m := by
  subst hp
  exact ⟨hst, hal, htopo, hnw, hctr, hjob, hcell, hw, hdf⟩

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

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


/-- **The contract's premises at `drain`'s entry, in the `Pool`'s terms**: `drain`'s stack and its alignment, `TOPOLOGY`, the
`Pool` not wrapping around, its counter `0`, the job's words, `entry` and `exited` `0`, `WORKER_ID` `0`, the vtable's `call` slot
and its place, RDI the pool, the direction flag clear. -/
structure XDrainFacts (Sd : Nat) (C : CallG) (n : Nat) (md : MachineData) : Prop where
  stack : StackOk md (Sd + drainFrame)
  align : (rspOf md).toNat % 16 = 8
  topo : TopologyAt C.T md.dmem
  noWrap : NoWrap C.p ProverAsm.Runtime.poolBytes
  counter : WordAt md.dmem (C.p + BitVec.ofNat 64 poolCounter) 8 0
  data : WordAt md.dmem (C.p + BitVec.ofNat 64 poolJob) 8 (slot C.F 96).toNat
  vtable : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 8)) 8 (Tbl.vt .xor).toNat
  tasks : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  entry : WordAt md.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt md.dmem (C.p + BitVec.ofNat 64 poolExited) 8 0
  cell : WordAt md.dmem C.cell 8 0
  slot : WordAt md.dmem (Tbl.vt .xor + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! (Tbl.kind .xor).trampoline).toBitVec.toNat
  vtNw : NoWrap (Tbl.vt .xor) (vtableCall + 8)
  rdi : reg md .rdi = C.p
  df : md.df = false
  data0 : slot C.F 96 ≠ 0
  two : 2 ≤ C.T

/-- **The contract's premises at `drain`'s entry hold of our state.** -/
theorem AtXDrainEntry.facts {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) : XDrainFacts Sd C ((C.Q .xor).idx (C.Q .xor).P 0) st.data := by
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
  exact ⟨hst, by rw [hrsp, hfb]; omega, htopo, (PoolAt.bytes hpa).2, poolSt (by decide) x.counter, poolSt (by decide) x.data,
    poolSt (by decide) x.vtable, poolSt (by decide) x.tasks, poolSt (by decide) x.entry, poolSt (by decide) x.exited, hcell,
    hvt, h.vtNw .xor, hrdi, hdf, hd0, hT⟩

/-- **`DrainPre` at `drain`'s entry**, for the `XOR` table's job and `WORKER_ID` `0`, and `entry`, `exited` `0` at RDI. -/
theorem XDrainFacts.drainPre {n : Nat} {md : MachineData} (f : XDrainFacts Sd C n md) :
    DrainPre Sd C.T (appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) n) C.cell 0 0 md ∧
      WordAt md.dmem (reg md .rdi + BitVec.ofNat 64 poolEntry) 8 0 ∧
      WordAt md.dmem (reg md .rdi + BitVec.ofNat 64 poolExited) 8 0 := by
  rw [f.rdi]
  exact ⟨drainPre_of f.rdi f.stack f.align f.topo f.noWrap f.counter
    (jobAt_of f.data0 f.data f.vtable f.tasks f.slot f.vtNw) f.cell (by have := f.two; omega) f.df, f.entry, f.exited⟩

end

end

#guard_axioms AtXDrainEntry.facts
#guard_axioms XDrainFacts.drainPre

end ProverX64V3Clmul.Trace.Append.Body
