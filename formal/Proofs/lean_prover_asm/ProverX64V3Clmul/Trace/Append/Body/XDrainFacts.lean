module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainKeep

/-!
# The pool's contract's premises at `drain`'s entry in the `XOR` table's publication, in the `Pool`'s terms (x86-64)

`AtXDrainEntry.facts`: `XDrainFacts` holds of our state at `drain`'s entry.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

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
  obtain ⟨kL, kP⟩ := XDrainEntry.keep h hT r x w hsm
  have kK : ∀ q, (C.ghost m.dmem).Krd .xor q → ¬ InRange C.it 1 q → ¬ PoolMem C.p C.wp C.T m.dmem q →
      st.data.dmem.get? q = m.dmem.get? q := fun q hK hit hpm ↦
    (kL q hpm (hy.keepLow _ (hy.zKeep _ (ht.zKr _ hK)))).trans (r.rs.keep q ⟨hK, hit⟩).1
  have poolSt : ∀ {o k v : Nat}, o + k ≤ 640 → WordAt mW.dmem (C.p + BitVec.ofNat 64 o) k v →
      WordAt st.data.dmem (C.p + BitVec.ofNat 64 o) k v := fun ho hw ↦ hw.of_agree fun i hi ↦
    kP _ (xpool_off ho hi)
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


end

end


#guard_axioms AtXDrainEntry.facts

end ProverX64V3Clmul.Trace.Append.Body
