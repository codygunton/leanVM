module

public import ProverX64V3Clmul.Trace.Append.Body.XRelJoin
public import ProverX64V3Clmul.Trace.Append.Body.XPoolEnd
public import ProverX64V3Clmul.Trace.Append.Body.XPoolDrop

/-!
# The pooled `XOR` publication, from its opening to its frees' end `.LBB507_105` (x86-64)

`xor_drop`: from the opening `o` (`AtXOpen`), for the caller's lock state (`XHead`, `XOpenSt`), `xor_release'` reaches
`.LBB507_95` with the release's writes and the pool contract's `DrainEnd` of the view to `out`'s memory; there `XHead.poolDrop`
(the fix-up, then `dst`'s and the tasks' frees under `free`'s contract `hfree`) reaches `.LBB507_105`. The runtime's state of the
frees is `DrainEnd`'s `σ2`. One witness chain: the window and the wake of `AtXOpen.winW` for the same `r`, `x`, the view
`xview` of the same `o`, the `DrainEnd` the one `xor_release'` keeps. `PoolWay` at `σ2` is not claimed.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The pooled frees' end** (`XHead.poolDrop`'s result) from a state `s95` at `.LBB507_95`, `DrainEnd`'s runtime `σ2`. -/
def XPoolDropped [Host] (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (hv hc : VecHdr) (dp : BitVec 64) (cp : Nat → BitVec 64)
    (σ2 : RtState) (s95 stD : MachineState) : Prop :=
  ∃ (stE : MachineState) (σ1 : RtState) (d1 : DataMem) (σF : RtState),
      XJEnd (K0 + b119Offset) C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
        (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) s95.data.dmem (C.Q .xor).pp stE ∧
      ((chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
        (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≠ 0 ∧
          XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)))) ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      stD.pc = Host.addrOf (K0 + b129Offset) ∧ reg stD.data .rsp = C.F ∧ stD.data.df = false ∧ reg stD.data .rbx = C.sf ∧
      reg stD.data .r14 = (C.Q .xor).pp ∧ RtAt rt σF stD.data.dmem ∧
      ∀ q, XTab C hc cp q → stD.data.dmem.get? q = stE.data.dmem.get? q

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled `XOR` publication from its opening `o` to its frees' end** (`.LBB507_105`), for the caller's lock state. -/
theorem xor_drop {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ (s95 : MachineState) (σ2 : RtState), XPoolDropped K0 rt S C hv hc dp cp σ2 s95 s) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  obtain ⟨w, wk⟩ := AtXOpen.winW (Sw := Sw) h ho r x
  have hv := AtXOpen.viewEntry (Sw := Sw) h ho
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hrsp, hrdi, -, -, -, -⟩ := hv
  have hmem := xview_mem (C := C) (Sd := Sd) K0 o.data
  have hk : Kept (xmW C o.data).dmem (xview K0 C Sd o.data).dmem := fun q hq ↦ by rw [hmem]; exact Open.put_kept hq
  have hsm : SameOutside (xmW C o.data).dmem (xview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [hmem]; exact Open.put_off hq
  refine (xor_release' hd h hcode hpT h56 hbud ho r x).bind fun s95 ⟨hpc, _, _, hR, _, _, σ2, _, hE⟩ ↦ ?_
  exact (XHead.poolDrop hcode h hT hfree r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hR hpc).mono
    fun s hs ↦ ⟨s95, σ2, hs⟩

end

end

#guard_axioms xor_drop

end ProverX64V3Clmul.Trace.Append.Body
