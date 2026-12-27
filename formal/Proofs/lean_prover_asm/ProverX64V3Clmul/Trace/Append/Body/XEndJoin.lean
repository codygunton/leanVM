module

public import ProverX64V3Clmul.Trace.Append.Body.XRelJoin
public import ProverX64V3Clmul.Trace.Append.Body.XPoolEnd

/-!
# The pooled `XOR` publication, from its opening to the fix-up's end (x86-64)

`xor_end`: from the opening `o` (`AtXOpen`), for the caller's lock state (`XHead`, `XOpenSt`), the dispatch and the release
(`xor_release'`) reach `.LBB507_95` with the release's writes from the wait's `out` and the pool contract's `DrainEnd` of the view
to `out`'s memory; there `XHead.poolEnd` gives the job's rows done (`doneTo`, from `DrainEnd.run`'s tiling) and the fix-up's end
(`XJEnd`). One witness chain: the window and the wake are `AtXOpen.winW`'s of the same `r`, `x` (`xmW`, a function of `o`), the view
is `xview` of the same `o` (`AtXOpen.viewEntry`, `xview_mem`), the `DrainEnd` the one `xor_release'` keeps.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled `XOR` publication from its opening `o` to the fix-up's end**, for the caller's lock state: a state `s95` at
`.LBB507_95` whose job bytes are the view's with the tasks done in order, and from it the fix-up's end (`XJEnd`). -/
theorem xor_end {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ s95 : MachineState,
      (∀ q, (xLayout C hv dp cp).J .drow q →
        s95.data.dmem.get? q = (doneTo .drow (xLayout C hv dp cp) 0 (xLayout C hv dp cp).n 0 (xview K0 C Sd o.data).dmem).get? q) ∧
      XJEnd (K0 + b119Offset) C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
        (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) s95.data.dmem (C.Q .xor).pp s) o := by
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
  refine (xor_release' hd h hcode hpT h56 hbud ho r x).bind fun s95 ⟨hpc, _, _, hR, _, _, _, _, hE⟩ ↦ ?_
  have P := XHead.poolEnd hcode h hT r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hR hpc
  exact P.2.2.mono fun s hs ↦ ⟨s95, P.1, hs⟩

end

end

#guard_axioms xor_end

end ProverX64V3Clmul.Trace.Append.Body
