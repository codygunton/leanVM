module

public import ProverX64V3Clmul.Execute.ExecOnce.CallReady
public import ProverAsm.Runtime.SharedRt

/-!
# The real runtime at 1229, from the shared one (x86-64)

`rtOpen_call`: at the call, the runtime that owns the shared memory opens to the real one (`RtOpen`), with the shared
state `Sh.At` and where its memory lies. It holds for each `Sh` whose memory has `TABLE` in it (`hT`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

public section

theorem rtOpen_call [Host] {rt : Runtime} {Sh : Shared} {n : Nat} {σ' : RtState} {d : MachineData}
    (h : RtPre (sharedRt rt Sh (fun _ ↦ False) (fun _ ↦ True)) n σ' d)
    (hT : ∀ r H, Sh.At r d.dmem H → ∃ tbl, DlogTableAt r d.dmem tbl ∧ ∀ q, TableMem tbl q → H q) :
    ∃ (r : RtState) (H : BitVec 64 → Prop) (tbl : Option GPowHdr), RtOpen rt n σ' r tbl d ∧ Sh.At r d.dmem H ∧
      (∀ q, H q → ¬ scratchRet d n q ∧ σ'.own q) ∧ σ' = view r H fun _ ↦ False := by
  obtain ⟨r, H, rfl, h1, h2, -, h3⟩ := rtPre_unview h
  obtain ⟨tbl, h4, h5⟩ := hT r H h2
  have hH : ∀ q, H q → ¬ scratchRet d n q ∧ (view r H fun _ ↦ False).own q := fun q hq ↦
    ⟨h3 q (.inl (.inl hq)), .inr (.inl (.inl hq))⟩
  exact ⟨r, H, tbl, ⟨realRt_view, h1, h4, fun q hq hx ↦ hq (hH q (h5 q hx)).2, fun q hq ↦ (hH q (h5 q hq)).1⟩, h2, hH, rfl⟩

#guard_axioms rtOpen_call

end

end ProverX64V3Clmul.Execute.ExecOnce
