module

public import ProverX64V3Clmul.Shim.ProgramNew.Contract

/-!
# `Program::new`'s return, with `TABLES`' history

`ProgramNewPost` states what is live and where at the return. It does not say how `TABLES` and the new blocks came to be, so a caller that holds other blocks cannot keep them
apart from `TABLES`' buffers. `ProgramNewPostTab` adds what `Program::new`'s run gives. `ProgramNewPostTab.post` drops it again.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Model.End
open ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)

@[expose] public section

variable [Kraken.Labels]

/-- **`TABLES` across a call**, its 56 bytes from `d` to `d'`: as they were, or not built (the `Once` word `3`) and now built (the word `0`). -/
def TabSince (d d' : DataMem) : Prop :=
  (∀ i < 56, d'.get? (tablesRegion.1 + BitVec.ofNat 64 i) = d.get? (tablesRegion.1 + BitVec.ofNat 64 i)) ∨
    WordAt d (tablesRegion.1 + 48#64) 4 3 ∧ WordAt d' (tablesRegion.1 + 48#64) 4 0

/-- **`ProgramNewPost`, with `TABLES`' history**:

* `TABLES`' 56 bytes are as they were if it was built at the call (`TabSince`);
* its buffers are its buffers at the call, or blocks not live then;
* the call handed out each newly live block: each byte was the runtime's or not data memory at the call;
* none of the blocks `nbl` that the result adds is a buffer of `TABLES`. -/
def ProgramNewPostTab (rt : Runtime) (S : Nat) (σ : RtState) (cbs : List UInt8) (prog : List Op)
    (cbl : List HeapBlock) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let cp := reg m .rsi
  let W := fun p ↦ InRange res 216 p ∨ InRange cp 128 p ∨ InRange tablesRegion.1 56 p
  (∃ σ', m'.df = false ∧ GPowTablesAt σ' m'.dmem ∧ TabSince m.dmem m'.dmem ∧
    (∀ b ∈ gPowBlocks m'.dmem, b ∈ gPowBlocks m.dmem ∨ b ∉ σ.live) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
    match programNewE prog with
    | .error _ =>
      RtPostRel rt S σ σ' (fun p ↦ W p ∨ InRegions cbl p) (InRegions cbl) m m' ∧
        (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions cbl p) ∧
        fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧ fieldOf m'.dmem res 1 = bytecodeShape ∧
        (∀ b ∈ cbl, b ∉ σ'.live) ∧ (∀ b ∈ σ.live, b ∉ cbl → b ∈ σ'.live) ∧ NewLiveIn σ σ' m'.dmem []
    | .ok stacked =>
      RtPostW rt S σ σ' W m m' ∧ fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧
        WordAt m'.dmem (tablesRegion.1 + 48#64) 4 0 ∧
        ∃ (bs : List UInt8) (nbl : List HeapBlock), bs.length = 216 ∧ BytesAt m'.dmem res bs ∧
          bs.take 124 = cbs.take 124 ∧ nbl = stackedBlocks bs (restrict m'.dmem (cbl ++ nbl)) ∧
          StackedAt (restrict m'.dmem (cbl ++ nbl)) bs stacked ∧ Owned σ m σ' nbl ∧ KeepsLive σ σ' ∧
          NewLiveIn σ σ' m'.dmem nbl ∧ ∀ b ∈ nbl, b ∉ gPowBlocks m'.dmem) ∧
    HoleKept m m'

end

public section

variable [Kraken.Labels]

/-- The return of `Contract.lean`. -/
theorem ProgramNewPostTab.post {rt : Runtime} {S : Nat} {σ : RtState} {cbs : List UInt8} {prog : List Op} {cbl : List HeapBlock} {m m' : MachineData}
    (h : ProgramNewPostTab rt S σ cbs prog cbl m m') : ProgramNewPost rt S σ cbs prog cbl m m' := by
  obtain ⟨⟨σ', hdf, htab, -, -, -, h⟩, hhk⟩ := h
  refine ⟨⟨σ', hdf, htab, ?_⟩, hhk⟩
  cases he : programNewE prog with
  | error e => rw [he] at h; exact h
  | ok s =>
    rw [he] at h
    obtain ⟨hp, hn, hw, bs, nbl, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
    exact ⟨hp, hn, hw, bs, nbl, h1, h2, h3, h4, h5, h6, h7, h8⟩

end

end ProverX64V3Clmul.Shim.ProgramNew
