module

public import ProverX64V3Clmul.DropGlue.Contract

/-!
# A drop glue in a run `ρ` (x86-64)

`GlueSpecE`: the contract of a drop glue (`GlueSpecH`) for a call in a run `ρ : RunCfg`, with the bytes that it takes (`GlueIn`): its stack, the value, the
blocks that it gives back. The program's own run gives `GlueSpecH` (`GlueSpecE.seq`).
-/

namespace ProverX64V3Clmul.DropGlue

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End
open NativeRustcX64.Sym.Cfg (SpecR)
open ProverX64V3Clmul.Shim.Drop (Blk Fr Perm)

@[expose] public section

/-- **The bytes that a drop glue takes of its run**, with `S` bytes of stack: nothing that it may write is frozen. -/
structure GlueIn [Kraken.Labels] (ρ : RunCfg) (S : Nat) (σ : RtState) (objs bl : List Blk) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  obj : ∀ o ∈ objs, ∀ d q, InRange o.1 o.2 q → ρ.Rd d q ∧ ρ.Wr d q
  thaw : Thaw ρ σ S m (InBlocks bl)

/-- **The contract of a drop glue in the run `ρ`** (`GlueSpecH`). -/
def GlueSpecE [Host] (ρ : RunCfg) (entry : Label) (size : Nat) (ok : DataMem → BitVec 64 → Prop)
    (free : DataMem → BitVec 64 → List (BitVec 64)) (reads : DataMem → BitVec 64 → List HeapBlock) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, SpecR ρ.tr (Kraken.label! entry)
    (fun m ↦ (ok m.dmem (reg m .rdi) ∧
      GluePre rt S σ [(reg m .rdi, size)] (free m.dmem (reg m .rdi)) (reads m.dmem (reg m .rdi)) bl m) ∧ GlueIn ρ S σ [(reg m .rdi, size)] bl m)
    (fun m m' ↦ GluePost rt S σ bl m m' ∧ HoleKept m m')

end

public section

/-- The bytes, as a drop's frame `F` splits the stack. -/
theorem GlueIn.perm [Kraken.Labels] {ρ : RunCfg} {S S' : Nat} {σ : RtState} {objs bl : List Blk} {m : MachineData} (h : GlueIn ρ S σ objs bl m) (F : Fr)
    (hS : S' + F.P + 8 = S) : Perm ρ F S' σ objs bl m := by
  subst hS
  exact ⟨h.stk, h.obj, h.thaw⟩

variable [Host] {entry : Label} {size : Nat} {ok : DataMem → BitVec 64 → Prop} {free : DataMem → BitVec 64 → List (BitVec 64)}
  {reads : DataMem → BitVec 64 → List HeapBlock} {rt : Runtime} {S : Nat}

theorem GlueSpecE.seq (h : GlueSpecE (seqCfg rt) entry size ok free reads rt S) : GlueSpecH entry size ok free reads rt S :=
  fun σ bl m hm ↦ h σ bl m ⟨hm, fun _ _ ↦ trivial, fun _ _ _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ _ h ↦ h⟩

end

end ProverX64V3Clmul.DropGlue
