module

public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `grow_one` under a run (x86-64), the `RawVecInner` in a live block

`GrowOneL`: `grow_one`'s contract as `GrowOneE`, but the 16 bytes of the `RawVecInner` may be in a live block of the runtime (`HdrAcc`), as a `Vec` in a table's
bucket is. `GrowOneL.toE`: it gives `GrowOneE`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- **A byte that the run `E` may read and write**: in each memory, or in a block that is live in `σ` and not in `olds`. -/
def HdrAcc (E : RunCfg) (σ : RtState) (olds : List Region) (q : BitVec 64) : Prop :=
  (∀ d, E.Rd d q ∧ E.Wr d q) ∨ ∃ b ∈ σ.live, b ∉ olds ∧ InRange b.1 b.2 q

/-- **What `grow_one` on the `RawVecInner` `h` of elements of `size` bytes takes** beside its block, which is live: its stack, the 16 bytes at RDI, nothing frozen in
what it may write. -/
structure GrowInL [Kraken.Labels] (E : RunCfg) (σ : RtState) (S size : Nat) (h : VecHdr) (m : MachineData) : Prop where
  stk : E.OnStk S m
  hdr : ∀ q, InRange (reg m .rdi) 16 q → HdrAcc E σ (h.block size) q
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 16 q ∨ InRegions (h.block size) q
  /-- The new layout is valid, if the run needs it: then a failed allocation is the only stop. -/
  fit : AnyStop E ∨ ProverX64V3Clmul.Runtime.GrowFits size h

/-- **The contract of `grow_one`'s copy `sym` under the run `E`** (`GrowOneSpecFor`, `GrowInL`). -/
def GrowOneL [Host] (E : RunCfg) (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, E.SpecStop (Kraken.label! sym) (fun m ↦ GrowOnePreFor size rt S σ h m ∧ GrowInL E σ S size h m) (GrowOnePostFor size align rt S σ h)

end

public section

theorem GrowIn.toL [Kraken.Labels] {E : RunCfg} {σ : RtState} {S size : Nat} {h : VecHdr} {m : MachineData} (H : GrowIn E σ S size h m) :
    GrowInL E σ S size h m := ⟨H.stk, fun q hq ↦ .inl fun d ↦ H.hdr d q hq, H.thaw, H.fit⟩

theorem GrowOneL.toE [Host] {E : RunCfg} {sym : Label} {size align : Nat} {rt : Runtime} {S : Nat} (H : GrowOneL E sym size align rt S) :
    GrowOneE E sym size align rt S := fun σ h m hm ↦ H σ h m ⟨hm.1, hm.2.toL⟩

end

end ProverX64V3Clmul.Execute.SegWalk
