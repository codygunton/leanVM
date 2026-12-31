module

public import ProverX64V3Clmul.Execute.WalkMem.CalleesBare
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.WalkMem.CallHole

/-!
# The merge's calls on the `Mem` leave the hole alone (x86-64)

`MemGrowHoleSpec` (`WalkMem/CallHole.lean`) for the other three callees of `segments::run`'s merge: `MemLinkHoleSpec`,
`MemConflictHoleSpec`, `MemSpreadHoleSpec`. The last two write an `ExecError`'s 104 bytes; an error of `Mem::spread`
keeps the g-power table of the `Mem` it leaves.

`MemConflictBareHoleSpec`, `MemSpreadBareHoleSpec`: the last two with fewer stops where the program has no long names (`Bare`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (SpecOrAbort SpecOrFail)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (u32Arg errBytes NewErrAt)

@[expose] public section

/-- **`Mem::link`** (`MemLinkSpec`), the hole left alone; the cells' lists short enough to double their capacity. -/
def MemLinkHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb, SpecOrAbort (Kraken.label! memLinkLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rdi) hm x tb m ∧
      LinkPoolsOk σ m S (memRegions (reg m .rdi) hm x) tb ∧ ∀ k, (x.links k).length < 2 ^ 59)
    (fun m m' ↦ MemCallPost rt S σ (reg m .rdi) hm x tb (x.link (u32Arg m .rsi) (u32Arg m .rdx))
      (fun _ ↦ False) [] (fun _ _ ↦ True) m m' ∧ HoleKept m m')

/-- **`Mem::conflict`** (`MemConflictSpec`), the hole left alone. -/
def MemConflictHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), Shim.SpecOrAlloc (Kraken.label! memConflictLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m ∧
      u32Arg m .rdx < x.used)
    (fun m m' ↦ (∃ eb, MemCallPost rt S σ (reg m .rsi) hm x tb x (InRange (reg m .rdi) errBytes) eb
        (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧
          WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
          (∀ b ∈ eb, b ∉ hm'.blocks x) ∧
          ∀ w, WordAt m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w →
            WordAt m'.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w) m m') ∧ HoleKept m m')

/-- **`Mem::spread`** (`Spread.MemSpreadKeepSpec`), the hole left alone. -/
def MemSpreadHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrFail (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m ↦ (x.spread (u32Arg m .rdx) v).toOption = none)
    (fun m m' ↦ (match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) []
          (fun _ m' ↦ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, x'.g = x.g ∧
        MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) eb
          (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧
            WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
            ∀ b ∈ eb, b ∉ hm'.blocks x') m m') ∧ HoleKept m m')

/-- **`Mem::conflict`** (`MemConflictBareSpec`), the hole left alone. Only a program with long names or many lines may stop it at a capacity overflow (`Bare`). -/
def MemConflictBareHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrFail (Kraken.label! memConflictLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m ∧
      u32Arg m .rdx < x.used)
    (fun m ↦ ¬ Bare m.dmem (reg m .rsi))
    (fun m m' ↦ (∃ eb, MemCallPost rt S σ (reg m .rsi) hm x tb x (InRange (reg m .rdi) errBytes) eb
        (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧
          WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
          (∀ b ∈ eb, b ∉ hm'.blocks x) ∧
          ∀ w, WordAt m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w →
            WordAt m'.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w) m m') ∧ HoleKept m m')

/-- **`Mem::spread`** (`Spread.MemSpreadKeepSpec`), the hole left alone. Only a program with long names or many lines may stop it at a capacity overflow. -/
def MemSpreadBareHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrFail (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m ↦ (x.spread (u32Arg m .rdx) v).toOption = none ∧ ¬ Bare m.dmem (reg m .rsi))
    (fun m m' ↦ (match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) []
          (fun _ m' ↦ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, x'.g = x.g ∧
        MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) eb
          (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧
            WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
            ∀ b ∈ eb, b ∉ hm'.blocks x') m m') ∧ HoleKept m m')

end

public section

variable [Host] {rt : Runtime} {S : Nat}

theorem MemConflictBareHoleSpec.wide (h : MemConflictBareHoleSpec rt S) : MemConflictHoleSpec rt S :=
  fun σ hm x tb v m h1 ↦ (h σ hm x tb v m h1).mono fun _ h ↦ h.imp_right (·.atAlloc)

theorem MemSpreadBareHoleSpec.wide (h : MemSpreadBareHoleSpec rt S) : MemSpreadHoleSpec rt S :=
  fun σ hm x tb v m h1 ↦ (h σ hm x tb v m h1).mono fun _ h ↦ h.imp_right (·.imp And.left)

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.MemConflictBareHoleSpec.wide
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.MemSpreadBareHoleSpec.wide
