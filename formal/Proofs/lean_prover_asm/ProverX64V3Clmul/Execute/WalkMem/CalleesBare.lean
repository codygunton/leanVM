module

public import ProverX64V3Clmul.Execute.WalkMem.BareKit
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Runtime.FailStop
import ProverAsm.Heavy

/-!
# The error's calls on a program whose functions and lines have few bytes (x86-64)

`ExecError::new` puts a name of the program into the error's text, so a long name may give a capacity overflow. `ExecErrorNewBareSpec`, `MemConflictBareSpec`: only a program
with long names or many lines may stop the call there; each other stop is a failed allocation.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Runtime (SpecOrFail)
open ProverX64V3Clmul.Execute.SegWalk (u32Arg errBytes NewErrAt ErrNewPre ErrNewPost execErrorNewLabel)

@[expose] public section

/-- **`ExecError::new`** (`ExecErrorNewAllocSpec`): only a program at RSI with long names or many lines may stop it at a capacity overflow. -/
def ExecErrorNewBareSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrFail (Kraken.label! execErrorNewLabel) (ErrNewPre rt S σ) (fun m ↦ ¬ SitesShort m.dmem (reg m .rsi))
    (fun m m' ↦ ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m')

/-- **`Mem::conflict`** (`MemConflictSpec`): only a program with long names or many lines may stop it at a capacity overflow. -/
def MemConflictBareSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrFail (Kraken.label! memConflictLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m ∧
      u32Arg m .rdx < x.used)
    (fun m ↦ ¬ Bare m.dmem (reg m .rsi))
    (fun m m' ↦ let out := reg m .rdi
      ∃ eb, MemCallPost rt S σ (reg m .rsi) hm x tb x (InRange out errBytes) eb
        (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem out f pc eb ∧
          WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
          (∀ b ∈ eb, b ∉ hm'.blocks x) ∧
          ∀ w, WordAt m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w →
            WordAt m'.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w) m m')

end

/-- **`MemConflictSpec`** from the stronger contract. -/
public theorem MemConflictBareSpec.wide [Host] {rt : Runtime} {S : Nat} (h : MemConflictBareSpec rt S) : MemConflictSpec rt S :=
  fun σ hm x tb v m hp ↦ (h σ hm x tb v m hp).mono fun _ h ↦ h.imp_right (·.atAlloc)

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.MemConflictBareSpec.wide
