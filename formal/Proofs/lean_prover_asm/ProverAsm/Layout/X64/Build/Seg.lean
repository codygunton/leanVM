module

public import ProverAsm.Layout.X64.Build.End

/-!
# A segment of the build fragment

`Seg`: from a cut with facts to a cut with facts, or a stop, the outer memory from D4 on (`OutE`); `SegF`: the same
with S4's outer memory (`OutF`), for the segments before S6 gives back the blocks of `a.taken`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64

@[expose] public section

section
variable [Host]

/-- **A segment from `A` with facts `P` to `B` with facts `Q`**, or a stop. -/
def Seg (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64) (a : BuildArgs)
    (m0 : MachineData) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) A P g st →
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False)
      B Q g st2) ∨ AtStop st2) st

/-- **A segment before S6**: as `Seg`, the outer memory S4's (`OutF`). -/
def SegF (k S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64) (a : BuildArgs)
    (m0 : MachineData) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A P g st →
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel)
      m0 a) (fun _ _ => False) B Q g st2) ∨ AtStop st2) st

end

end

end ProverAsm.Layout.X64.Build
