module

public import ProverAsm.Runtime.ClaimAlloc
public import Bridge.ProverAsm.Statement.Prove
import ProverAsm.Runtime.QuietKit
import Elf.X64.Sym.AccFrame

/-!
# Part of `Cfg` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.Ghost.Cfg`:
`OnStk`, `seqCfg`, `callSR`, `SpecStop`, `RunCfg`, `seqStopCfg`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **A run that a function's proof is about.** -/
structure RunCfg where
  tr : MachineState → (MachineState → Prop) → Prop
  rt : Runtime
  Rd : DataMem → BitVec 64 → Prop
  Wr : DataMem → BitVec 64 → Prop
  RB : BitVec 64 → Prop
  WB : BitVec 64 → Prop
  Stk : BitVec 64 → Prop
  /-- The states at which a function may stop instead of returning. -/
  Stp : MachineState → Prop
  /-- Bytes of live blocks that the run may only read: those of a value that several claims share, once it is published. -/
  Frozen : DataMem → BitVec 64 → Prop := fun _ _ ↦ False

namespace RunCfg

/-- The callee's `S` bytes of stack, with its return address, are the run's stack. -/
def OnStk (E : RunCfg) (S : Nat) (m : MachineData) : Prop := ∀ q, scratchRet m S q → E.Stk q

/-- **A contract whose run may stop** (`E.Stp`) under the run `E`. -/
def SpecStop [Kraken.Labels] (E : RunCfg) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually E.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ E.Stp st) ⟨m, entry⟩

end RunCfg

/-- **The program's own run.** -/
def seqCfg [Host] (rt : Runtime) : RunCfg where
  tr := step1 Host.exe
  rt := rt
  Rd := fun _ _ ↦ True
  Wr := fun _ _ ↦ True
  RB := fun _ ↦ True
  WB := fun _ ↦ True
  Stk := fun _ ↦ True
  Stp := AtAllocFailure

/-- The program's own run, a function of which may stop at any stop entry. -/
def seqStopCfg [Host] (rt : Runtime) : RunCfg := { seqCfg rt with Stp := AtStop }

end

public section

variable [Host] {E : RunCfg}

open Sym.Cfg in
/-- **`At2.callS` under any step relation**: a call leaf whose callee's run may stop. -/
theorem At2.callSR {tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {S : SState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel ∨ Stp st2) st1 :=
  call_leafSR hpc hspec hPc (fun _ hpc2 hsp2 hq =>
    .done _ (.inl (At2.call_result hA hm hi hok hpc2 hsp2 hq hB))) fun _ h => .done _ (.inr h)

end

end ProverAsm.Runtime
