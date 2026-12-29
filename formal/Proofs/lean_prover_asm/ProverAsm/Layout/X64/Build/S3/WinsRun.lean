module

public import ProverAsm.Layout.X64.Build.S3.Wins
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.S3.Cuts
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.D1Pub

/-!
# S3's windows (x86-64): the facts from D2's end (1552) to 1790

`PV`: the facts at a cut of the windows' part: the model's windows so far, in memory.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64}
    {sc
    : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {Stp : MachineState → Prop} [StopOk Stp a]

omit [Host] in
theorem ofNat_inj {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **The facts with `build`'s windows**: `wins` are `split_stack`'s, `q_keccak`'s window (at ghost 204) holds the
states; `X` says more. -/
@[expose] def PV (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (X : RtState → BufAddrs → Bufs → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ ∃ b wins,
    splitStack (bufs0 (g 94).toNat (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧ wins.size = nCols ∧
    qkeccakSlots * stepsOf a ≤ (wins.getD 5 Win.empty).len ∧ g 204 = g 95 + BitVec.ofNat 64
        (8 * (wins.getD 5 Win.empty).off) ∧
    ∃ σ ba, PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines []
        (fun _ ↦ False) σ d ∧
      BufMem σ0 m0 a g ba b (spareWindows (winsV (stepsOf a) wins) (wins.getD 5 Win.empty) (stepsOf a)) σ d ∧ X σ ba b d

/-- No more said. -/
abbrev noX : RtState → BufAddrs → Bufs → MachineData → Prop := fun _ _ _ _ ↦ True

end

end

end ProverAsm.Layout.X64.Build.S3
