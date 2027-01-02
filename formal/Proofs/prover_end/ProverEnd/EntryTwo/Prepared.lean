import ProverEnd.EntryTwo.Rows
import ProverX64V3Clmul.Shim.ProveJoin.Rows.PreparedOf
import ProverAsm.Heavy

/-!
# States with two threads that meet the premises of C11.02's texts on the core call (x86-64)

`ProveProgramPrepared` and `ExecuteProgramPrepared`, in the processes of `Rows.lean`: **later**, a call that finds a ready pool of two threads, and **first use**, where two threads are detected and no pool is there. Each theorem has one host, library, process, call and execution that meet all premises together.

`PreparedGoes`: for Prove the text holds, so the same execution comes to one of its three places. Which one is not said. For Execute the theorem needs two open pieces, so only the premises are here; `ExecutePremises.goes` says that the text then gives its conclusion.
-/

namespace ProverEnd.EntryTwo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Closed
open ProverX64V3Clmul.DispKit (Trace BackFrom)
open ProverX64V3Clmul.Shim.ExecuteJoin (AllPlaced AtExit)
open ProverX64V3Clmul.Shim.ProveJoin ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- **Where the execution `r` of Prove comes to**, as the text says. -/
def PreparedGoes [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (tb : BitVec 64) (off : Nat) (V : ProverAsm.Runtime.Hrk.Seen) (eno : BitVec 64) : Prop :=
  ∃ n, ProveCoreCall b x (r n) ∨ (BackFrom b.m0 (r n) ∧ status (r n).data = 4 ∧ OutputWritten (r n).data.dmem b.outp 0 0) ∨ StopAt r b tb off V eno n

/-- For a rate that is taken, the text has three places. -/
private theorem goes [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {V : ProverAsm.Runtime.Hrk.Seen} {eno : BitVec 64}
    (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) (hρ : x.RateOk) : PreparedGoes r b x tb off V eno := by
  obtain ⟨n, h | ⟨h1, h2, h3⟩ | h⟩ := proveProgramPrepared r b x R M t tb off Sw S Sc kp ke V eno P
  · exact ⟨n, .inl h⟩
  · exact ⟨n, .inr (.inl ⟨h1, h2.resolve_right fun h ↦ h.1 hρ, h3⟩)⟩
  · exact ⟨n, .inr (.inr h)⟩

/-- **Prove in a later call**: the premises of `ProveProgramPrepared` with a ready pool of two threads, where the second thread is one of the library's, and the place that the execution comes to. -/
theorem prepared_later : ∃ (_ : Host) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (tb : BitVec 64) (off Sw S Sc kp ke : Nat) (V : ProverAsm.Runtime.Hrk.Seen) (eno : BitVec 64),
    ProveRun r b x R M t tb off Sw S Sc kp ke V eno ∧ TopologyAt 2 b.m0.dmem ∧ ¬ PoolUninit b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0 ∧ PreparedGoes r b x tb off V eno := by
  obtain ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, -, hρ, -, h1, h2, h3⟩ := proveRun_later
  exact ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, h1, h2, h3, goes P hρ⟩

/-- **Prove at the first use of the pool**, with two threads detected. -/
theorem prepared_firstUse : ∃ (_ : Host) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (tb : BitVec 64) (off Sw S Sc kp ke : Nat) (V : ProverAsm.Runtime.Hrk.Seen) (eno : BitVec 64),
    ProveRun r b x R M t tb off Sw S Sc kp ke V eno ∧ TopologyAt 2 b.m0.dmem ∧ PoolUninit b.m0.dmem ∧ PreparedGoes r b x tb off V eno := by
  obtain ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, -, hρ, -, h1, h2⟩ := proveRun_firstUse
  exact ⟨H, r, b, x, R, M, t, tb, off, Sw, S, Sc, kp, ke, V, eno, P, h1, h2, goes P hρ⟩

/-- **The premises of `ExecuteProgramPrepared`**, for the call `c` and its execution `r`. -/
def ExecutePremises [Host] (c : ProverX64V3Clmul.Shim.ExecuteJoin.Call) (r : Nat → MachineState) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) : Prop := AllPlaced ∧ c.Legal ∧ Trace r ∧ AtExit c r V e ∧ r 0 = c.start

/-- With these premises the text gives its conclusion. -/
theorem ExecutePremises.goes [Host] {c : ProverX64V3Clmul.Shim.ExecuteJoin.Call} {r : Nat → MachineState} {V : ProverAsm.Runtime.Hrk.Seen} {e : BitVec 64} (h : ExecutePremises c r V e) (T : ExecuteProgramPrepared) :
    ∃ n, NotLeft r n ∧ (ExecuteCoreCall c (r n) ∨ (BackFrom c.m (r n) ∧ status (r n).data = 4 ∧ OutputWritten (r n).data.dmem (reg c.m .rsi) 0 0 ∧ NoMemory r 0 n) ∨ End e r n) :=
  T c h.1 h.2.1 r V e h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **Execute in a later call**, with a ready pool of two threads. -/
theorem prepared_execute_later : ∃ (_ : Host) (c : ProverX64V3Clmul.Shim.ExecuteJoin.Call) (r : Nat → MachineState) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64),
    ExecutePremises c r V e ∧ TopologyAt 2 c.m.dmem ∧ ¬ PoolUninit c.m.dmem ∧ c.σ.tls 1 ≠ 0 :=
  let ⟨H, c, r, V, e, h1, h2, h3, h4, h5, _, h⟩ := execute_later
  ⟨H, c, r, V, e, ⟨h1, h2, h3, h4, h5⟩, h⟩

/-- **Execute at the first use of the pool**, with two threads detected. -/
theorem prepared_execute_firstUse : ∃ (_ : Host) (c : ProverX64V3Clmul.Shim.ExecuteJoin.Call) (r : Nat → MachineState) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64),
    ExecutePremises c r V e ∧ TopologyAt 2 c.m.dmem ∧ PoolUninit c.m.dmem :=
  let ⟨H, c, r, V, e, h1, h2, h3, h4, h5, _, h⟩ := execute_firstUse
  ⟨H, c, r, V, e, ⟨h1, h2, h3, h4, h5⟩, h⟩

end ProverEnd.EntryTwo

#guard_axioms ProverEnd.EntryTwo.prepared_later
#guard_axioms ProverEnd.EntryTwo.prepared_firstUse
#guard_axioms ProverEnd.EntryTwo.prepared_execute_later
#guard_axioms ProverEnd.EntryTwo.prepared_execute_firstUse
