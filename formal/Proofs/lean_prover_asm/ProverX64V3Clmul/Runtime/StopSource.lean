module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Heavy

/-!
# Same-run provenance of runtime stops: the texts of C12.18 and what they can mean

`checkedStopTrace` asks every consecutive pair of a trace to be an outcome of the executable's own
step (`Executable.step Host.exe`). The step at an address with no directive does not move
(`Directives.interp [] s pc ret = ret pc s`). The pinned prover's external functions (`malloc`,
`pthread_create`, `getrandom`, ...) are at such addresses: they are labels of the loaded image
outside the program (`ExternalLabel`). So a trace that passes `checkedStopTrace` stays at the
entry of an external function once it is there, and `observedGotReturn`, an entry followed by its
return, does not hold in it (`not_observedGotReturn`). Hence:

- `rawVecNullFailureSource`, as C12.18 has it, is true of every trace of a host whose allocator is
  external (`rawVecNullFailureSource_of_external`), for want of premises that can hold;
- `spawnBranchSource` and `ioStopSource` conclude `observedGotReturn`, so they say that no checked
  trace reaches their stops.

The forms with the external calls as cuts can be used. `StopCut.lean` has the one for `finish_grow`.
-/

namespace ProverX64V3Clmul.Runtime.StopSource

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- C12.18 · One successful outcome of Kraken's instruction effects (`Kraken/Effects.lean`).
A trace selects one outcome at each `undefined` node, independently of the choices at
other nodes. Access nodes denote successful accesses in this modeled view; faults and
unimplemented or nonmemory operations have no constructor. This does not ask every
choice to yield the recorded snapshot. -/
inductive StopTraceOutcome : Kraken.Effects MachineData → MachineState → Prop
  | done (st : MachineState) : StopTraceOutcome (.done st) st
  | undefined {α : Type} [Kraken.NondetSupportingType α]
      {next : α → Kraken.Effects MachineData} {st : MachineState} (v : α) :
      StopTraceOutcome (next v) st → StopTraceOutcome (.undefined next) st
  | read {r : Std.Rco Kraken.AddressBound} {ok : Unit → Kraken.Effects MachineData}
      {st : MachineState} :
      StopTraceOutcome (ok ()) st → StopTraceOutcome (.require_read_access r ok) st
  | write {r : Std.Rco Kraken.AddressBound} {ok : Unit → Kraken.Effects MachineData}
      {st : MachineState} :
      StopTraceOutcome (ok ()) st → StopTraceOutcome (.require_write_access r ok) st
  | exec {r : Std.Rco Int64} {ok : Unit → Kraken.Effects MachineData}
      {st : MachineState} :
      StopTraceOutcome (ok ()) st → StopTraceOutcome (.require_exec_access r ok) st

/-- C12.18 · Each consecutive observation is an outcome of the actual executable step. -/
def checkedStopTrace [Host] (tr : List MachineState) : Prop :=
  ∀ i a b, tr[i]? = some a → tr[i + 1]? = some b →
    StopTraceOutcome (Executable.step Host.exe a .done) b

/-- C12.18 · An actual call and later observed return on that trace. The call directive
and target tie the symbol to the image; the pushed return PC and recovered RSP bind the
result to that invocation. Source: pinned GOT-call and weak getrandom register-call forms,
Elf/X64/Basic. The first matching continuation is required, not just a later reuse. -/
def observedGotReturn [Host] (tr : List MachineState) (l : Label) (i j : Nat)
    (enter ret : MachineState) : Prop :=
  i + 1 < j ∧ tr[i + 1]? = some enter ∧ tr[j]? = some ret ∧
  ∃ k call, tr[i]? = some call ∧ call.pc = Host.addrOf k ∧
    (Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))) ∨
      l = "getrandom" ∧ ∃ r : Reg64,
        Host.prog[k]? = some (.instr (.regular .W64 .W64 (.call (.reg (.low r .W64))))) ∧
        reg call.data r = addrOf l) ∧
    SlotBound call.data l ∧ enter.pc = Kraken.label! l ∧
    rspOf enter.data = rspOf call.data - 8#64 ∧ retOf enter.data = Host.addrOf (k + 1) ∧
    ret.pc = retOf enter.data ∧ rspOf ret.data = rspOf enter.data + 8#64 ∧
    ∀ t s, i + 1 ≤ t → t < j → tr[t]? = some s →
      s.pc ≠ ret.pc ∨ rspOf s.data ≠ rspOf ret.data

/-- C12.18 · Source relation for a resolved GOT allocator's null result feeding a raw_vec
allocation-error stop (the text of the contract). -/
def rawVecNullFailureSource [Host] (tr : List MachineState) (sym : Label)
    (callIndex returnIndex size : Nat) (a r stop : MachineState) : Prop :=
  checkedStopTrace tr → (sym = "malloc" ∨ sym = "calloc" ∨ sym = "realloc") →
  observedGotReturn tr sym callIndex returnIndex a r →
  (if sym = "malloc" then (reg a.data .rdi).toNat
    else if sym = "calloc" then (reg a.data .rdi).toNat * (reg a.data .rsi).toNat
    else (reg a.data .rsi).toNat) = size →
  tr.getLast? = some stop → stop.pc = Kraken.label! rawVecHandleErrorLabel →
  reg stop.data .rdi ≠ 0 →
  reg r.data .rax = 0#64 ∧ (reg stop.data .rsi).toNat = size ∧
    ∃ (beforeCall : List MachineState) (hit : MachineState) (k : Nat), returnIndex < beforeCall.length ∧
      tr = beforeCall ++ [hit, stop] ∧ hit.pc = Host.addrOf k ∧
      Host.prog[k]? = some (.instr (.regular .W64 .W64
        (.call (.rel (.sub (.label rawVecHandleErrorLabel) .after_current_instruction))))) ∧
      retOf stop.data = Host.addrOf (k + 1) ∧ rspOf stop.data = rspOf hit.data - 8#64

/-- The label `l` is an external function of the loaded image: no directive of the program is at
its address, and no program address is its address. -/
def ExternalLabel [Host] (l : Label) : Prop :=
  Host.exe.directivesAtAddress (Kraken.label! l) = [] ∧ ∀ k, Host.addrOf k ≠ Kraken.label! l

end

public section

variable [Host]

/-- The step at an external function's entry does not move. -/
theorem step_external {l : Label} (h : ExternalLabel l) {s b : MachineState}
    (hs : s.pc = Kraken.label! l)
    (ho : StopTraceOutcome (Executable.step Host.exe s .done) b) : b = s := by
  have hd : Host.exe.directivesAtAddress s.pc = [] := by rw [hs]; exact h.1
  have : Executable.step Host.exe s .done = .done s := by
    unfold Executable.step
    rw [hd]
    rfl
  rw [this] at ho
  cases ho
  rfl

/-- **An entry of an external function followed by its return does not occur in a checked
trace.** -/
theorem not_observedGotReturn {tr : List MachineState} {l : Label} {i j : Nat}
    {enter ret : MachineState} (hl : ExternalLabel l) (hc : checkedStopTrace tr)
    (ho : observedGotReturn tr l i j enter ret) : False := by
  obtain ⟨hij, he, hr, k, call, hcall, hcpc, hprog, hslot, hepc, hrsp, hretOf, hrpc, hrsp2, hnr⟩ :=
    ho
  have key : ∀ n b, tr[i + 1 + n]? = some b → b = enter := by
    intro n
    induction n with
    | zero => intro b hb; exact Option.some.inj (hb.symm.trans he)
    | succ n ih =>
      intro b hb
      have hlt : i + 1 + n < tr.length := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        omega
      have ha : tr[i + 1 + n]? = some tr[i + 1 + n] := List.getElem?_eq_getElem hlt
      have hae := ih _ ha
      have hs : tr[i + 1 + n].pc = Kraken.label! l := by rw [hae]; exact hepc
      exact (step_external hl hs (hc (i + 1 + n) _ b ha hb)).trans hae
  have hre : ret = enter := key (j - (i + 1)) ret (by rwa [show i + 1 + (j - (i + 1)) = j by omega])
  apply hl.2 (k + 1)
  rw [← hretOf, ← hrpc, hre, hepc]

/-- **Where the allocator is external, `rawVecNullFailureSource` holds**: its premises cannot. -/
theorem rawVecNullFailureSource_of_external {tr : List MachineState} {sym : Label}
    {callIndex returnIndex size : Nat} {a r stop : MachineState} (hl : ExternalLabel sym) :
    rawVecNullFailureSource tr sym callIndex returnIndex size a r stop :=
  fun hc _ ho => (not_observedGotReturn hl hc ho).elim

end

#guard_axioms step_external
#guard_axioms not_observedGotReturn
#guard_axioms rawVecNullFailureSource_of_external

end ProverX64V3Clmul.Runtime.StopSource
