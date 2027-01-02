module

public import ProverAsm.Bus.X64.Table.Prove.Whole.Rows
import ProverAsm.Bus.X64.Table.Prove.Whole.Lib
import ProverAsm.Bus.X64.Table.Prove.Whole.Stops
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Msg.Large
import ProverAsm.Heavy

/-!
# The messages of a round's tables, for every call (1331 to 2931)

`messages_all`: the premise of the two rows of `table_sumcheck::prove`. A stop is a refused allocation: of the function, or the one of `expand`'s claims, which is among `expandAllocs`.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode BusCalls busStack)

set_option Elab.async false

theorem expand_calls : ((callsIn ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code 0 ProverX64V3Clmul.Bus.Closure6Closure0Closure1.code.length).contains (1280, some "posix_memalign@GOTPCREL")) = true := by decide +kernel

public section
variable [Host]

/-- **The messages of a round's tables.** -/
theorem messages_all {S0 Sw : Nat} : MessagesAll S0 Sw := fun c k kx he hB hS hb hp hx r σ' lines P d sp bytes pv ↦ by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have L := TableLib.of_bus (Sd := S0 + 16384) he hB hS hb le_rfl (by omega)
  obtain ⟨Sm, hms, hSm⟩ := L.small
  have hw := hB.worker
  obtain ⟨-, -, -, -, -, -, hmal, -, -, hpm, hfree, -⟩ := hB.contracts.1
  obtain ⟨ke, hke⟩ : ∃ ke, Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke :=
    hB.list (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 0) rfl, List.mem_of_getElem? (i := 19) rfl⟩)
  have hlarge := Msg.large_path he hp hx hke hpm hfree (by omega) L.drain L.lone (by unfold expandFrame; omega) (by unfold expandFrame; omega) L.stack
  refine Msg.stretch_bind (Msg.messages_loop he hp hke hlarge hms hmal hpm hfree hSm (by omega) (by omega) 6 0 σ' lines P (by omega)) fun st h ↦ .inl (h.imp_right fun h ↦ claims_sub h fun s hs ↦ ?_)
  obtain rfl := List.mem_singleton.mp hs
  exact ⟨_, site_mem expand_calls rfl, rfl, rfl, fun _ h ↦ .inl h⟩

end

#guard_axioms messages_all

end ProverAsm.Bus.X64.Table.Prove
