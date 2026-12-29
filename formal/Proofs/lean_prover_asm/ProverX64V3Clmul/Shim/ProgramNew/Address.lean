module

public import ProverX64V3Clmul.Shim.ProgramNew.Stops
import ProverAsm.Heavy

/-!
# `TABLES` is not at address 0

`Program::new` stops only at failed allocations when `TABLES` is not at address `0` (`ProgramNewTo.alloc`). The linked image does not say so by itself: neither the link nor the
loader's facts exclude the address `0`. A process whose first page is not mapped has it: `TABLES`' 56 bytes are data memory (`GPowTablesAt`), and the byte at `0` is not.

- `tables_ne_zero`: the address, from `TABLES` and the byte at `0` in one memory. The address does not change in a run, so any state gives it, the program's entry for example.
- `ProgramNewTo.alloc_of_null`: `Program::new` from a call where the byte at `0` is not data memory.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Model.Execute (Op RHint)
open ProverAsm.Model.End (HeapBlock)

public section

/-- **`TABLES` is not at address `0`**, where the byte at `0` is not data memory. -/
theorem tables_ne_zero [Kraken.Labels] {σ : RtState} {d : DataMem} (h : GPowTablesAt σ d) (h0 : (d.get? 0#64).isNone) :
    addrOf gPowTablesLabel ≠ 0 := fun ha ↦ by
  have hm := h.2.1 0 (by decide)
  rw [ha, show (0 : BitVec 64) + BitVec.ofNat 64 0 = 0#64 from rfl, Option.isNone_iff_eq_none.mp h0] at hm
  cases hm

/-- **`Program::new` stops only at a failed allocation** from a call where the byte at `0` is not data memory. -/
theorem ProgramNewTo.alloc_of_null [Host] {rt : Runtime} {S : Nat} (h : ProgramNewTo rt S) {σ : RtState} {cbs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m : MachineData} (hm : ProgramNewPre rt S σ cbs prog hints cbl m)
    (h0 : (m.dmem.get? 0#64).isNone) : Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ProgramNewPostTab rt S σ cbs prog cbl m st.data) ∨
        AllocStop st) ⟨m, Kraken.label! programNewLabel⟩ :=
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _⟩ := hm
  h.alloc (tables_ne_zero ht.1 h0) σ cbs prog hints cbl m hm

end

#guard_axioms tables_ne_zero
#guard_axioms ProgramNewTo.alloc_of_null

end ProverX64V3Clmul.Shim.ProgramNew
