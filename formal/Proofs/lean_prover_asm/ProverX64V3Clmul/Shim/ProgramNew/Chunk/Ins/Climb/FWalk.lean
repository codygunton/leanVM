module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# A level of the climb: the split's `handle_alloc_error`

The walk from `splitStop` (`handle_alloc_error(8, 464)` for the split's new node), decided here
(rule 14), and `stop_one`: a walk from a stop's directive to one call of a stop entry stops.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wSS := run code jt [] splitStop stopS

/-- **A stop's directive whose walk calls one stop entry**: the run stops. -/
theorem stop_one [Host] {k : Nat} (hp : Placed code k) {d : Nat} {lf : Leaf}
    (hw : run code jt [] d stopS = some [lf]) (hl : ∃ l ∈ allocFailureEntries, ∃ d', lf.stop = .call l d')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) : Eventually (step1 Host.exe) AtAllocFailure st := by
  obtain ⟨l, hl, d', hs⟩ := hl
  exact stop_callAlloc hp hw (d' := d') (fun lf' h => by
    rw [List.mem_singleton] at h
    subst h
    exact ⟨l, hl, hs⟩) hpc h8 hmap

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
