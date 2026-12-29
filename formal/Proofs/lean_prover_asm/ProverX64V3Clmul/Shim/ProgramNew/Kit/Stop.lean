module

public import ProverX64V3Clmul.Shim.ProgramNew.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Cuts
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s allocation failure: `.LBB188_348`

A null block from `__rust_alloc` jumps to `.LBB188_348`, which calls `raw_vec::handle_error` with
the layout (an allocation failure, a stop entry): `herr_leaf`.

`handle_error(e: TryReserveError)` takes the error in RDI and RSI: `AllocError { layout }` is
the layout's alignment (nonzero) and size, `CapacityOverflow` the niche `RDI = 0`. `.LBB188_348`
passes `movq %r14, %rdi` and both jumps to it (the IV phase's two `__rust_alloc` calls, the only
sites) follow `movl $1, %r14d` or `movl $8, %r14d`, R14 callee-saved across the call: RDI is the
alignment `1` or `8`, so the call takes the `AllocError` arm (`handle_alloc_error`), an allowed
environmental stop, never the `CapacityOverflow` panic (decision 14 (c)).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.ProgramNew ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

variable {rel : Option (BitVec 64 → Prop)}

sym_walk wHerr := run ProverX64V3Clmul.Isa.ProgramNew.code [] [] label_348Offset stopS

/-- `.LBB188_348`'s label. -/
theorem label348 :
    ProverX64V3Clmul.Isa.ProgramNew.code[label_348Offset]? = some (.label ".LProgramNew_348") :=
  by decide +kernel

section
variable [Host] {k : Nat}

/-- **A leaf that jumps to `.LBB188_348`** reaches `raw_vec::handle_error`, a stop entry, from a cut
whose region `0` (RSP `8` into it at the leaf) is the frame. An allocation failure, allowed under
decision 14 (c): RDI is R14, the failed allocation's alignment (`1` or `8`), never `0`, so
`handle_error` takes its `AllocError` arm (the module's docstring). -/
theorem herr_leaf (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code k) {m0 : MachineData}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz Out H A P g st rel) {b : BitVec 64} {n : Nat}
    (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.out ".LProgramNew_348")) :
    Eventually (step1 Host.exe) AtAllocFailure st' :=
  stop_leafAlloc hA h0 hn hm hrsp (d := label_348Offset)
    (fun _ hpc h8 hmap => stop_callAlloc hp wHerr
      (fun lf hlf => by
        simp only [List.mem_singleton] at hlf
        subst hlf
        exact ⟨_, by simp [allocFailureEntries], rfl⟩) hpc h8 hmap)
    (hpc.trans (hp.label label348))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
