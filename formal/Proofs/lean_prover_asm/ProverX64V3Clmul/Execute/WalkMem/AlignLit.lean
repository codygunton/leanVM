module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import Elf.X64.Sym.Basic

/-!
# `handle_error`'s argument at a walk's leaf (x86-64)

`raw_vec::handle_error` gets a layout's alignment in RDI, which the code loads as a constant: `alignLit` reads it off the leaf, so the call ends the process
(`AllocAbort`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- RDI is a nonzero constant. -/
@[expose] public def alignLit (S : SState) : Bool :=
  match S.reg .rdi with
  | some (.lit v) => v != 0#64
  | _ => false

/-- **A leaf that calls `handle_error` with a constant alignment** ends the process. -/
public theorem alignLit_abort [Host] {env : Env} {S : SState} {st : MachineState} (hm : Match env S st.data)
    (hpc : st.pc = Kraken.label! rawVecHandleErrorLabel) (h : alignLit S = true) (href : Host.refuses) : AllocAbort st := by
  refine .of_raw hpc ?_ href
  unfold alignLit at h
  split at h
  · rename_i v hv
    have e : reg st.data .rdi = v := hm.regs .rdi _ hv
    rw [e]
    exact bne_iff_ne.mp h
  · cases h

end ProverX64V3Clmul.Execute.WalkMem
