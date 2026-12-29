module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# The pool's contract's premises at `drain`'s entry, in the `Pool`'s terms (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The contract's premises at `drain`'s entry, in the `Pool`'s terms**: `drain`'s stack and its alignment, `TOPOLOGY`, the
`Pool` not wrapping around, its counter `0`, the job's words, `entry` and `exited` `0`, `WORKER_ID` `0`, the vtable's `call` slot
and its place, RDI the pool, the direction flag clear. -/
structure XDrainFacts (Sd : Nat) (C : CallG) (n : Nat) (md : MachineData) : Prop where
  stack : StackOk md (Sd + drainFrame)
  align : (rspOf md).toNat % 16 = 8
  topo : TopologyAt C.T md.dmem
  noWrap : NoWrap C.p ProverAsm.Runtime.poolBytes
  counter : WordAt md.dmem (C.p + BitVec.ofNat 64 poolCounter) 8 0
  data : WordAt md.dmem (C.p + BitVec.ofNat 64 poolJob) 8 (slot C.F 96).toNat
  vtable : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 8)) 8 (Tbl.vt .xor).toNat
  tasks : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  entry : WordAt md.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt md.dmem (C.p + BitVec.ofNat 64 poolExited) 8 0
  cell : WordAt md.dmem C.cell 8 0
  vtSlot : WordAt md.dmem (Tbl.vt .xor + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! (Tbl.kind .xor).trampoline).toBitVec.toNat
  vtNw : NoWrap (Tbl.vt .xor) (vtableCall + 8)
  rdi : reg md .rdi = C.p
  df : md.df = false
  data0 : slot C.F 96 ≠ 0
  two : 2 ≤ C.T

end

end


end ProverX64V3Clmul.Trace.Append.Body
