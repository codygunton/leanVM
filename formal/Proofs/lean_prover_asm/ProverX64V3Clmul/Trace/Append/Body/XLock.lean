module

public import ProverX64V3Clmul.Trace.Append.Copy
public import ProverX64V3Clmul.Trace.Append.Seg
public import ProverX64V3Clmul.Trace.Append.CallPre
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverX64V3Clmul.Trace.Append.Tasks
public import ProverX64V3Clmul.Trace.Append.Leaves
public import Elf.X64.Sym.Walk
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Trace.Append.States
public import ProverX64V3Clmul.Trace.Append.Resize
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Trace.Append.Publish
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Copy
public meta import ProverX64V3Clmul.Trace.Append.Seg
public meta import ProverX64V3Clmul.Trace.Append.CallPre
public meta import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public meta import ProverX64V3Clmul.Trace.Append.Tasks
public meta import ProverX64V3Clmul.Trace.Append.Leaves
public meta import Elf.X64.Sym.Walk
public meta import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Trace.Append.Resize
public meta import ProverX64V3Clmul.Runtime.EntryLater
public meta import ProverX64V3Clmul.Runtime.Publish
public meta import ProverX64V3Clmul.Trace.Append.Publish
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The dispatch lock's place in a table's publication (x86-64)

`LockLay`: a table's lock layout: the registers of the pool and of the lock's address, and the guard's slot.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **A table's layout for the lock, the guard and the window**, where its pinned instructions differ: the lock's
register `lr`
(the dispatch lock's address while the code reads it), the pool's register `pr`, the register `wb` of the workers'
bytes `24 T`,
the guard's frame slot `gs`, and as the window's walk names them:
the source `cnt` of the task count it stores at `p + 528`,
RSP
`sp` and the job's environment `dat` (`F + 96`) it stores at `p + 512`. `held`: the guard stores `lr` in the 8 bytes
at `F + gs`,
and RBP is its "was panicking" flag, `0`. Else the 4 bytes at `F + gs` are that flag, `0`, and `lr` keeps the lock's
address up to
the release. -/
structure LockLay where
  lr : Reg64
  pr : Reg64
  wb : Reg64
  gs : Nat
  held : Bool
  cnt : Sym
  sp : Sym
  dat : Sym

end

set_option Elab.async false

-- The attempt, to block 52 or the slow path; the `MUL` table's, to block 181 or its slow path.

@[expose] public section

section
variable [Host]

end

end

public section

/-- A write of `n` bytes of a value below `256 ^ n` leaves the word. -/
theorem wordAt_of_bytesAt_n' {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

section
variable [Host] {C : CallG} {L : LockLay}

/-! ## The attempt, for any table -/

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {dS dT dJ d2 : DataMem}
  {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-! ## The run -/

end

end

end ProverX64V3Clmul.Trace.Append.Body
