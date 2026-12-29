module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Cuts
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Cuts
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# A node's allocation failure: `.LBB188_329`

A null node from `malloc(368)` (the empty map's root, a split leaf's right half) jumps to
`.LBB188_329` (`stopAt`), which calls `handle_alloc_error(8, 368)`, a stop entry: an allocation
failure, an allowed environmental stop (decision 14 (c)). `st329_leaf`: a leaf at `stopAt`, RSP
`8` into the frame, reaches it.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

variable {rel : Option (BitVec 64 → Prop)}

sym_walk wSt := run code [] [] stopAt stopS

section
variable [Host] {k : Nat}

/-- **A leaf at `.LBB188_329`** reaches `handle_alloc_error`, a stop entry, from a cut whose region
`0` (RSP `8` into it at the leaf) is the frame. -/
theorem st329_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz Out H A P g st rel) {b : BitVec 64} {n : Nat}
    (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 0 8))
    (hpc : st'.pc = Host.addrOf (k + stopAt)) :
    Eventually (step1 Host.exe) AtAllocFailure st' :=
  stop_leafAlloc hA h0 hn hm hrsp (d := stopAt)
    (fun _ hpc h8 hmap => stop_callAlloc hp wSt
      (fun lf hlf => by
        simp only [List.mem_singleton] at hlf
        subst hlf
        exact ⟨_, by simp [allocFailureEntries], rfl⟩) hpc h8 hmap)
    hpc

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
