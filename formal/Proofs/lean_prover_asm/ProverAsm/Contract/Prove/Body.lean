module

public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Contract.Bus.BalanceEntry

/-!
# What a cut inside a function of the bus keeps of its call

`prove_products_with` and `table_sumcheck::prove` push the six registers that they restore, take RBP as their frame pointer, and put their local area at a multiple of 64. `BodyKept` is what a cut in such a body
keeps of the call entered at `m0`: where RSP is, the registers in their slots, the runtime and the pool, what may have changed, and the heap blocks that the frame holds.
-/

namespace ProverAsm.Contract.Prove.Cut

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

@[expose] public section

/-- **What a cut inside a function keeps of the call entered at `m0`**, at a state `m` with the runtime at `σ'`, the scratches' `lines` and the heap blocks `own`. `freed`: the blocks that the call may take;
`W`: what it may write besides what code that dispatches may write; `sp`: RSP there; `slots`: where the frame has the registers to restore. What was data memory still is, but for the runtime's and the freed
blocks (`kept`: `free` may unmap its pages). A held block is not one that the caller keeps (`old`), and no worker's scratch line (`offLines`). -/
structure BodyKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (freed W : List (BitVec 64 × Nat)) (sp : BitVec 64)
    (slots : List (Reg64 × BitVec 64)) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rsp : rspOf m = sp
  df : m.df = false
  saved : Saved slots m0 m.dmem
  ret : retOf {m with regs := m0.regs} = retOf m0
  run : DispatchRt rt σ σ' pool wp cell T sc freed lines m0 m
  inTask : WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleKept m0 m
  mem : SameOutside m0.dmem m.dmem fun p ↦ DispatchMem S σ pool wp T sc m0 p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions W p
  kept : KeptOff (fun q ↦ RtMem σ T sc.lines m0.dmem q ∨ InRegions freed q) m0.dmem m.dmem
  old : ∀ b ∈ own, b ∈ σ.live → b ∈ freed ∨ b ∈ sc.blocks T
  offLines : ∀ b ∈ own, b ∉ ({ sc with lines := lines } : Scratches).blocks T
  own : OwnOk S m0 σ' own

/-- The registers that `prove_products_with` and `table_sumcheck::prove` push, below the return address at `RSP`, and RBP their frame pointer. -/
def rbpSlots (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbx, rspOf m0 - 48#64), (.r12, rspOf m0 - 40#64), (.r13, rspOf m0 - 32#64), (.r14, rspOf m0 - 24#64), (.r15, rspOf m0 - 16#64), (.rbp, rspOf m0 - 8#64)]

/-- Word `o` of the local area of `n` bytes that such a function makes at a multiple of 64 (`andq $-64, %rsp; subq $n, %rsp`). -/
def areaAt (m0 : MachineData) (n o : Nat) : BitVec 64 := ((rspOf m0 - 48#64) &&& BitVec.ofInt 64 (-64)) - BitVec.ofNat 64 n + BitVec.ofNat 64 o

end

end ProverAsm.Contract.Prove.Cut
