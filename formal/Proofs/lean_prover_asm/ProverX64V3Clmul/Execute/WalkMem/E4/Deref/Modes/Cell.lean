module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Link
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Post
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Eval

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Cell`

`Machine::deref_cell(a2, a3)` (`execute.rs:708`): the cell `a2` written, `put(a3, word(a2))`
(`cell2_step`, from `4981`); else the cell `a3` written, `put(a2, word(a3))` (`cell3_step`, from
`5190`); else `Mem::link(a2, a3)` (`link_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

/-- The registers at the cells' reads (`4981`, `5190`): R11 the `Mem`, R13 and R14 `a2`, R15, R10
and RBX `a3`. -/
def CellRegs (c : Ctx) (a2 a3 : Nat) (m : MachineData) : Prop :=
  reg m .r11 = c.ma ∧ reg m .r13 = BitVec.ofNat 64 a2 ∧ reg m .r14 = BitVec.ofNat 64 a2 ∧
    reg m .r15 = BitVec.ofNat 64 a3 ∧ reg m .r10 = BitVec.ofNat 64 a3 ∧
    reg m .rbx = BitVec.ofNat 64 a3

/-- **The cell `a2` covered** (`4981`): read; written, its word put in `a3`; else on to `a3`. -/
def Cell2Ok (c : Ctx) : Prop := ∀ {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat} {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + 4981)) (hr : CellRegs c a2 a3 st.data)
    (hrax : reg st.data .rax = BitVec.ofNat 64 s.mem.used) (hlt : a2 < s.mem.used)
    (hlink : MemLinkSpec c.rt c.S) (hgrow : MemGrowSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S)
    (hconf : MemConflictSpec c.rt c.S) (hbaby : BabyBlocksPos),
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 .cell a2 a3 s.mem) st

/-- **The cell `a2` not written, `a3` covered** (`5190`): read; written, its word put in `a2`; else
`Mem::link`. -/
def Cell3Ok (c : Ctx) : Prop := ∀ {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat} {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data)
    (hpc : st.pc = Host.addrOf (k + 5190)) (hr : CellRegs c a2 a3 st.data)
    (hrax : reg st.data .rax = BitVec.ofNat 64 s.mem.used)
    (hw2 : s.mem.isWritten a2 = false) (hlt : a3 < s.mem.used)
    (hlink : MemLinkSpec c.rt c.S) (hgrow : MemGrowSpec c.rt c.S) (hspread : MemSpreadSpec c.rt c.S)
    (hconf : MemConflictSpec c.rt c.S) (hbaby : BabyBlocksPos),
    Eventually (step1 Host.exe) (ModesPost c k s0 L m0 o1 .cell a2 a3 s.mem) st

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
