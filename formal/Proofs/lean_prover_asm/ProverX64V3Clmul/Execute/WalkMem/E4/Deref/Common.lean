module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): its segments and `OpOk 3`

The handler runs in three segments, each from the op's entry state `s0` at `m0` (`OpPre`):

| segment | from | to |
|---|---|---|
| the prefix (`PrefixOk`) | the entry `3387` | the mode's dispatch `4854` (`AtMode`), the error exit, a stop |
| the modes (`ModesOk`) | `4854` | the bumps `5262` (`AtTail`), the error exit (`ModeErr`), a stop |
| the tail (`TailOk`) | `5262` | the back edge `5720` (`TailPost`), a stop |

At each cut the loop is in `s` at `m` (`E3.OpRun`: `On`, a `Step` from `s0`, the fixed locals and
the iteration's kept); the model's values so far: `a1 = fp + o1`, its read, `a2` (`derefA2`),
`a3 = fp + o3`, the machine after the mode (`derefMode`). `opOk_deref` composes the segments into
`OpOk 3` (`WalkMem/Handler.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (Op Mem asBase derefA2 derefMode emitOf runOp maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- The cell `a1 = fp + o1` of the op's state. -/
abbrev a1Of (s0 : LS) (o1 : Nat) : Nat := s0.r.fp + o1

/-- The machine after `read(a1)`. -/
abbrev mReadOf (s0 : LS) (o1 : Nat) : Mem GPow := (s0.mem.read (a1Of s0 o1)).2.2

/-- **At the mode's dispatch** (`4854`): the loop in `s` at `m`, `a1` and `a3` in range, the read's
pointer a base field element whose `derefA2` is `a2` (in range) with the machine `s.mem`; the run,
the Keccak states, the steps, the rows and the lanes as at the entry; R14 `a2`, R10 `a3`, R13
`pc + 2`; the read's count at `720(%rsp)` (`Drow`'s `r1`), the mode's byte at `448(%rsp)`; the pc in
the program. -/
structure AtMode (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (o1 o2 o3 : Nat)
    (mode : DerefMode) (a2 : Nat) (s : LS) (m : MachineData) : Prop where
  run : E3.OpRun c s0 L m0 s m
  lt1 : a1Of s0 o1 < maxCells
  log : ∃ pAddr, asBase (s0.mem.read (a1Of s0 o1)).1 = some pAddr ∧
    derefA2 (mReadOf s0 o1) (s0.mem.read (a1Of s0 o1)).1 pAddr o2 = .ok (a2, s.mem)
  lt2 : a2 < maxCells
  lt3 : s0.r.fp + o3 < maxCells
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  regs : reg m .r14 = BitVec.ofNat 64 a2 ∧ reg m .r10 = BitVec.ofNat 64 (s0.r.fp + o3) ∧
    reg m .r13 = BitVec.ofNat 64 (s0.r.pc + 2)
  r1 : WordAt m.dmem (c.slot 720) 8 (s0.mem.read (a1Of s0 o1)).2.1
  modeByte : WordAt m.dmem (c.slot 448) 1 (derefModeByte mode)
  /-- The pc in the program (`OpPre.pcLt`): `Pc`'s `g^(pc + 2)` below `MAX_INDEX`. -/
  pcLt : s0.r.pc < c.plan.prog.size

/-- **At the bumps** (`5262`): the loop in `s` at `m`, the machine `s.mem` the mode's; `a2` and `a3`
in range; RSI the `Mem`, R13 `a2`, R15 `a3`; the run, the Keccak states, the steps, the rows and
the lanes as at the entry; the read's count at `720(%rsp)`. -/
structure AtTail (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (o1 : Nat) (a2 a3 : Nat)
    (s : LS) (m : MachineData) : Prop where
  run : E3.OpRun c s0 L m0 s m
  lt2 : a2 < maxCells
  lt3 : a3 < maxCells
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  regs : reg m .rsi = c.ma ∧ reg m .r13 = BitVec.ofNat 64 a2 ∧ reg m .r15 = BitVec.ofNat 64 a3
  r1 : WordAt m.dmem (c.slot 720) 8 (s0.mem.read (a1Of s0 o1)).2.1

/-- **At the back edge** (`5720`) after the tail: the loop in `s'`, a `Step` from the entry, the
fixed locals kept; the machine the bumps' of `s.mem`, the run's pc one more, the step `e` handed;
EDI the pc, the step count's slot. -/
def TailPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (e : ProverAsm.Model.Trace.Emit)
    (a2 a3 : Nat) (s : LS) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 5720) ∧ KeepsSlots c m0 st.data ∧
    ∃ s' : LS, On c s' L st.data ∧ Step c s0 s' [] m0 st.data ∧ s'.mem = derefBumps s.mem a2 a3 ∧
      s'.r = { s0.r with pc := s0.r.pc + 1 } ∧ s'.ks = s0.ks ∧ s'.es = s0.es ++ [e] ∧
      reg st.data .rdi = BitVec.ofNat 64 s0.r.pc ∧ WordAt st.data.dmem (c.slot 1232) 8 s0.r.steps

/-- **The mode's error exit** (`7658`): as `E3.OpErr`, the mode's write failing. -/
def ModeErr (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (mode : DerefMode)
    (a2 a3 : Nat) (mA : Mem GPow) (st : MachineState) : Prop :=
  KeepsSlots c m0 st.data ∧ st.pc = Host.addrOf (k + 7658) ∧
    ∃ (s' : LS) (eb : List Region) (f : ProverAsm.Model.Execute.Fault),
      On c s' L st.data ∧ Step c s0 s' eb m0 st.data ∧ ErrFor c st.data.dmem eb (SegWalk.faultTag f) ∧
      (∀ b ∈ eb, b ∉ s'.blocks) ∧ derefMode mA s0.r a2 a3 mode = .error f

/-! ## The segments' obligations -/

/-- **The prefix**: from the entry in `OpPre`, the mode's dispatch, the error exit or a stop. -/
def PrefixOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L o1 o2 o3 mode m0, c.K = K → c.rt = rt → c.S = S →
    OpPre c s0 L (.deref o1 o2 o3 mode) m0 →
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 4854) ∧ ∃ s a2, AtMode c s0 L m0 o1 o2 o3 mode a2 s st.data) ∨
      E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st ∨ FailStop (OpFails c s0 (.deref o1 o2 o3 mode) ∧ c.Wide) st)
      ⟨m0, Host.addrOf (k + 3387)⟩

/-- **The modes**: from the dispatch, the bumps with the mode's write done, its error, or a stop. -/
def ModesOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L o1 o2 o3 mode m0 a2 s m, c.K = K → c.rt = rt →
    c.S = S → On c s0 L m0 → (∀ j, (s0.mem.links j).length < 2 ^ 59) → AtMode c s0 L m0 o1 o2 o3 mode a2 s m →
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 5262) ∧ ∃ s', AtTail c s0 L m0 o1 a2 (s0.r.fp + o3) s' st.data ∧
        derefMode s.mem s0.r a2 (s0.r.fp + o3) mode = .ok s'.mem) ∨
      ModeErr c k s0 L m0 mode a2 (s0.r.fp + o3) s.mem st ∨ FailStop (ModeFails s.mem s0.r a2 (s0.r.fp + o3) mode ∧ c.Wide) st)
      ⟨m, Host.addrOf (k + 4854)⟩

/-- **The tail**: from the bumps, the back edge with the step's row pushed, or a stop; `a2` the row's
second cell (`derefTarget`), `a3` its third, the program's instruction a `DEREF` (`OpIns`); the counts in range
(the bumps' `count + 1` cannot wrap); the op's entry (`OpPre`), and the counts at the bumps `a1`'s
read's (`derefA2` and the mode keep them), whence the row's counts. -/
def TailOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L o1 o2 o3 mode m0 a2 a3 s m, c.K = K →
    c.rt = rt → c.S = S → On c s0 L m0 → AtTail c s0 L m0 o1 a2 a3 s m →
    ProverAsm.Model.Execute.derefTarget s0.mem (a1Of s0 o1) o2 = a2 → a3 = s0.r.fp + o3 →
    OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc) →
    s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s0.r.steps + 1 ∧
      s0.r.steps < ProverAsm.Model.Execute.maxSteps →
    OpPre c s0 L (.deref o1 o2 o3 mode) m0 → s.mem.cnt = cntBump s0.mem.cnt (a1Of s0 o1) →
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + 5262)⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
