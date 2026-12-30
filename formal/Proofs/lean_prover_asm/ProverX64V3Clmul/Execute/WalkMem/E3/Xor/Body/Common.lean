module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Entry

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the body's segments

From `3342` (`.LBB484_559`, the three cells `aa = fp + a`, `ab = fp + b`, `ac = fp + c` in range)
the body runs in five segments, each from the op's entry state `s0` at `m0`:

| segment | from | to |
|---|---|---|
| the back-solve (`BackOk`) | `3342` | the first read `5400` or `5403` (`AtReads`), the error exit, a stop |
| the reads (`ReadsOk`) | `5400` or `5403` | the value `5484` (`AtValue`), a stop |
| the value (`ValueOk`) | `5484` | the result's put `5549` (`AtPut`), a stop |
| the put (`PutOk`) | `5549` | the result's bump `5590` (`AtBump`), the error exit, a stop |
| the row (`RowOk`) | `5590` | the back edge `5720` (`RowPost`), a stop |

The handler overwrites the iteration's locals at `48(%rsp)` (`b`'s word) and `128(%rsp)` (`ac`),
so its cuts carry `XRun`: `OpRun` without `IterLocals`, the pc's `u32` at `20(%rsp)`, the program
at `72(%rsp)` and the step count at `1232(%rsp)` kept (the row and the back edge read them).

The model at each cut is `finish isXor x1 r aa ab ac` (`Xor.Model`) from the `Mem` `x1` past the
back-solve: its first read (`readA`), its second (`readB`), the value (`arithVal`), the put, the
bump. `bodyOk_of_segs` (`Xor.Body.OpOk`) composes the segments into `BodyOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Op maxCells Mem emitOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

/-! ## The model past the back-solve -/

/-- The value `finish` puts: `va + vb` (`Xor`) or `va · vb` (`Mul`). -/
def arithVal (isXor : Bool) (va vb : E) : E := if isXor then va + vb else va * vb

/-- `finish`'s first read, of `aa`: the word, the count before, the `Mem`. -/
abbrev readA (x1 : Mem GPow) (aa : Nat) : E × Nat × Mem GPow := x1.read aa

/-- `finish`'s second read, of `ab`, after the first. -/
abbrev readB (x1 : Mem GPow) (aa ab : Nat) : E × Nat × Mem GPow := (readA x1 aa).2.2.read ab

/-- The value of `finish` from `x1`. -/
abbrev valOf (isXor : Bool) (x1 : Mem GPow) (aa ab : Nat) : E :=
  arithVal isXor (readA x1 aa).1 (readB x1 aa ab).1

/-- A read of a cell covers it first: covering it before changes nothing. -/
theorem read_ensure (x : Mem GPow) (a : Nat) : (x.ensure a).read a = x.read a := by
  have e : (x.ensure a).ensure a = x.ensure a := by
    unfold Mem.ensure
    by_cases h : x.used ≤ a
    · have h' : ¬ (x.grow a).used ≤ a := by simp [Mem.grow, Mem.reserve]
      simp only [h, h', ↓reduceIte]
    · simp only [h, ↓reduceIte]
  unfold Mem.read
  rw [e]

/-- **`finish` unfolded**: the two reads, the put, the bump, the pc one more. -/
theorem finish_eq (isXor : Bool) (x1 : Mem GPow) (r : ProverAsm.Model.Execute.Run) (aa ab ac : Nat) :
    finish isXor x1 r aa ab ac =
      ((readB x1 aa ab).2.2.put ac (valOf isXor x1 aa ab)).map
        fun x ↦ ((x.bump ac).2, { r with pc := r.pc + 1 }) := by
  unfold finish ProverAsm.Model.Execute.Mem.putCounted
  simp only [bind, Except.bind, pure, Except.pure, arithVal]
  cases (readB x1 aa ab).2.2.put ac _ <;> rfl

variable [Host]

/-! ## The cuts -/

/-- **At a cut of the body** entered at `m0` in `s0`: the loop in `s` (`On`), a `Step` from `s0`,
the fixed locals kept; the pc's `u32` (`20`), the program (`72`), the step count (`1232`) and the
bytecode count (`1264`) as at the entry. -/
structure XRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (s : LS) (m : MachineData) :
    Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  pc : WordAt m.dmem (c.slot 20) 4 s0.r.pc
  program : WordAt m.dmem (c.slot 72) 8 c.ph.program.toNat
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps
  count : WordAt m.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)

/-- **The op's facts the body keeps**: the three cells in range, the op the program's instruction,
the counts in range at the entry. -/
structure XOp (c : Ctx) (s0 : LS) (isXor : Bool) (a b cc : Nat) : Prop where
  ltA : s0.r.fp + a < maxCells
  ltB : s0.r.fp + b < maxCells
  ltC : s0.r.fp + cc < maxCells
  ins : OpIns (arithOp isXor a b cc) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)
  cnt : s0.mem.CountsLe ∧ s0.mem.counts ≤ 30 * s0.r.steps ∧
    (∀ i, s0.r.bytecodeCount i ≤ s0.r.steps + 1) ∧ s0.r.steps < ProverAsm.Model.Execute.maxSteps
  reads : ReadsFit s0.mem s0.r.steps 0

/-- **The model past the back-solve**: `runArith` is `finish` from `x1`, whose counts are the
entry's and whose unwritten reads fit. -/
def Solved (s0 : LS) (isXor : Bool) (a b cc : Nat) (x1 : Mem GPow) : Prop :=
  ProverAsm.Model.Execute.runArith isXor s0.mem s0.r a b cc =
      finish isXor x1 s0.r (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc) ∧
    x1.CountsLe ∧ x1.counts = s0.mem.counts ∧ ReadsFit x1 s0.r.steps 0

/-- The loop's run, the Keccak states, the steps, the rows and the lanes as at the entry. -/
def SameRun (s0 s : LS) : Prop :=
  s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk

/-- The op's tag in R15's low byte: `Xor`'s `0`, `Mul`'s `1`. -/
def TagR15 (isXor : Bool) (m : MachineData) : Prop :=
  (reg m .r15).setWidth 8 = if isXor then 0#8 else 1#8

/-- **At the first read**: the `Mem` `x1` past the back-solve; RBP and R14 `aa`, R12 and R13 `ab`,
R15 the tag; `ac` at `128(%rsp)` and `112(%rsp)`. The read is entered at its cover test (`5400`, `.LBB484_813`,
`ReadsAt`: RAX `used`) or, `aa` covered, past it (`5403`; `Mul`'s back-solve tests it itself). -/
structure AtReads (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  solved : Solved s0 isXor a b cc s.mem
  rbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + a)
  r14 : reg m .r14 = BitVec.ofNat 64 (s0.r.fp + a)
  r12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b)
  r13 : reg m .r13 = BitVec.ofNat 64 (s0.r.fp + b)
  tag : TagR15 isXor m
  c128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc)
  c112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)

/-- **The first read's entries**: its cover test (`5400`), RAX `used`; or past it (`5403`), `aa`
covered. -/
def ReadsAt (k : Nat) (s0 : LS) (a : Nat) (s : LS) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 5400) ∧ reg st.data .rax = BitVec.ofNat 64 s.mem.used) ∨
    (st.pc = Host.addrOf (k + 5403) ∧ s0.r.fp + a < s.mem.used)

/-- **At the value** (`5484`, `.LBB484_825`), past both reads of `x1`: `aa`'s word in
`96(%rsp)`, `104(%rsp)` and RBP, its count before at `448(%rsp)`; `ab`'s word in `48(%rsp)`,
`56(%rsp)` and RBX, its count before in R14; R15 the tag; `ac` at `128(%rsp)` and `112(%rsp)`. -/
structure AtValue (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (x1 : Mem GPow) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  solved : Solved s0 isXor a b cc x1
  mem : s.mem = (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.2
  a0 : WordAt m.dmem (c.slot 96) 8 (readA x1 (s0.r.fp + a)).1.c0.lane.toNat
  a1 : WordAt m.dmem (c.slot 104) 8 (readA x1 (s0.r.fp + a)).1.c1.lane.toNat
  a2 : reg m .rbp = BitVec.ofNat 64 (readA x1 (s0.r.fp + a)).1.c2.lane.toNat
  b0 : WordAt m.dmem (c.slot 48) 8 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).1.c0.lane.toNat
  b1 : WordAt m.dmem (c.slot 56) 8 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).1.c1.lane.toNat
  b2 : reg m .rbx = BitVec.ofNat 64 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).1.c2.lane.toNat
  cntA : WordAt m.dmem (c.slot 448) 8 (readA x1 (s0.r.fp + a)).2.1
  cntB : reg m .r14 = BitVec.ofNat 64 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1
  tag : TagR15 isXor m
  c128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc)
  c112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)

/-- **At the result's put** (`5549`, `.LBB484_829`), `ac` covered: the value `v` at
`1936(%rsp)`, `1944(%rsp)`, `1952(%rsp)` (the put's word) and in `96(%rsp)`, `104(%rsp)` and RBX
(the lookup's comparands); the reads' counts as at `AtValue`; R15 the tag. -/
structure AtPut (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (x1 : Mem GPow) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  solved : Solved s0 isXor a b cc x1
  mem : s.mem = ((readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.2).ensure (s0.r.fp + cc)
  used : s0.r.fp + cc < s.mem.used
  w0 : WordAt m.dmem (c.slot 1936) 8 (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)).c0.lane.toNat
  w1 : WordAt m.dmem (c.slot 1944) 8 (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)).c1.lane.toNat
  w2 : WordAt m.dmem (c.slot 1952) 8 (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)).c2.lane.toNat
  e0 : WordAt m.dmem (c.slot 96) 8 (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)).c0.lane.toNat
  e8 : WordAt m.dmem (c.slot 104) 8 (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)).c1.lane.toNat
  e16 : reg m .rbx = BitVec.ofNat 64 (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)).c2.lane.toNat
  cntA : WordAt m.dmem (c.slot 448) 8 (readA x1 (s0.r.fp + a)).2.1
  cntB : reg m .r14 = BitVec.ofNat 64 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1
  tag : TagR15 isXor m
  c128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc)
  c112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)

/-- **At the result's bump** (`5590`, `.LBB484_836`): the put done (`xp`), `ac` covered; RBP
`ac`, R12 its page, R13 its index in the page; the reads' counts; R15 the tag. -/
structure AtBump (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (x1 : Mem GPow) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  solved : Solved s0 isXor a b cc x1
  put : (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.2.put (s0.r.fp + cc)
    (valOf isXor x1 (s0.r.fp + a) (s0.r.fp + b)) = .ok s.mem
  used : s0.r.fp + cc < s.mem.used
  rbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + cc)
  r12 : reg m .r12 = BitVec.ofNat 64 ((s0.r.fp + cc) / 2 ^ 16)
  r13 : reg m .r13 = BitVec.ofNat 64 ((s0.r.fp + cc) % 2 ^ 16)
  cntA : WordAt m.dmem (c.slot 448) 8 (readA x1 (s0.r.fp + a)).2.1
  cntB : reg m .r14 = BitVec.ofNat 64 (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1
  tag : TagR15 isXor m

/-! ## The ends -/

/-- **An error exit of the body** (`7658`): `OpErr` of the op. -/
abbrev XErr (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool)
    (a b cc : Nat) (st : MachineState) : Prop :=
  OpErr c k s0 L (arithOp isXor a b cc) m0 st

/-- **At the back edge** (`5720`) past the row: the loop in `s'`, a `Step` from the entry, the
fixed locals kept; the `Mem` the bump of `ac` in `xp`, the run's pc one more, the step handed; EDI
the pc, the step count's slot. -/
def RowPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool)
    (a b cc : Nat) (xp : Mem GPow) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 5720) ∧ KeepsSlots c m0 st.data ∧
    ∃ s' : LS, On c s' L st.data ∧ Step c s0 s' [] m0 st.data ∧
      s'.mem = (xp.bump (s0.r.fp + cc)).2 ∧ s'.r = { s0.r with pc := s0.r.pc + 1 } ∧
      s'.ks = s0.ks ∧ s'.es = s0.es ++ [emitOf c.prog s0.mem s0.r (arithOp isXor a b cc)] ∧
      reg st.data .rdi = BitVec.ofNat 64 s0.r.pc ∧ WordAt st.data.dmem (c.slot 1232) 8 s0.r.steps

/-! ## The segments' obligations -/

/-- **The back-solve**: from `3342` as `BodyOk` gives it, the first read, the error exit (`Mul`'s
back-solve through zero, or its put's error), or a stop. -/
def BackOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (arithOp isXor a b cc) m0 →
    st.pc = Host.addrOf (k + 3342) → EntSt c s0 L m0 st.data →
    s0.r.fp + a < maxCells → s0.r.fp + b < maxCells → s0.r.fp + cc < maxCells →
    reg st.data .r14 = BitVec.ofNat 64 (s0.r.fp + a) →
    reg st.data .r13 = BitVec.ofNat 64 (s0.r.fp + b) →
    reg st.data .r8 = BitVec.ofNat 64 (s0.r.fp + cc) →
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ s, ReadsAt k s0 a s st' ∧ AtReads c s0 L m0 isXor a b cc s st'.data) ∨
      XErr c k s0 L m0 isXor a b cc st' ∨ FailStop (OpFails c s0 (arithOp isXor a b cc) ∧ c.Wide) st') st

/-- **The reads**: from the first read, the value, or a stop. -/
def ReadsOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 s (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 → ReadsAt k s0 a s st →
    AtReads c s0 L m0 isXor a b cc s st.data →
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 5484) ∧ ∃ s', AtValue c s0 L m0 isXor a b cc s.mem s' st'.data) ∨
      AllocAbort st') st

/-- **The value**: from the value's cut, the result's put, or a stop. -/
def ValueOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 x1 s m,
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 → AtValue c s0 L m0 isXor a b cc x1 s m →
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 5549) ∧ ∃ s', AtPut c s0 L m0 isXor a b cc x1 s' st'.data) ∨
      AllocAbort st') ⟨m, Host.addrOf (k + 5484)⟩

/-- **The put**: from the result's put, its bump, the error exit (the put failing), or a stop. -/
def PutOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 x1 s m,
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 → AtPut c s0 L m0 isXor a b cc x1 s m →
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 5590) ∧ ∃ s', AtBump c s0 L m0 isXor a b cc x1 s' st'.data) ∨
      XErr c k s0 L m0 isXor a b cc st' ∨ FailStop (OpFails c s0 (arithOp isXor a b cc) ∧ c.Wide) st') ⟨m, Host.addrOf (k + 5549)⟩

/-- **The row**: from the result's bump, the back edge with the step's row pushed, or a stop. -/
def RowOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 x1 s m,
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (arithOp isXor a b cc) m0 →
    AtBump c s0 L m0 isXor a b cc x1 s m →
    Eventually (step1 Host.exe) (fun st' ↦
      RowPost c k s0 L m0 isXor a b cc s.mem st' ∨ AllocAbort st') ⟨m, Host.addrOf (k + 5590)⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
