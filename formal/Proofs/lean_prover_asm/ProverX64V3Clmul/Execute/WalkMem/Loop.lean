module

public import ProverAsm.Model.Segments.SizesBy
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.WalkMem.Acc
public import ProverX64V3Clmul.Execute.WalkMem.Model
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn

/-!
# `walk::<Mem>`'s loop (x86-64): its invariant, its states, its pieces

The loop's head `.LBB484_1` (directive 126) holds `LoopInv`: the loop's state `s` (`On`, the head's
registers `HeadRegs`), the run since the entry (`Acc`), the model's walk from `s` the rest of the
walk from the start (`Rel`), and the step limit `L` in its slot (`LimitOk`).

A pass from the head's state `s0` (`Pass`: not halting, not stopping, under the limit) runs through
these states, each a predicate on the machine:

- `TopSt s0 i`: at the hint loop's body (`.LBB484_27`, 249), the list's first `i` hints run;
- `HintSt s0 i`: at hint handler `t`'s entry (`jtTarget 0 t`), the list's `i`th hint, `HintPre`;
- `NextSt s0 i`: at the hint loop's next hint (`.LBB484_26`, 242), the first `i + 1` hints run;
- `DispSt s0`: at the op's dispatch (`.LBB484_544`, 3251), every hint run;
- `OpSt s0`: at op handler `t`'s entry (`jtTarget 2 t`), `OpPre` from the op's state (`opFrom`);
- `BackSt s0`: at the back edge `.LBB484_856` (5720), the op run;
- `HeadSt n`: at the head, `LoopInv` with `n` steps.

The exits: `ExitSt` at the halt's or the stop's write-back (`.LBB484_1075`, 7396, or
`.LBB484_1073`, 7390), the model's walk returning; `ErrSt` at the error exit (`.LBB484_1099`, 7658),
the result an error and the model's walk failing; `Ret`, returned with `WalkMemRet`.

The loop's own code is the obligations `Pieces` (the prologue, the head, the hint loop's body and
next hint, the dispatch, the back edge, the write-back, the error exit); the handlers' are `HandlerOk`. `walk_spec` chains
them into `WalkMemRetSpecIn`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan Stop ExecError RHint Op Fault HintList runHint runOp walk
  walkEmits walkHead hintStep maxSteps emitOf PlanWF)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (RunAt StreamAt runBytes walkResBytes ErrAt ErrIs)

@[expose] public section

/-! ## The invariant -/

/-- **The model's walk from the loop's state** is the rest of the walk from the start: its result
the same; the steps handed so far and from here the start's and the walk's. -/
def Rel (c : Ctx) (a : Start) (s : LS) : Prop :=
  walk c.plan c.stop s.ks s.mem s.r = walk c.plan c.stop a.x0.2.2 a.x0.1 a.x0.2.1 ∧
    a.es0 ++ walkEmits c.plan c.prog c.stop a.x0.2.2 a.x0.1 a.x0.2.1 =
      s.es ++ walkEmits c.plan c.prog c.stop s.ks s.mem s.r

/-- **The walk's stops**: a failed allocation, or, where the model's walk fails and `W` holds, any allocation failure's entry. -/
abbrev WStop [Kraken.Labels] (W : Prop) (c : Ctx) (a : Start) : MachineState → Prop :=
  ProverX64V3Clmul.Runtime.FailStop ((∃ e, walk c.plan c.stop a.x0.2.2 a.x0.1 a.x0.2.1 = .error e) ∧ W)

/-- The step limit `L` (`max(steps, MAX_STEPS)` from the entry) against the step count: the
head's test `steps == L` is the model's `MAX_STEPS ≤ steps`. -/
def LimitOk (L steps : Nat) : Prop := maxSteps ≤ L ∧ steps ≤ L ∧ (steps < L → L = maxSteps)

/-- A cell index is a `u32`. -/
theorem u32_of_cell {n : Nat} (h : n < ProverAsm.Model.Execute.maxCells) : n < 2 ^ 32 :=
  Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide))

/-- **The loop's invariant at its head** (`.LBB484_1`). -/
structure LoopInv [Host] (c : Ctx) (a : Start) (L : Nat) (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  regs : HeadRegs c s.r m
  acc : Acc c a s [] m
  rel : Rel c a s
  lim : LimitOk L s.r.steps
  pcLt : s.r.pc < 2 ^ 32
  fpLt : s.r.fp < ProverAsm.Model.Execute.maxCells
  wf : PlanWF c.plan
  ins : InsMatch c.plan c.prog
  cnt : CountsOk s.mem s.r
  /-- The cells' and the pcs' counts are the steps handed so far's (the rows' counts). -/
  rows : s.mem.cnt = esCnt s.es ∧ s.r.bytecodeCount = esBc s.es
  streams : StreamsOk c.plan c.stop s.r
  sizes : ProverAsm.Model.Segments.SizesBy (s.mem, s.r, s.ks)

/-- **A pass from the head's state `s0`**: the head's tests passed, the pc's words in place. -/
structure Pass (c : Ctx) (a : Start) (L : Nat) (s0 : LS) : Prop where
  pcAt : c.pc = some s0.r.pc
  rel : Rel c a s0
  head : walkHead c.plan s0.r = .ok false
  notReached : c.plan.reached c.stop s0.r = false
  lim : s0.r.steps < L ∧ L = maxSteps
  pcLt : s0.r.pc < c.plan.prog.size
  fpLt : s0.r.fp < ProverAsm.Model.Execute.maxCells
  wf : PlanWF c.plan
  ins : InsMatch c.plan c.prog
  cnt : CountsOk s0.mem s0.r
  rows : s0.mem.cnt = esCnt s0.es ∧ s0.r.bytecodeCount = esBc s0.es
  streams : StreamsOk c.plan c.stop s0.r
  sizes : ProverAsm.Model.Segments.SizesBy (s0.mem, s0.r, s0.ks)

/-- The hint loop's pointers are the pc's list's: its hints at `hp`, its streams' indices from
`sp`. -/
def ListPtrs (c : Ctx) (pc : Nat) (hp sp : BitVec 64) : Prop :=
  0 < c.ph.atv pc ∧ hp = c.ph.lhp (c.ph.atv pc - 1) ∧
    sp = c.ph.streams + BitVec.ofNat 64 (4 * c.ph.lfirst (c.ph.atv pc - 1))

/-- The pass keeps the steps, the Keccak steps and the rows' headers. -/
def Same (s0 s : LS) : Prop := s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk

/-! ## The states of a pass -/

section
variable [Host] (k : Nat) (c : Ctx) (a : Start) (L : Nat)

/-- **At the loop's head** with `n` steps. -/
def HeadSt (n : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 126) ∧ ∃ s : LS, LoopInv c a L s st.data ∧ s.r.steps = n

/-- **At hint handler `hintTag h`'s entry**, the `i`th hint `(h, sid)` of the pc's list `l`, the
first `i` run from `s0` to `s`. -/
def HintSt (s0 : LS) (i : Nat) (st : MachineState) : Prop :=
  ∃ (s : LS) (l : HintList) (hp sp : BitVec 64) (h : RHint) (sid : Nat) (hi : i < l.hints.length),
    Pass c a L s0 ∧ c.plan.lists s0.r.pc = some l ∧ l.hints[i] = (h, sid) ∧
    hintsUpTo l.hints i s0.mem s0.r = .ok (s.mem, s.r) ∧ Same s0 s ∧ ListPtrs c s0.r.pc hp sp ∧
    HintPre c s L i l.hints.length hp sp h sid st.data ∧ Acc c a s [] st.data ∧
    st.pc = Host.addrOf (k + jtTarget 0 (hintTag h))

/-- **At the hint loop's body** (`.LBB484_27`), the first `i` hints of the pc's list `l` run from
`s0` to `s`: RDX `i`, RBP the `Mem`; the hint loop's locals but the index (which the body writes). -/
def TopSt (s0 : LS) (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 249) ∧
  ∃ (s : LS) (l : HintList) (hp sp : BitVec 64), i < l.hints.length ∧
    Pass c a L s0 ∧ c.plan.lists s0.r.pc = some l ∧
    hintsUpTo l.hints i s0.mem s0.r = .ok (s.mem, s.r) ∧ Same s0 s ∧
    ListPtrs c s0.r.pc hp sp ∧ On c s L st.data ∧
    IterLocals c s0.r.pc s0.r.steps s0.r.fp st.data.dmem ∧
    WordAt st.data.dmem (c.slot 1016) 8 l.hints.length ∧ WordAt st.data.dmem (c.slot 744) 8 hp.toNat ∧
    WordAt st.data.dmem (c.slot 968) 8 sp.toNat ∧ reg st.data .rdx = BitVec.ofNat 64 i ∧
    reg st.data .rbp = c.ma ∧ Acc c a s [] st.data

/-- **At the hint loop's next hint** (`.LBB484_26`), the first `i + 1` hints of the pc's list `l`
run from `s0` to `s`. -/
def NextSt (s0 : LS) (i : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 242) ∧
  ∃ (s : LS) (l : HintList) (hp sp : BitVec 64), i < l.hints.length ∧
    Pass c a L s0 ∧ c.plan.lists s0.r.pc = some l ∧
    hintsUpTo l.hints (i + 1) s0.mem s0.r = .ok (s.mem, s.r) ∧ Same s0 s ∧
    ListPtrs c s0.r.pc hp sp ∧ On c s L st.data ∧
    IterLocals c s0.r.pc s0.r.steps s0.r.fp st.data.dmem ∧
    HintLoop c i l.hints.length hp sp st.data.dmem ∧ Acc c a s [] st.data

/-- **At the op's dispatch** (`.LBB484_544`), every hint of the pc run from `s0` to `s`; RBP the
`Mem`. -/
def DispSt (s0 : LS) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 3251) ∧
  ∃ s : LS, Pass c a L s0 ∧ (c.plan.hintsAt s0.r.pc).foldlM hintStep (s0.mem, s0.r) = .ok (s.mem, s.r) ∧
    Same s0 s ∧ On c s L st.data ∧ IterLocals c s0.r.pc s0.r.steps s0.r.fp st.data.dmem ∧
    reg st.data .rbp = c.ma ∧ Acc c a s [] st.data

/-- **At op handler `opTag op`'s entry**: the hints of the pc run from `s0` to `(m1, r1)`, the op
`op` the pc's, the loop in `s`, the op's state (`opFrom`). -/
def OpSt (s0 : LS) (st : MachineState) : Prop :=
  ∃ (s : LS) (m1 : Mem GPow) (r1 : Run) (op : Op), Pass c a L s0 ∧
    (c.plan.hintsAt s0.r.pc).foldlM hintStep (s0.mem, s0.r) = .ok (m1, r1) ∧
    c.plan.prog[r1.pc]! = op ∧ (s.mem, s.r) = opFrom m1 r1 ∧ s.ks = s0.ks ∧ s.es = s0.es ∧
    OpPre c s L op st.data ∧ Acc c a s [] st.data ∧
    st.pc = Host.addrOf (k + jtTarget 2 (opTag op))

/-- **At the back edge** (`.LBB484_856`): the pass from `s0` run, the loop in `s` but for the step
count (`s0`'s plus one at the head); EDI the pass's pc, the step count's slot `s0`'s. -/
def BackSt (s0 : LS) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 5720) ∧
  ∃ s : LS, Pass c a L s0 ∧ Rel c a { s with r := { s.r with steps := s0.r.steps + 1 } } ∧
    On c s L st.data ∧ Acc c a s [] st.data ∧ reg st.data .rdi = BitVec.ofNat 64 s0.r.pc ∧
    s.r.pc = s0.r.pc + 1 ∧ s.r.fp < ProverAsm.Model.Execute.maxCells ∧
    WordAt st.data.dmem (c.slot 1232) 8 s0.r.steps ∧
    CountsOk s.mem { s.r with steps := s0.r.steps + 1 } ∧
    (s.mem.cnt = esCnt s.es ∧ s.r.bytecodeCount = esBc s.es) ∧ s.r.streams.size = s0.r.streams.size ∧
    ProverAsm.Model.Segments.SizesBy (s.mem, { s.r with steps := s0.r.steps + 1 }, s.ks)

/-- **At the halt's or the stop's write-back**: the model's walk from the loop's state `s` returns
`b` there, handing nothing more, the step count a `u64`; at `.LBB484_1075` (7396) EDX the pc,
EAX `fp`, RCX the step count,
R14 the `Run`, BL `b`; or at `.LBB484_1073` (7390), the stop `Stop::At` reached, RCX the step
count. -/
def ExitSt (st : MachineState) : Prop :=
  ∃ (s : LS) (b : Bool), On c s L st.data ∧ Acc c a s [] st.data ∧ Rel c a s ∧
    CountsOk s.mem s.r ∧ (s.mem.cnt = esCnt s.es ∧ s.r.bytecodeCount = esBc s.es) ∧
    walk c.plan c.stop s.ks s.mem s.r = .ok (b, s.mem, s.r, s.ks) ∧
    walkEmits c.plan c.prog c.stop s.ks s.mem s.r = [] ∧ s.r.pc < 2 ^ 32 ∧ s.r.fp < 2 ^ 32 ∧
    s.r.steps < 2 ^ 64 ∧ reg st.data .rcx = BitVec.ofNat 64 s.r.steps ∧
    ((st.pc = Host.addrOf (k + 7396) ∧ reg st.data .rdx = BitVec.ofNat 64 s.r.pc ∧
        (reg st.data .rax).setWidth 32 = BitVec.ofNat 32 s.r.fp ∧ reg st.data .r14 = c.ra ∧
        (reg st.data .rbx).setWidth 8 = (if b then 1#8 else 0#8)) ∨
      (st.pc = Host.addrOf (k + 7390) ∧ b = true ∧ ∃ q n, c.stop = .at s.r.pc q n))

/-- **At the error exit** (`.LBB484_1099`): the result an error owning `eb`, none of the loop's
blocks, the model's walk failing with that error (`ErrIs`). -/
def ErrSt (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7658) ∧
  ∃ (s : LS) (eb : List Region), On c s L st.data ∧ Acc c a s eb st.data ∧
    ErrAt st.data.dmem c.res eb ∧
    (∃ e, walk c.plan c.stop a.x0.2.2 a.x0.1 a.x0.2.1 = .error e ∧ ErrIs st.data.dmem c.res e) ∧
    ∀ b ∈ eb, b ∉ s.blocks

/-- **Returned** from the walk, `WalkMemRet` holding. -/
def Ret (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    WalkMemRet c.K c.rt c.S a.σ0 c.plan c.prog a.x0 a.es0 c.stop a.bl0 c.m0 st.data

end

/-! ## The loop's own code -/

/-- **The loop's own code**, its code at `k`: from each state the next, or a stop (`WStop W`).

- `entry`: the prologue, from the walk's entry to the head, the context and start the entry's;
- `head`: the head's tests: the halt or the stop (the write-back), the error exits, or a pass's
  first state (the hint loop's body, or the dispatch where the pc has no hints), its pc's words in
  place (`Ctx.pc`);
- `top`: the hint loop's body to the hint's handler;
- `next`: the hint loop's next hint, or the dispatch;
- `disp`: the dispatch to the op's handler;
- `back`: the back edge to the head, the step counted;
- `exit`: the write-back, the run's parts back in place, returned;
- `err`: the error exit, the taken parts freed, returned. -/
structure Pieces [Host] (W : Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) (k : Nat) : Prop where
  entry : ∀ σ plan prog x es stop bl tb m, WalkIn stop x → WalkMemPre K rt S σ plan prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ ∃ (c : Ctx) (L : Nat),
      c.K = K ∧ c.rt = rt ∧ c.S = S ∧ c.m0 = m ∧ c.plan = plan ∧ c.prog = prog ∧ c.stop = stop ∧
      HeadSt k c ⟨σ, x, es, bl, tb⟩ L x.2.1.steps st) ⟨m, Host.addrOf k⟩
  head : ∀ (c : Ctx) a L n st, c.K = K → c.rt = rt → c.S = S → HeadSt k c a L n st →
    Eventually (step1 Host.exe) (fun st ↦ ExitSt k (c.withPc none) a L st ∨
      ErrSt k (c.withPc none) a L st ∨ WStop W c a st ∨
      ∃ s0 : LS, s0.r.steps = n ∧ (TopSt k (c.withPc (some s0.r.pc)) a L s0 0 st ∨
        DispSt k (c.withPc (some s0.r.pc)) a L s0 st)) st
  top : ∀ (c : Ctx) a L s0 i st, c.K = K → c.rt = rt → c.S = S → TopSt k c a L s0 i st →
    Eventually (step1 Host.exe) (fun st ↦ HintSt k c a L s0 i st ∨ WStop W c a st) st
  next : ∀ (c : Ctx) a L s0 i st, c.K = K → c.rt = rt → c.S = S → NextSt k c a L s0 i st →
    Eventually (step1 Host.exe)
      (fun st ↦ TopSt k c a L s0 (i + 1) st ∨ DispSt k c a L s0 st ∨ WStop W c a st) st
  disp : ∀ (c : Ctx) a L s0 st, c.K = K → c.rt = rt → c.S = S → DispSt k c a L s0 st →
    Eventually (step1 Host.exe) (fun st ↦ OpSt k c a L s0 st ∨ WStop W c a st) st
  back : ∀ (c : Ctx) a L s0 st, c.K = K → c.rt = rt → c.S = S → BackSt k c a L s0 st →
    Eventually (step1 Host.exe) (fun st ↦ HeadSt k c a L (s0.r.steps + 1) st ∨ WStop W c a st) st
  exit : ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ExitSt k c a L st →
    Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ WStop W c a st) st
  err : ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ErrSt k c a L st →
    Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ WStop W c a st) st

end

end ProverX64V3Clmul.Execute.WalkMem
