module

public import Elf.X64.Sym.Cfg.Cut
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Segments.DispatchRows
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.Preserve
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Trace.CountRows
public import ProverAsm.Model.Trace.Counts
public import ProverAsm.Model.Trace.Equiv
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Worker.Pools
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Hints.Contract

/-!
# `segments::run`'s tail (x86-64): its cuts

The tail (directive 4693, `.LBB485_756`) frees what the dispatch still holds, puts the g-power table
back into the `Mem` and goes on: `continue 'loops` after a merged dispatch, the return with
`Ok(false)` after a failed one. `Top.Tail` and `Top.Again` do not say enough for it:

- the tail frees every block of the function's own, so the cut must name them all (`Carry.own`:
  the outputs' `Vec`, the pages', the bounds', the prediction's three, the table's, `frame1`'s
  buffer); a block it does not name would stay live, against `Sofar.swap`;
- `frame1`'s buffer may still be live at `continue` (its flag, the byte at `R + 7`, is `0`), so
  there `Sofar` is about the objects' blocks and the buffer (`AgainAt.base`);
- the code sets the low byte of RBP only (`movb $1, %bpl`);
- after a failed dispatch the caller drops the `Run` and the steps' `Vec` too, so the objects hold
  some state there too (`TailAt.out`).

`TailAt` and `AgainAt` are the two cuts with these facts, `Carry` the ones the whole dispatch keeps;
`StatOff` is what a later pass needs of `TABLE` and of the pool's environment beside `Sofar`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Dispatch RunSegs SegsCountRows reach segmentCount execDriver segMachine)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt TableMem)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre runRoData segRunRoRegions segRunImageRegions)
open ProverX64V3Clmul.Execute.WalkMem (CountsOk)
open ProverX64V3Clmul.Execute.SegRun (outBytes)
@[expose] public section
/-- **What a pass keeps off `TABLE` and off the pool's memory** beside `Sofar`, `TABLE` at `tb`, memory
`d`:

- `image`: the read-only image, the plan's shared reads and its first word are not `TABLE`'s and hold
  what they held at the entry;
- `writes`: no dispatch writes the read-only regions `statRegions`;
- `noRead`: the pool's environment reads none of them but the constant pools.

Producer: `Sofar` (`image`, `dispOff`), `StatOff.of_sofar`. -/
structure StatOff [Kraken.Labels] (c : Ctx) (tb : Option GPowHdr) (d : DataMem) : Prop where
  image : ∀ q, InRegions segRunImageRegions q ∨ c.K.reads q ∨ InRange c.pl 8 q →
    ¬ TableMem tb q ∧ d.get? q = c.m0.dmem.get? q
  writes : ∀ q, InRegions statRegions q → ¬ c.E.writes (c.virt d) q
  noRead : ∀ q, InRegions (segRunRoRegions ++ SegWalk.segPoolRegions) q → ¬ c.E.reads (c.virt d) q
/-- **A pass's merged dispatch keeps the counts' facts** (the model): from the pass's dispatch start
`yp` with the steps `es` to `w`, the counts in range and the steps' with the segments' rows appended
(`GoOk`'s first two fields; the others follow, `DispatchCounts.go`). Asked of a pass (`Pass`), not of
any prediction: a segment starts with its predicted arguments' counts in memory, which are the serial
run's only if `predict` made them and the tests before the dispatch hold. Proved in `Leave.Counts`
(`dispatchCounts_of_entry`). -/
def DispatchCounts [Kraken.Labels] (c : Ctx) : Prop :=
  ∀ (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat) (yp w s' : WalkState GPow) (gs : List SegOut)
    (rows : List ProverAsm.Model.Trace.CountRow) (es : List ProverAsm.Model.Trace.Emit),
    Pass c s t p n v → yp = (execDriver c.plan).prepare v (reach p n) → GoOk c yp es →
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w) →
    SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s'
      (fun _ ↦ 0) rows → CountsOk w.1 w.2.1 ∧
        w.1.cnt = ProverAsm.Model.Trace.esCnt (es ++ rows.map (·.emit)) ∧
        w.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc (es ++ rows.map (·.emit))
/-- **What a dispatch carries for the tail**, from the outputs' `Vec`'s allocation on, beside the cuts,
memory `d`, the runtime at `σ`: the callees' environment; the model's facts at the dispatch's start
`yp`; the `Run`'s bytecode counts as many as the program's ops; the function's own blocks `own`, exactly the ones the
tail frees or puts back, `frame1`'s buffer `buf` and the blocks `obl` the outputs own (none left at the
tail), pairwise apart and apart from the objects' `bl`.

A step keeps it that keeps the frame's words `Hdrs.At` and `BufAt` name, the blocks of the table and
what `StatOff` speaks of; one that drops outputs shrinks `obl`. -/
structure Carry [Host] (c : Ctx) (yp : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (bl own buf obl : List Region) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) : Prop where
  env : RunEnv c σ tb d
  off : StatOff c tb d
  go : GoOk c yp es
  len : WordAt d (c.ra + 40#64) 8 c.plan.prog.size
  flag : BufAt c buf d
  own : ∃ h : Hdrs, h.At c yp.1.g d ∧
    (∀ b, b ∈ own ↔ b ∈ h.vecs ∨ b ∈ h.hg.blocks yp.1.g ∨ b ∈ buf ∨ b ∈ obl) ∧
    Disjoint (bl ++ (h.vecs ++ (h.hg.blocks yp.1.g ++ (buf ++ obl))))
/-- **The tail (4693, `.LBB485_756`)**: the dispatch is over, the `Mem` with the placeholder table,
the real one at `R + 1744`. BPL is `0` after a failed dispatch, the objects then holding some state
the caller drops; `1` after a merged one, the objects holding the merged state `w` with the segments'
steps `es''` appended. -/
structure TailAt [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own buf : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4693 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  into : Carry c yp (c.es0 ++ es') bl own buf [] σ tb st.data.dmem
  out : ((reg st.data .rbp).setWidth 8 = 0#8 ∧ Failed c p n yp ∧
      ∃ w es'', ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es'') bl) ∨
    ((reg st.data .rbp).setWidth 8 = 1#8 ∧ ∃ w es'', Dispatch (segMachine c.plan) p
      (Pass.bs n c.threads) yp (some w) ∧ ObjsHeld c σ tb st.data.dmem w
        (c.es0 ++ es' ++ es'') bl ∧
      ∃ s' gs rows, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
        SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s'
          (fun _ ↦ 0) rows ∧ es'' = rows.map (·.emit))
/-- **`continue 'loops` (1589 and 4753)** at the model's `s`: the test of `frame1`'s buffer's flag,
the buffer `buf` still the function's (at 1589 its pointer in R12, at 4753 at `R + 48`);
`segments::run`'s precondition at `s` on the current memory, for the objects' blocks `bl`. -/
structure AgainAt [Host] (c : Ctx) (i : Nat) (s : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) (bl buf : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  site : i = 1589 ∨ i = 4753
  base : Base c i σ (bl ++ buf) tb st
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads s (c.es0 ++ es') bl tb
    (c.virt st.data.dmem)
  off : StatOff c tb st.data.dmem
  slots : ∃ it, HeadSlots c it st.data.dmem
  cont : Cont c s
  contE : ContE c s es'
  flag : BufAt c buf st.data.dmem
  ptr : i = 1589 → ∀ b ∈ buf, reg st.data .r12 = b.1
  disj : Disjoint (bl ++ buf)
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
