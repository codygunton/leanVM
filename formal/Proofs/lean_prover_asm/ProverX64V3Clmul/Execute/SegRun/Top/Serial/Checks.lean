module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassRows
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep

/-!
# `segments::run`'s serial part (x86-64): the cut between a1 and a2

Part (a) is proved in two halves that meet at `Checks k` (directive 1123, `.LBB485_134`), the head
of `for k in 3..=FIRST` (`segments.rs:233`):

- a1 (`Head` to `Checks 3`, `Again`, `Ret`): the walk to `Stop::First`, the walks to iterations 1
  and 2, `frame1`, `predict` and the qualification;
- a2 (`Checks k` to `Checks (k + 1)`, `Ready`, `Again`, `Ret`): iteration `k`'s walk, its start
  and arguments checked, then after iteration `FIRST` the bounds, `unseen_is_empty`, `reserve`
  and `grow_to`.

At `Checks k` the pass from `Head` at `s` walked to `t` (`Stop::First`), predicted `p` (the loop
at `p.pc`, its stream `p.stream` of `n` entries), qualified it, and checked iterations `3..k`; the
objects hold `u`. The rest of the pass is the model's `checks` from `k` on (`rest`). The frame
holds the prediction (`PredAt` at `R + 328`, its arguments at `R + 384`), the segment count
(`72`), `n` (`112`), `n - 6` (`480`), `reach` (`256`), the `Stop::At` template's first word
(`128`, also XMM0's low lane: the tag `2` and the pc), and `frame1`'s buffer (the flag at `7`,
the pointer at `48`). The registers: R14 `k`, R12 the stream, R13 the `Run`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk Prediction Arg prep checks qualifies segmentCount reach
  execDriver firstIter streamLen)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- **`Checks k` (1123, `.LBB485_134`)**: iteration `k`'s check next (`3 ≤ k ≤ FIRST`). From
`Head` at `s`: `walk` stopped at `t`; the prediction `p` of the loop at `t`'s pc, whose stream has
`n` entries, qualified (`qual`); every outcome `q` of the checks from `k` on, from `u`, is one of
`prep` from `t` (`rest`). The objects hold `u` with the steps `es0 ++ es'`, owning `bl`; the
function's own live blocks `own`: the prediction's three `Vec`s and `frame1`'s buffer `fb` (a
block exactly when the flag at `R + 7` is `0`, its pointer at `R + 48`). `rows`: the steps `es'` are the rows of the pass so far; `site`: the pool's state. -/
structure Checks [Host] (c : Ctx) (k : Nat) (s t u : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 1123 σ (bl ++ own) tb st
  k3 : 3 ≤ k
  kFirst : k ≤ firstIter
  walk : Walk (execDriver c.plan).toInterp .first s (.ok (true, t))
  cont : Cont c s
  rows : PassRows c s t u es'
  site : PoolAt c σ tb (bl ++ own) st.data.dmem
  rest : ∀ q, checks (execDriver c.plan) p (kReady (execDriver c.plan) c.threads n p)
    (List.range' k (firstIter + 1 - k)) u q → prep (execDriver c.plan) c.threads t q
  pc : p.pc = (execDriver c.plan).pc t
  mark : (execDriver (T := GPow) c.plan).mark p.pc = some p.stream
  nLen : n = streamLen t p.stream
  qual : ∃ nf0 heap0, nf0 ≤ p.at2.nextFree ∧ qualifies p n nf0 heap0 (segmentCount n c.threads)
    (execDriver (T := GPow) c.plan).maxCells = true
  /-- With `qualifies`' reserve: `n < 2 ^ 32`. -/
  stride : 0 < p.stride
  argsFit : ArgsFit p (Pass.bs n c.threads)
  curs : min p.at2.cursors.length p.dcur.length < 2 ^ 60
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads u (c.es0 ++ es') bl tb
    (c.virt st.data.dmem)
  slots : ∃ it, HeadSlots c it st.data.dmem
  pred : ∃ hc hd ha fb, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    own = hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ fb ∧
    ∃ f, WordAt st.data.dmem (c.R + 7#64) 1 f ∧
      (f = 0 → ∃ b : Region, fb = [b] ∧ WordAt st.data.dmem (c.R + 48#64) 8 b.1.toNat) ∧
      (f ≠ 0 → fb = [])
  segs : WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  nWord : WordAt st.data.dmem (c.R + 112#64) 8 n
  n6 : WordAt st.data.dmem (c.R + 480#64) 8 (n - 6)
  reach : WordAt st.data.dmem (c.R + 256#64) 8 (reach p n)
  stop : WordAt st.data.dmem (c.R + 128#64) 8 (2 + 2 ^ 32 * p.pc)
  xmm0 : NativeRustcX64.Sym.lane64 (st.data.zmms.get512 .mm0) 0 = BitVec.ofNat 64 (2 + 2 ^ 32 * p.pc)
  r14 : reg st.data .r14 = BitVec.ofNat 64 k
  r12 : reg st.data .r12 = BitVec.ofNat 64 p.stream
  r13 : reg st.data .r13 = c.ra
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  ownApart : Disjoint (bl ++ own)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
