module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts

/-!
# `segments::run`'s serial part (x86-64): the prediction dropped, `continue 'loops`

`DropPred` (directive 1545, `.LBB485_185`) is where every test of part (a) that fails after
`predict` built its prediction meets: the qualification (a1, directives 1100-1115), a checked
iteration's start or arguments (a2, `.LBB485_181`), `unseen_is_empty` (a2, `.LBB485_184`). The code
from there drops the prediction's three `Vec`s (`at2.cursors` at `R + 328`, `dcur` at `R + 360`,
`args` at `R + 384`, each freed when its capacity is not `0`) and goes to `Again` (1589), which
goes on with the loop's head at `v` (`continue 'loops`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk Loops prep execDriver)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- **`DropPred` (1545, `.LBB485_185`)**: `continue 'loops` next from `v` (`Cont c v`), the objects
holding `v` with the steps `es0 ++ es'`, owning `bl`; the prediction `p` at `R + 328` (`PredAt`,
its arguments `ArgsAt` at `R + 384`) still live: the function's own live blocks `own` are its three
`Vec`s' and `frame1`'s buffer `fb` (a block exactly when the flag at `R + 7` is `0`, its pointer at
`R + 48`); `Head`'s slots and precondition for `v`. -/
structure DropPred [Host] (c : Ctx) (v : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 1545 σ (bl ++ own) tb st
  cont : Cont c v
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads v (c.es0 ++ es') bl tb
    (c.virt st.data.dmem)
  slots : ∃ it, HeadSlots c it st.data.dmem
  pred : ∃ (p : Prediction Arg) (hc hd ha : VecHdr) (fb : List Region), PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    own = hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ fb ∧
    ∃ f, WordAt st.data.dmem (c.R + 7#64) 1 f ∧
      (f = 0 → ∃ b : Region, fb = [b] ∧ WordAt st.data.dmem (c.R + 48#64) 8 b.1.toNat) ∧
      (f ≠ 0 → fb = [])
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  ownApart : Disjoint (bl ++ own)

end

/-- **`continue 'loops` keeps the continuation**: a pass from `s` whose walk stopped at `t` and
whose tests left it at `v` (`prep` to `.exit (.cont v)`) goes on from `v`. -/
public theorem cont_of_prep [Kraken.Labels] (c : Ctx) {s t v : WalkState GPow}
    (hc : Cont c s) (hw : Walk (execDriver c.plan).toInterp .first s (.ok (true, t)))
    (hp : prep (execDriver c.plan) c.threads t (.exit (.cont v))) : Cont c v :=
  fun r hr => hc r (Loops.cont hw ⟨_, hp, rfl⟩ hr)

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
