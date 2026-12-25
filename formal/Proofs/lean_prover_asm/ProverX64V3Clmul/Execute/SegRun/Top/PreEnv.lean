module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts

/-!
# `segments::run`'s cuts (x86-64): the callees' environment from the precondition

At a cut that holds `segments::run`'s precondition on the current memory (`Head.pre`, `Ready.pre`,
on `Ctx.virt`), what `Prediction::args`' calls need beyond their registers (`ArgsEnv`) is the
precondition's read-only objects (`SegRunPre.segRo`): `ArgsEnv.of_pre`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)

@[expose] public section

/-- **`Prediction::args`' environment from `segments::run`'s precondition** on the memory `d`:
hashbrown's empty `RawTable`, the constants and the static group apart from the seeds' pool
(`SegRunPre.segRo`). -/
theorem ArgsEnv.of_pre [Host] {c : Ctx} {σ : RtState} {x es bl tb} {d : DataMem}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    ArgsEnv c σ d where
  table := h.segRoArea (r := (addrOf emptyTableLabel, 32))
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  tableWords := h.segRo.1.2.1
  consts q hq :=
    ⟨h.segRoArea (r := (addrOf q.1, 16))
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))),
      (h.segRo.1.2.2.1 q hq).1, (h.segRo.1.2.2.1 q hq).2⟩
  groupPool := h.segRo.2.2

end

end ProverX64V3Clmul.Execute.SegRun.Top
