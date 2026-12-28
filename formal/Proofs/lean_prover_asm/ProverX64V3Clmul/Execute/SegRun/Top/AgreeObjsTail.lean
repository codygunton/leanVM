module

public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Run
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.CutsTail
public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `segments::run`'s cuts (x86-64): the objects held where memory agrees

`ObjsHeld.agree`: the objects hold `w` in `d'` where `d'` agrees with `d` on what they read
(`ObjsFoot`): the `Mem`'s, the `Run`'s and the steps' `Vec`'s bytes, the objects' blocks `bl`, the
plan's shared reads (`K.reads`), `TABLE`'s memory and the links' static empty group (its control
bytes, at the address the `Mem` holds at `696` when its mask at `704` is `0`). Each part by its own
agreement
(`MemHeld.agree`, `RunAt.agree`, `K.entries_frame`, `RowSetAt.agree`, `K.held_move`); an element of
a `Vec` lies in its block (`vec_elem_in`).

`RunEnv.agree`, `ArgsEnv.agree`: the callees' environment where `d'` keeps `d`'s memory mapped and
agrees with it on the read-only data the environment reads (`RunFoot`, `ArgsFoot`): the plan's
shared reads, `TABLE`, the `Mem`'s plan word at `728`, the walk's read-only data (`roData`), the
hints' constants (`ConstByte`), the vtable's word, the error strings, the constant pools,
hashbrown's `RawTable::NEW` and the 16-byte constants of `Prediction::args`. The stack's facts do
not move:
`c.virt d'` has `c.virt d`'s registers.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.ExecOnce (runRoData)
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)
public section
variable [Host] {c : Ctx}
/-- An area stays an area where memory stays mapped. -/
theorem Area.kept {σ : RtState} {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Area c σ d a n)
    (hk : Kept d d') : Area c σ d' a n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2.1, h.2.2.1, h.2.2.2⟩
end
end ProverX64V3Clmul.Execute.SegRun.Top
