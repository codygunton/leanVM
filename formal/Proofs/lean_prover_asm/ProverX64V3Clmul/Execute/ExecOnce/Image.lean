module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.WalkMem.BridgeDef
public import ProverX64V3Clmul.Field.Inv.Call

/-!
# `segments::run`'s precondition from the linked image and the caller's state

`SegRunPre` mixes three kinds of fact:

- what the linked image's read-only data holds (`SegRunImage`): the walk's jump tables and
  constants (`JtAt`, `WalkConsts`, `KECCAK`'s tables and `place_value`'s pools among them), the
  hints' lookups, `FROBENIUS` and `TABLE`'s closure's vtable, the strings `ExecError::new` reads,
  `segments::run`'s pools (`runRoData`) and its other read-only objects (`SegRunRoAt`), and the
  layout facts between labels (`ConstsOffTable`, the static group apart from the seeds' pool).
  These hold in any memory that agrees on their regions (`segRunImageRegions`) and keeps the
  mapped bytes (`SegRunImage.of_agree`), so a caller that takes them at its entry keeps them to
  the call;
- where those regions lie at the call (`SegRunPlaced`): data memory off the call's stack, none of
  them the runtime's, written by the run or a dispatch, or `TABLE`'s;
- the caller's state (`SegRunCaller`): the runtime, the registers, the objects, the plan, the
  pool, `TABLE`.

`SegRunPre.of_image` builds the precondition from the three. Its caller, `execute_once` at
`segments::run`'s call, owes `SegRunImage` (from the image's read-only data, carried from its
entry), `SegRunPlaced` and `SegRunCaller` (from its state at the call).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM LeanVM.Parameters LeanVM.Semantics

open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)

@[expose] public section

/-! ## The image's read-only data -/

/-- **The read-only data `segments::run` and its callees read**, as memory `d` holds it. -/
structure SegRunImage [Host] (d : DataMem) : Prop where
  jt : ∀ k, Placed ExecuteMem.code k → JtAt d k
  wconsts : WalkConsts d
  lookups : ∀ l ∈ lookupLabels, BytesAt d (addrOf l) Field.Inv.spillBytes ∧ (addrOf l).toNat % 16 = 0
  frob : Field.Inv.FrobeniusAt d (addrOf Field.Inv.frobLabel)
  vtable : VtableAt d
  constsOffTable : ConstsOffTable
  errBytes : ErrBytesAt d
  runRo : ∀ t ∈ runRoData, ProverAsm.Statement.TableDataAt d t
  segRo : SegRunRoAt d
  groupPool : Apart (addrOf SegRun.Args.emptyGroupLabel) 16 (addrOf SegRun.Args.seedsPoolLabel) 16
  /-- The segment workers' constant pools. Producer: the image's read-only data, with the other
  fields at `execute_once`'s entry (EtKeyStatics). -/
  segPools : SegWalk.SegPoolsAt d

end

end ProverX64V3Clmul.Execute.ExecOnce
