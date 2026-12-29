module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.StateDef

/-!
# The shared reads of `walk::<Segment>`: their laws

`WalkKit.Shared d pl ga plan g` (`SegRun/Worker/Contract.lean`) keeps abstract how the plan at `pl`
and the g-power table at `ga` lie in memory; it reads only `K.reads` (`shared_frame`). The loop
needs them concrete: the plan's layout (`PlanAt`, the hints' and ops' fields by `LK`'s encodings),
the ranges of it the loop reads among `K.reads`, the g-power table's header and blocks (`GPowAt`).

`SharedLaws K LK`, as `HeapLaws K LK` (`Loop/Heap.lean`), says the abstract and the concrete agree:

- `shared_plan`: the plan's layout `ph`, the ranges the loop reads (`PlanRange`, each pc's list at
  `lpOf ph`) not wrapping and among the shared reads;
- `shared_gpow`: the g-power table's header (`GPowAt`, its invariant), its blocks `K.gBlocks`, the
  table and its blocks pairwise apart, none empty, among the shared reads;
- `gBlocks_frame`: the blocks named from the shared reads alone.

The prologue takes them from `Shared` (`entry_piece`). A concrete kit whose `Shared` is these facts
satisfies them by construction: the worker's kit proves them.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (PlanHdr PlanAt)

@[expose] public section

/-- **Each pc's hint list's pointers in the layout `ph`**: the hints (`ph.lhp`) and their streams'
indices (`streams + 4 first`) of the list `at[pc] - 1`. -/
def lpOf (ph : PlanHdr) (pc : Nat) : BitVec 64 × BitVec 64 :=
  (ph.lhp (ph.atv pc - 1), ph.streams + BitVec.ofNat 64 (4 * ph.lfirst (ph.atv pc - 1)))

/-- The g-power table's regions: its header, its blocks. -/
def gpowRegions (ga : BitVec 64) (gh : GPowHdr) (g : GPow) : List Region :=
  (ga, gpowBytes) :: gh.blocks g

/-- **The laws of the shared reads**: `Shared` gives the plan's layout and the g-power table's,
both among the shared reads. -/
structure SharedLaws (K : WalkKit GPow) (LK : LoopKit) : Prop where
  shared_plan : ∀ d pl ga plan g, K.Shared d pl ga plan g → ∃ ph : PlanHdr,
    PlanAt LK.HintAt LK.OpAt d pl ph plan ∧
    (∀ c : Ctx, c.pl = pl → c.ph = ph → c.plan = plan → c.lp = lpOf ph →
      ∀ q, PlanRange c q → NoWrap q.1 q.2 ∧ ∀ j < q.2, K.reads (q.1 + BitVec.ofNat 64 j)) ∧
    RefsOk K.reads d (lpOf ph) plan
  shared_gpow : ∀ d pl ga plan g, K.Shared d pl ga plan g → ∃ gh : GPowHdr,
    GPowAt d ga gh g ∧ g.Inv ∧ gh.blocks g = K.gBlocks d ga g ∧ Disjoint (gpowRegions ga gh g) ∧
    (∀ b ∈ gh.blocks g, 0 < b.2) ∧ ∀ r ∈ gpowRegions ga gh g, ∀ p, InRange r.1 r.2 p → K.reads p
  gBlocks_frame : ∀ d d' ga g, (∀ p, K.reads p → d'.get? p = d.get? p) →
    K.gBlocks d' ga g = K.gBlocks d ga g

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
