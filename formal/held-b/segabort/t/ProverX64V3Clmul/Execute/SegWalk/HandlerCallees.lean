module

public import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverX64V3Clmul.Execute.SegWalk.Handlers
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Link.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Find.Run
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Inv.Proof
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.GrowOne.Run
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Leaves
public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverX64V3Clmul.Execute.FormatRun
public import ProverX64V3Clmul.Execute.PopFail.Spec
public import ProverX64V3Clmul.Hints.Placed
public import ProverX64V3Clmul.Hash.OverContract
public import ProverX64V3Clmul.Hash.CacheContract
public import ProverX64V3Clmul.Hash.LinksSpec
import ProverAsm.Heavy

/-!
# `walk::<Segment>` under a run (x86-64): the handlers' callees, from their code

`CalleeCode`: the callees' code, placed. `handlerCallees`: from it, all the contracts that the handlers take (`HandlerCallees`), under a run that loses no byte
(a claim's). `bounded_dlog`'s contract stays a hypothesis here: it depends on how the run shares `TABLE` (`Worker`, `once_dlog_E`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints ProverAsm.Runtime.X64.GrowOneCopies
open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)

@[expose] public section

/-- **The callees' code is placed.** -/
structure CalleeCode [Host] : Prop where
  errNew : ∃ k, Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k
  over : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentOver.code k
  overRehash : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code k
  spread : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentSpread.code k
  cacheInsert : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k
  cacheRehash : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code k
  find : ∃ k, Placed ProverX64V3Clmul.Execute.GPowFind.code k
  readK : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentClosure17.code k
  link : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentLink.code k
  linksRehash : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k
  heapBase : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsSegment2.code k
  pop : ∃ k, Placed ProverX64V3Clmul.Execute.StreamPop.code k
  alloc : ∃ k, Placed ProverX64V3Clmul.Std.AllocGlobal.code k
  inv : ∃ k, Placed ProverX64V3Clmul.Field.F64Inv.code k
  frobenius : ∃ k, Placed ProverX64V3Clmul.Field.Gf264Frobenius.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k
  pend : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code k
  event : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k
  fixup : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsFixupGrowOne.code k
  chunks : ∃ k, Placed ProverX64V3Clmul.Execute.TraceDrowGrowOne.code k
  lanes : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne2.code k
  u32 : ∃ k, Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k
  format : ProverAsm.Runtime.X64.Fmt.FmtPlaced
  keccak : Keccak.LeafCode
  /-- The linked image's alignment of `place_value`'s constant. -/
  align : (addrOf ".LCPI195_0").toNat % 32 = 0

end

public section

variable [Host] {E : RunCfg} {S D T : Nat}

/-- **The links' `reserve_rehash`** under the run. -/
theorem linksRehashFor (hE : E.Ok) {k kc : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k) (hc : Placed ProverX64V3Clmul.Std.AllocGlobal.code kc)
    (hT : E.rt.budget + 184 ≤ T) : Callee.Link.LinksRehashFor E (2 ^ 32) T := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 112 := ⟨T - 112, by omega⟩
  exact ProverX64V3Clmul.Hash.linksRehash_for hp hE (((ProverX64V3Clmul.HashCap.fallible_alloc hc hE (fun σ ↦ hE.mallocFn (Nat.le_refl _) σ)
    (hE.memsetFn (Nat.le_refl _)) (by omega)).mono (by decide)).weaken fun _ h ↦ have a := ProverX64V3Clmul.Runtime.AllocAbort.of_stop h; hE.stop _ a.1 a.2) (fun σ n ↦ hE.freeFn (by omega) σ n) (hE.memmoveFn (by omega))

/-- **The handlers' callees meet their contracts** under the run, with `S + 568` bytes of stack or more, given `bounded_dlog`'s from `D` on, `160` bytes less. -/
theorem handlerCallees (hE : E.Ok) (hF : E.Full) (C : CalleeCode) (dlog : ∀ T, D ≤ T → BoundedDlogE E E.rt T) (hS : E.rt.budget + 720 ≤ S)
    (hT : S + 568 ≤ T) (hD : D + 160 ≤ T) :
    HandlerCallees E E.rt T := by
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, ⟨k4, h4⟩, ⟨k5, h5⟩, ⟨k6, h6⟩, ⟨k7, h7⟩, ⟨k8, h8⟩, ⟨k9, h9⟩, ⟨k10, h10⟩, ⟨k11, h11⟩, ⟨k12, h12⟩, ⟨k13, h13⟩, ⟨k14, h14⟩, ⟨k15, h15⟩,
    ⟨k16, h16⟩, ⟨k17, h17⟩, ⟨k18, h18⟩, ⟨k19, h19⟩, ⟨k20, h20⟩, ⟨k21, h21⟩, ⟨k22, h22⟩, h23, h24, h25⟩ := C
  have pend : ∀ T, S ≤ T → GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 E.rt T := fun T h ↦ (pendGrow_L hE hF h17 h16 (by omega)).toE
  have event : ∀ T, S ≤ T → GrowOneE E eventGrowOneSym 32 8 E.rt T := fun T h ↦ (eventGrow_L hE hF h18 h16 (by omega)).toE
  have chunks : ∀ T, S ≤ T → GrowOneE E RowKit.drowChunksSym 24 8 E.rt T := fun T h ↦ (chunksGrow_L hE hF h20 h16 (by omega)).toE
  have u32 : ∀ T, S ≤ T → GrowOneL E u32GrowOneLabel 4 4 E.rt T := fun T h ↦ u32Grow_L hE hF h22 h16 (by omega)
  have over : ∀ T, S ≤ T → OverE E E.rt T := fun T h ↦ ProverX64V3Clmul.Hash.segmentOver_E hE h2 h3 h13 (by omega)
  have ci : ∀ T, S ≤ T → CacheInsertE E E.rt T := fun T h ↦ ProverX64V3Clmul.Hash.cacheInsert_E hE hF h5 h6 h13 (by omega)
  have find : ∀ T, D + 80 ≤ T → FindE E E.rt T := fun T h ↦ by
    obtain ⟨U, rfl⟩ : ∃ U, T = U + 80 := ⟨T - 80, by omega⟩
    exact find_E hE h7 (dlog U (by omega))
  have errNew : ∀ T, S + 144 ≤ T → ExecErrorNewE E E.rt T := fun T h ↦ by
    obtain ⟨U, rfl⟩ : ∃ U, T = U + 144 := ⟨T - 144, by omega⟩
    exact ErrNew.execErrorNew_E h1 hE (by omega) fun σ ↦ FormatRun.siteFormat_E h23 hE (by omega) (by omega) σ
  have keccak := Keccak.keccakLeaves (S := S + 144) hE hF h24 h25 (by omega) errNew (fun T h ↦ chunks T (by omega)) T (by omega)
  exact {
    errNew := errNew T (by omega)
    over := over T (by omega)
    spread := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 160 := ⟨T - 160, by omega⟩
      exact Spread.spread_E hE hF h4 (by omega) (over U (by omega)) (event U (by omega)) (u32 U (by omega)).toE
    cacheInsert := ci T (by omega)
    find := find T (by omega)
    readK := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 96 := ⟨T - 96, by omega⟩
      exact ReadK.readK_E hE h8 (over U (by omega)) (pend U (by omega))
    link := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 64 := ⟨T - 64, by omega⟩
      exact Callee.Link.link_E h9 hE (over U (by omega)) (linksRehashFor hE h10 h13 (by omega)) (u32 U (by omega))
    heapBase := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 80 := ⟨T - 80, by omega⟩
      exact HeapBase.heap_base_spec h11 hE (over U (by omega)) (event U (by omega)) (find U (by omega)) (ci U (by omega))
    dlog := dlog T (by omega)
    pop := pop_E hE h12
    popFail := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 304 := ⟨T - 304, by omega⟩
      exact PopFail.popFail_E h12 hE (FormatRun.formatInner_E h23 hE (by omega) (by omega))
    inv := invE hE h14 h15
    pend := pend T (by omega)
    event := event T (by omega)
    fixup := (fixupGrow_L hE hF h19 h16 (by omega)).toE
    chunks := chunks T (by omega)
    lanes := (lanesGrow_L hE hF h21 h16 (by omega)).toE
    keccakInput := keccak.input
    keccakFault := keccak.fault
    placeValue := keccak.place
    shuntNext := keccak.next
    krowPushMut := keccak.push
    budget := by omega
    popStack := Nat.le_trans (show Pop.popFrame + 8 ≤ 720 by decide) (by omega)
    invStack := Nat.le_trans (show Field.Inv.invStack ≤ 720 by decide) (by omega) }

end

#guard_axioms handlerCallees

end ProverX64V3Clmul.Execute.SegWalk
