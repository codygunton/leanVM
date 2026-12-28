module

public import ProverX64V3Clmul.Execute.SegWalk.Handlers
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Link.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Find.Run
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Inv.Proof
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Spec
public import ProverX64V3Clmul.Execute.ErrNew.Spec
public import ProverX64V3Clmul.Hash.OverContract
public import ProverX64V3Clmul.Hash.CacheContract
public import ProverX64V3Clmul.Hash.LinksSpec
import ProverAsm.Heavy

/-!
# `walk::<Segment>` under a run (x86-64): the handlers' callees, from their code

`CalleeCode`: the callees' code, placed. `LeafCallees`: the callees that this module takes as given, with every stack from `S` on. `handlerCallees`: from both, all the
contracts that the handlers take (`HandlerCallees`), with `296` more bytes of stack.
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

/-- **The callees taken as given**, with every stack from `S` on. -/
structure LeafCallees [Host] (E : RunCfg) (S : Nat) : Prop where
  fmt : ∀ T, S ≤ T → ∀ σ, ErrNew.SiteFormatFn E.Stp E E.rt T σ
  dlog : ∀ T, S ≤ T → BoundedDlogE E E.rt T
  popFail : ∀ T, S ≤ T → PopFailE E E.rt T
  pend : ∀ T, S ≤ T → GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 E.rt T
  event : ∀ T, S ≤ T → GrowOneE E eventGrowOneSym 32 8 E.rt T
  fixup : ∀ T, S ≤ T → GrowOneE E fixupGrowOneSym 12 4 E.rt T
  chunks : ∀ T, S ≤ T → GrowOneE E RowKit.drowChunksSym 24 8 E.rt T
  lanes : ∀ T, S ≤ T → GrowOneE E lanesGrowOneSym 200 8 E.rt T
  u32 : ∀ T, S ≤ T → GrowOneL E u32GrowOneLabel 4 4 E.rt T
  keccakInput : ∀ T, S ≤ T → Keccak.KeccakInputE E E.rt T
  keccakFault : ∀ T, S ≤ T → Keccak.KeccakFaultE E E.rt T
  placeValue : ∀ T, S ≤ T → Keccak.PlaceValueE E E.rt T
  shuntNext : ∀ T, S ≤ T → Keccak.ShuntNextE E E.rt T
  krowPushMut : ∀ T, S ≤ T → Keccak.KrowPushMutE E E.rt T
  popStack : Pop.popFrame + 8 ≤ S
  invStack : Field.Inv.invStack ≤ S

end

public section

variable [Host] {E : RunCfg} {S T : Nat}

/-- **The links' `reserve_rehash`** under the run. -/
theorem linksRehashFor (hE : E.Ok) {k kc : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k) (hc : Placed ProverX64V3Clmul.Std.AllocGlobal.code kc)
    (hT : E.rt.budget + 184 ≤ T) : Callee.Link.LinksRehashFor E (2 ^ 32) T := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 112 := ⟨T - 112, by omega⟩
  exact ProverX64V3Clmul.Hash.linksRehash_for hp hE (((ProverX64V3Clmul.HashCap.fallible_alloc hc hE (fun σ ↦ hE.mallocFn (Nat.le_refl _) σ)
    (hE.memsetFn (Nat.le_refl _)) (by omega)).mono (by decide)).weaken hE.stop) (fun σ n ↦ hE.freeFn (by omega) σ n) (hE.memmoveFn (by omega))

/-- **The handlers' callees meet their contracts** under the run, with `S + 296` bytes of stack or more. -/
theorem handlerCallees (hE : E.Ok) (hF : E.Full) (C : CalleeCode) (L : LeafCallees E S) (hS : E.rt.budget + 360 ≤ S) (hT : S + 296 ≤ T) :
    HandlerCallees E E.rt T := by
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, ⟨k4, h4⟩, ⟨k5, h5⟩, ⟨k6, h6⟩, ⟨k7, h7⟩, ⟨k8, h8⟩, ⟨k9, h9⟩, ⟨k10, h10⟩, ⟨k11, h11⟩, ⟨k12, h12⟩, ⟨k13, h13⟩, ⟨k14, h14⟩, ⟨k15, h15⟩⟩ := C
  have over : ∀ T, S ≤ T → OverE E E.rt T := fun T h ↦ ProverX64V3Clmul.Hash.segmentOver_E hE h2 h3 h13 (by omega)
  have ci : ∀ T, S ≤ T → CacheInsertE E E.rt T := fun T h ↦ ProverX64V3Clmul.Hash.cacheInsert_E hE hF h5 h6 h13 (by omega)
  have find : ∀ T, S + 80 ≤ T → FindE E E.rt T := fun T h ↦ by
    obtain ⟨U, rfl⟩ : ∃ U, T = U + 80 := ⟨T - 80, by omega⟩
    exact find_E hE h7 (L.dlog U (by omega))
  exact {
    errNew := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 144 := ⟨T - 144, by omega⟩
      exact ErrNew.execErrorNew_E h1 hE (by omega) (L.fmt U (by omega))
    over := over T (by omega)
    spread := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 160 := ⟨T - 160, by omega⟩
      exact Spread.spread_E hE hF h4 (by omega) (over U (by omega)) (L.event U (by omega)) (L.u32 U (by omega)).toE
    cacheInsert := ci T (by omega)
    find := find T (by omega)
    readK := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 96 := ⟨T - 96, by omega⟩
      exact ReadK.readK_E hE h8 (over U (by omega)) (L.pend U (by omega))
    link := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 64 := ⟨T - 64, by omega⟩
      exact Callee.Link.link_E h9 hE (over U (by omega)) (linksRehashFor hE h10 h13 (by omega)) (L.u32 U (by omega))
    heapBase := by
      obtain ⟨U, rfl⟩ : ∃ U, T = U + 80 := ⟨T - 80, by omega⟩
      exact HeapBase.heap_base_spec h11 hE (over U (by omega)) (L.event U (by omega)) (find U (by omega)) (ci U (by omega))
    dlog := L.dlog T (by omega)
    pop := pop_E hE h12
    popFail := L.popFail T (by omega)
    inv := invE hE h14 h15
    pend := L.pend T (by omega)
    event := L.event T (by omega)
    fixup := L.fixup T (by omega)
    chunks := L.chunks T (by omega)
    lanes := L.lanes T (by omega)
    keccakInput := L.keccakInput T (by omega)
    keccakFault := L.keccakFault T (by omega)
    placeValue := L.placeValue T (by omega)
    shuntNext := L.shuntNext T (by omega)
    krowPushMut := L.krowPushMut T (by omega)
    budget := by omega
    popStack := Nat.le_trans L.popStack (by omega)
    invStack := Nat.le_trans L.invStack (by omega) }

end

#guard_axioms handlerCallees

end ProverX64V3Clmul.Execute.SegWalk
