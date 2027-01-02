import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Heavy

/-!
# The pool at `prove_execution`'s entry, by any names of it

`pool_shared` says that the entry has some names of the pool with all that the build asks. A row of `prove_execution` speaks of each names that `AtProveExecution` allows. `entry_named`: these have the same clauses, as one memory shows one pool (`PoolNames`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (PoolAtStart)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp pool' wp' cell tb : BitVec 64} {sc sc' : Scratches} {d : DataMem}

/-- **Two names of one pool of `T` threads**: the addresses are the same where there is a pool, and so is each worker's scratch. -/
structure PoolNames (T : Nat) (pool wp pool' wp' : BitVec 64) (sc sc' : Scratches) : Prop where
  pool : 2 ≤ T → pool = pool' ∧ wp = wp'
  off : sc.off = sc'.off
  tbs : ∀ i < T, sc.tbs i = sc'.tbs i
  lines : ∀ i < T, sc.lines i = sc'.lines i

omit [Kraken.Labels] in
/-- The line of a scratch is in its cell. -/
theorem scratchAt_line {c : BitVec 64} {l l' : BitVec 64 × Nat} (h : ScratchAt d c l) (h' : ScratchAt d c l') : l = l' :=
  Prod.ext (BitVec.eq_of_toNat_eq (h.2.2.1.2.symm.trans h'.2.2.1.2)) (h.2.1.2.symm.trans h'.2.1.2)

/-- **One memory shows one pool**, set up or not. -/
theorem poolNames_of {cold cold' : Option Nat} {T' : Nat} (h : PoolAtStart cold σ T pool wp cell sc d) (h' : PoolAtStart cold' σ T' pool' wp' cell sc' d) (ho : sc.off = sc'.off)
    (hu : ∀ n, cold = some n → PoolUninit d) (hu' : ∀ n, cold' = some n → PoolUninit d) : T = T' ∧ PoolNames T pool wp pool' wp' sc sc' := by
  have hT : T = T' ∧ (2 ≤ T → pool = pool' ∧ wp = wp') := by
    match cold, cold', h, h' with
    | none, none, h, h' => exact ⟨(ready_unique h h').1, (ready_unique h h').2.1⟩
    | none, some n, h, h' =>
      obtain ⟨-, -, -, -, -, -, (h1 : 1 ≤ T)⟩ := id h.1.1
      have h2 : ¬ 2 ≤ T := fun h2 ↦ ready_not_uninit h h2 (hu' n rfl)
      have := h'.1
      exact ⟨by omega, fun h ↦ absurd h h2⟩
    | some n, none, h, h' =>
      obtain ⟨-, -, -, -, -, -, (h1 : 1 ≤ T')⟩ := id h'.1.1
      have h2 : ¬ 2 ≤ T' := fun h2 ↦ ready_not_uninit h' h2 (hu n rfl)
      have := h.1
      exact ⟨by omega, fun h ↦ by omega⟩
    | some n, some n', h, h' =>
      have := h.1
      have := h'.1
      exact ⟨by omega, fun h ↦ by omega⟩
  obtain ⟨rfl, hp⟩ := hT
  have ht : ∀ i < T, sc.tbs i = sc'.tbs i := fun i hi ↦ (h.tls i hi).2.2.2.2.1.symm.trans (h'.tls i hi).2.2.2.2.1
  refine ⟨rfl, hp, ho, ht, fun i hi ↦ scratchAt_line (h.tls i hi).1 ?_⟩
  rw [ht i hi, ho]
  exact (h'.tls i hi).1

omit [Kraken.Labels] in
theorem PoolNames.symm (h : PoolNames T pool wp pool' wp' sc sc') : PoolNames T pool' wp' pool wp sc' sc :=
  ⟨fun h2 ↦ ⟨(h.pool h2).1.symm, (h.pool h2).2.symm⟩, h.off.symm, fun i hi ↦ (h.tbs i hi).symm, fun i hi ↦ (h.lines i hi).symm⟩

omit [Kraken.Labels] in
theorem PoolNames.mem (h : PoolNames T pool wp pool' wp' sc sc') {q : BitVec 64} (hq : PoolMem pool wp T d q) : PoolMem pool' wp' T d q := by
  obtain ⟨e1, e2⟩ := h.pool hq.1
  rwa [← e1, ← e2]

omit [Kraken.Labels] in
theorem PoolNames.regions (h : PoolNames T pool wp pool' wp' sc sc') : sc.regions T = sc'.regions T := by
  unfold Scratches.regions
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun i hi ↦ by rw [h.tbs i (List.mem_range.1 hi), h.lines i (List.mem_range.1 hi), h.off]]

omit [Kraken.Labels] in
theorem PoolNames.blocks (h : PoolNames T pool wp pool' wp' sc sc') : sc.blocks T = sc'.blocks T :=
  List.map_congr_left fun i hi ↦ by rw [h.lines i (List.mem_range.1 hi)]

theorem PoolNames.word (h : PoolNames T pool wp pool' wp' sc sc') {i : Nat} (hi : i < T) {q : BitVec 64} (hq : ThreadWord sc.tbs i q) : ThreadWord sc'.tbs i q := by
  unfold ThreadWord at hq ⊢
  rwa [← h.tbs i hi]

theorem PoolNames.tlsByte (h : PoolNames T pool wp pool' wp' sc sc') {i : Nat} (hi : i < T) {q : BitVec 64} (hq : TlsByte sc i q) : TlsByte sc' i q := by
  refine hq.imp (fun hq ↦ ?_) (h.word hi)
  rwa [← h.tbs i hi, ← h.off]

theorem PoolNames.start (h : PoolNames T pool wp pool' wp' sc sc') {q : BitVec 64} (hq : StartMem σ T sc.tbs q) : StartMem σ T sc'.tbs q := by
  unfold StartMem at hq ⊢
  rcases hq with ⟨i, h0, hi, hq⟩ | hq
  · rw [h.tbs i hi] at hq
    exact .inl ⟨i, h0, hi, hq⟩
  · exact .inr hq

theorem PoolNames.late (h : PoolNames T pool wp pool' wp' sc sc') {q : BitVec 64} (hq : LateMem σ T sc.tbs q) : LateMem σ T sc'.tbs q := by
  refine hq.imp h.start fun ⟨i, h0, hi, hq⟩ ↦ ⟨i, h0, hi, ?_⟩
  rwa [← h.tbs i hi]

theorem PoolNames.shared (h : PoolNames T pool wp pool' wp' sc sc') {q : BitVec 64} (hq : Shared σ T pool wp cell sc d q) : Shared σ T pool' wp' cell sc' d q := by
  rcases hq with (hq | hq) | ⟨i, hi, hq⟩ | ⟨h2, hq⟩
  · exact .inl (.inl (h.mem hq))
  · exact .inl (.inr hq)
  · refine .inr (.inl ⟨i, hi, hq.imp (fun h1 ↦ ?_) fun hq ↦ ?_⟩)
    · obtain ⟨h2, h0, h3, h4⟩ := h1
      rw [(h.pool h2).2] at h3 h4
      exact ⟨h2, h0, h3, h4⟩
    · rwa [← h.tbs i hi]
  · exact .inr (.inr ⟨h2, h.start hq⟩)

theorem PoolNames.startApart (h : PoolNames T pool wp pool' wp' sc sc') (hs : StartApart σ T sc.tbs) : StartApart σ T sc'.tbs :=
  ⟨fun q hq w hw ↦ by rw [← h.tbs w hw]; exact hs.1 q (h.symm.start hq) w hw, fun w h0 hw ↦ by rw [← h.tbs w hw]; exact hs.2 w h0 hw⟩

theorem PoolNames.places (h : PoolNames T pool wp pool' wp' sc sc') (h0 : 0 < T) (hs : PoolPlaces σ T pool wp cell sc d) : PoolPlaces σ T pool' wp' cell sc' d where
  start := h.startApart hs.start
  lines := fun i hi q hq ↦ by
    rw [← h.lines i hi] at hq
    exact ⟨fun hx ↦ (hs.lines i hi q hq).1 (h.symm.mem hx), (hs.lines i hi q hq).2⟩
  cells := fun i hi0 hi q hq ↦ by
    rw [← h.tbs i hi, ← h.off] at hq
    rw [← h.tbs 0 h0]
    exact hs.cells i hi0 hi q hq
  words := fun i hi0 hi q hq ↦ by
    rw [← h.tbs 0 h0]
    exact hs.words i hi0 hi q (h.symm.tlsByte hi hq)

theorem PoolNames.placed (h : PoolNames T pool wp pool' wp' sc sc') (hs : PoolPlaced σ T pool wp cell sc d) : PoolPlaced σ T pool' wp' cell sc' d where
  scratch := fun q hq ↦ h.regions ▸ hs.scratch q (h.symm.shared hq)
  starts := fun h2 ↦ h.startApart (hs.starts h2)
  tables := fun i hi q hq ↦ hs.tables i hi q (h.symm.tlsByte hi hq)
  buffers := fun q hq ↦ ⟨fun hx ↦ (hs.buffers q hq).1 (h.symm.shared hx), h.regions ▸ (hs.buffers q hq).2⟩

theorem PoolNames.block (h : PoolNames T pool wp pool' wp' sc sc') {b : BitVec 64 × Nat} (hb : WarmBlock σ T pool wp sc d b) : WarmBlock σ T pool' wp' sc' d b := by
  rcases hb with ⟨h2, hb⟩ | ⟨i, hi, hb⟩ | hb
  · rw [(h.pool h2).1, (h.pool h2).2] at hb
    exact .inl ⟨h2, hb⟩
  · exact .inr (.inl ⟨i, hi, h.lines i hi ▸ hb⟩)
  · exact .inr (.inr hb)

/-- **What a warm call holds does not depend on the names.** -/
theorem PoolNames.hold (h : PoolNames T pool wp pool' wp' sc sc') : warmHold σ tb T pool wp sc d = warmHold σ tb T pool' wp' sc' d := by
  have hb : WarmBlock σ T pool wp sc d = WarmBlock σ T pool' wp' sc' d := funext fun b ↦ propext ⟨h.block, h.symm.block⟩
  have hf : WarmFlat tb T sc = WarmFlat tb T sc' := funext fun q ↦ propext
    ⟨fun hq ↦ hq.imp_right (.imp_right (.imp_right fun ⟨i, hi, hq⟩ ↦ ⟨i, hi, h.tlsByte hi hq⟩)), fun hq ↦ hq.imp_right (.imp_right (.imp_right fun ⟨i, hi, hq⟩ ↦ ⟨i, hi, h.symm.tlsByte hi hq⟩))⟩
  unfold warmHold
  rw [hb, hf]

theorem given_uninit {rt : Runtime} {off : Nat} {bl : List HeapBlock} {mx : MachineData} {cold : Option Nat} (h : PoolGiven rt σ tb off bl mx sc cold) : ∀ n, cold = some n → PoolUninit mx.dmem := by
  rintro n rfl
  obtain ⟨-, _, -, hc, -⟩ := h
  exact hc.once

end

variable [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {S S' : Nat} {tb cell : BitVec 64} {off n unit : Nat} {σs σ0 σ : RtState} {ms m0 mx : MachineData} {Z H : BitVec 64 → Prop} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks} {ρ : Nat}
  {cold : Option Nat} {T : Nat} {pool wp : BitVec 64} {sc : Scratches}

/-- **`pool_shared` for the names that the entry has.** -/
theorem entry_named [CallShape] (h : SharedEntry XR rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (hpath : addrOf hrkPathError ≠ 0) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (W : WarmBaseAt cold σ mx tb off S' 0 (fun _ ↦ False) 0 0 T pool wp cell sc) (G : PoolGiven rt σ tb off bl mx sc cold) :
    GPowTablesAt σ mx.dmem ∧ ProveExecutionHeldPre (warmHold σ tb T pool wp sc mx.dmem) callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx ∧
      (2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem) ∧ PoolPlaced σ T pool wp cell sc mx.dmem := by
  obtain ⟨cold', T', pool', wp', sc', W', h1, h2, h3, G', h4⟩ := pool_shared h himg hZ hu hpath ht
  obtain ⟨rfl, N⟩ := poolNames_of W.poolReady W'.poolReady (W.offEq.trans W'.offEq.symm) (given_uninit G) (given_uninit G')
  exact ⟨h1, by rw [N.hold]; exact h2, fun hT ↦ N.symm.places (by omega) (h3 hT), N.symm.placed h4⟩

#guard_axioms entry_named

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
