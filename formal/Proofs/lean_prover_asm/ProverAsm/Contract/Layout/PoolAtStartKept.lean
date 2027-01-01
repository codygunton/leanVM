module

public import ProverAsm.Contract.Layout.PoolAtStart
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Heavy

/-!
# `PoolAtStart` in another memory

`PoolAtStart.of_agree`: a change of memory that keeps what the pool reads keeps it, as `PoolReady.of_agree` for a pool
that is ready.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

variable [Kraken.Labels] {cold : Option Nat} {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {d d' : DataMem}

/-- With two workers or more the pool is ready. -/
theorem PoolAtStart.warm (h : PoolAtStart cold σ T pool wp cell sc d) (hT : 2 ≤ T) : PoolReady σ T pool wp cell sc d :=
    by
  obtain rfl := h.two hT
  exact h

/-- The dispatcher's `WORKER_ID` is `0`. -/
theorem PoolAtStart.worker (h : PoolAtStart cold σ T pool wp cell sc d) : ProverAsm.Runtime.WordAt d cell 8 0 := by
  cases cold with
  | none => exact h.1.2.2.1
  | some n => exact h.2.2.1

/-- **The statics that a dispatch reads** are data memory. -/
theorem PoolAtStart.static_mapped (h : PoolAtStart cold σ T pool wp cell sc d) {q : BitVec 64}
    (hq : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) : (d.get? q).isSome := by
  rcases hq with hq | hq | hq | hq
  · exact BarFix.mapped (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.topo) hq
  · exact BarFix.mapped h.mapped hq
  · exact BarFix.mapped h.worker.1 hq
  · exact BarFix.mapped h.noPanic.1 hq

/-- One worker's scratch depends on its own block and line. -/
theorem tlsScratch_one {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} :
    TlsScratch σ 1 tbs off lines d ↔ TlsScratch σ 1 (fun _ ↦ tbs 0) off (fun _ ↦ lines 0) d := by
  constructor <;>
  · intro h i hi
    obtain rfl : i = 0 := by omega
    obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h 0 Nat.one_pos
    refine ⟨h1, h2, fun j hj hne ↦ absurd (show 0 = j by omega) hne, h4, h5, fun p hp ↦ ⟨(h6 p hp).1, (h6 p hp).2.1,
        fun j hj ↦ ?_⟩, h7⟩
    obtain rfl : j = 0 := by omega
    exact (h6 p hp).2.2 0 Nat.one_pos

/-- **It survives** a change of memory that keeps the mapped bytes that a dispatch reads and the mapped memory but the
runtime's own, to a runtime with the same threads and live blocks that owns only what it owned or was unmapped. -/
theorem PoolAtStart.of_agree (h : PoolAtStart cold σ T pool wp cell sc d) (hthr : SameThreads σ σ')
    (hla : LiveApart σ d)
    (hla' : LiveApart σ' d') (hk : KeptOff σ.own d d')
    (hag : ∀ q, PoolReads pool wp T cell sc.tbs sc.off d q → (d.get? q).isSome → d'.get? q = d.get? q)
    (hlive : ∀ b ∈ σ.live, b ∈ σ'.live) (hlive' : ∀ b ∈ σ'.live, b ∈ σ.live)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) (hid : ∀ q, IdMem T sc.tbs q → d'.get? q = d.get? q) :
    PoolAtStart cold σ' T pool wp cell sc d' := by
  cases cold with
  | none => exact PoolReady.of_agree h hthr hla' hk hag hlive hlive' hown hid
  | some n =>
    have h0 := h
    obtain ⟨rfl, -, -, ht, -⟩ := h
    refine noPool_same (l := sc.lines) h0 (tlsScratch_one.2 (ProverAsm.Contract.Prove.EntryImage.scratch_after
        (tlsScratch_one.1 ht) hla (fun q hq ↦ ?_)
      (fun q hm ho ↦ hk q ho hm) hlive (congrFun hthr.1 0) (fun q hm ho hx ↦ (hown q hx).elim ho (not_none_of_some hm))
      fun b hb hb' ↦ absurd (hlive' b hb) hb')) fun q hq ↦ hag q (.inl (.inr hq))
    exact hag q (.inr ⟨0, Nat.one_pos, hq⟩) (BarFix.mapped (ht 0 Nat.one_pos).1.2.2.2.2.2.2.2.2.1 hq)

end

#guard_axioms PoolAtStart.of_agree

end ProverAsm.Contract.Layout
