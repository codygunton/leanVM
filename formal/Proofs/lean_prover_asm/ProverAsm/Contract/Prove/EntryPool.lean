module

public import ProverAsm.Contract.Prove.DispatchFrame
public import ProverAsm.Contract.Prove.PoolStart
public import ProverAsm.EntryChain.ScratchRelease
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Trace.Common

/-!
# The pool at a call of an entry, and the pool a call leaves

The entries' premise states the statics (`StaticsOk`): in a fresh process `TOPOLOGY` and `POOL` as the image holds
them, after an earlier call as it left them. From it:

- `staticsOk_pool`: `POOL` is not set up (`PoolFresh`), or the pool is ready (`PoolReady`);
- `staticsOk_ready_one`: where `TOPOLOGY` names one thread the pool is ready, set up or not;
- `PoolFresh.of_topologyInit`, `ready_one_of_topologyInit`: in a fresh process `TOPOLOGY`'s setup, which the first
  dispatch calls, keeps `POOL` not set up, and if it finds one thread the pool is ready;
- `entry_state`: the pool's state `cpu::prove` takes (`PoolEnv.State`), at the entry itself;
- `staticsPool_of_ready_one`: the pool a call on one thread leaves is what the next call's `StaticsOk` takes.

Open facts, taken as hypotheses:

- `hcell`: `cell` is where the code reads `WORKER_ID`. `StaticsOk` states it only for a ready pool. Producer: the end statements at the linked addresses (a trusted change, not decided).
- `hro` (`ProveRoImage`): `prove_execution`'s read-only regions are bytes of the image. Proved:
  `proveRoImage` (`Contract/Prove/RoImage`).
- `hb`: `TOPOLOGY`'s thread count is below `2 ^ 64`. Producer: a bound in `TopologyAt` (a trusted change, not decided).
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64

public section

variable [Kraken.Labels] {σ σ' : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList}
  {M : BitVec 64 → Prop}
  {sc : Scratches} {d d' : DataMem} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A byte of a mapped range is data memory. -/
private theorem mapped_in {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := h _ hq
  rwa [eq_add_off] at this

/-! ## At the entry -/

/-- **`TOPOLOGY` as the image holds it is not initialized**: its `Once` word is `3`. -/
theorem topologyFresh_of_fresh (h : Fresh d topologyLabel) : TopologyFresh d := by
  have ht : (topologyLabel, [BinaryBridge.RelroItem.bytes
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]]) ∈ proverData :=
    List.mem_of_getElem? (i := 1) rfl
  have hb : BytesAt d (addrOf topologyLabel + BitVec.ofNat 64 0)
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0] := h _ ht rfl 0 Nat.zero_lt_one
  rw [BitVec.add_zero] at hb
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have hi' := hb (16 + i) (show 16 + i < 24 by omega)
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, hi']
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · rfl
  · rfl
  · rfl
  · rfl

/-- **The pool at an entry**: `POOL` not set up, or the pool ready for a call that dispatches. `hcell` is
open (see the module's text). -/
theorem staticsOk_pool (h : StaticsOk σ tb cell off L M d) (hs : StaticsMemSafe σ M) (hi : ImageSafe σ d)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) :
    (∃ line, PoolFresh σ cell ⟨fun _ ↦ tb, off, fun _ ↦ line⟩ d) ∨
      ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d ∧
        RodataSafe σ pool wp T d imageRegions := by
  obtain ⟨-, hp, -, -, -, hn, -, -, -, -, -, hM⟩ := h
  rcases hp with ⟨hu, -, hw, hnw, -, -, -, line, htl, -⟩ | ⟨T, pool, wp, sc, h0, ho, hr, hro, hMp, -, -, -⟩
  · obtain ⟨hmap, hnwp, hgot, -⟩ := hi.1 _ pool_mem
    exact .inl ⟨line, hu, hn, hmap, hnwp, hgot, hcell, hnw, hw, htl, fun _ _ ↦ hs.cellGot hM⟩
  · exact .inr ⟨T, pool, wp, sc, h0, ho, ⟨hr, hs.cellsGot fun p hp ↦ hMp p (.inr hp)⟩, hro⟩

/-- `TOPOLOGY` names one number of threads. -/
theorem topologyAt_unique {T T' : Nat} (h : TopologyAt T d) (h' : TopologyAt T' d) : T = T' := by
  obtain ⟨p, e, hp, he, -, hT, -⟩ := h
  obtain ⟨p', e', hp', he', -, hT', -⟩ := h'
  rw [hT, hT', hp.2.symm.trans hp'.2, he.2.symm.trans he'.2]

/-- **At an entry where `TOPOLOGY` names one thread the pool is ready**, whether `POOL` was set up or not. -/
theorem staticsOk_ready_one (h : StaticsOk σ tb cell off L M d) (hs : StaticsMemSafe σ M) (hi : ImageSafe σ d)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (ht : TopologyAt 1 d) :
    ∃ pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ 1 pool wp cell sc d := by
  rcases staticsOk_pool h hs hi hcell with ⟨line, hf⟩ | ⟨T, pool, wp, sc, h0, ho, hr, -⟩
  · exact ⟨0, 0, _, rfl, rfl, PoolReady.of_fresh_one ht hf⟩
  · obtain rfl := topologyAt_unique hr.1.1 ht
    exact ⟨pool, wp, sc, h0, ho, hr⟩

/-! ## `TOPOLOGY`'s setup in a fresh process -/

/-- **The bytes a pool not set up is read by** (`PoolFresh`): `POOL`'s 16, the panic counter, the dispatcher's
`WORKER_ID` and its `SCRATCH` cell. -/
@[expose] def FreshReads (cell : BitVec 64) (sc : Scratches) (q : BitVec 64) : Prop :=
  InRange (addrOf poolLabel) 16 q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ InRange cell 8 q ∨
    InRange (scratchCell (sc.tbs 0) sc.off) scratchCellBytes q

theorem PoolFresh.mapped (h : PoolFresh σ cell sc d) {q : BitVec 64} (hq : FreshReads cell sc q) :
    (d.get? q).isSome := by
  obtain ⟨-, hnp, hmap, -, -, -, -, hw, htl, -⟩ := h
  rcases hq with hq | hq | hq | hq
  · exact mapped_in hmap hq
  · exact mapped_in hnp.1 hq
  · exact mapped_in hw.1 hq
  · exact mapped_in (htl 0 Nat.zero_lt_one).1.2.2.2.2.2.2.2.2.1 hq

/-- **A pool not set up is kept** by a call that writes none of the bytes it is read by, keeps the mapped memory and
the live blocks, and gives the runtime only what was unmapped. -/
theorem PoolFresh.carry (h : PoolFresh σ cell sc d) (hk : Kept d d')
    (hag : ∀ q, FreshReads cell sc q → d'.get? q = d.get? q) (hl : KeepsLive σ σ')
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) : PoolFresh σ' cell sc d' := by
  have hmc := fun q hq ↦ PoolFresh.mapped h (q := q) hq
  obtain ⟨⟨s, hs, hs0⟩, hnp, hmap, hpnw, hga, hcell, hcnw, hw, htl, hcg⟩ := h
  refine ⟨⟨s, hs.of_agree fun i hi ↦ hag _ (.inl ?_), hs0⟩,
    ProverAsm.Runtime.WordAt.of_agree hnp fun i hi ↦ hag _ (.inr (.inl (ProverAsm.Runtime.inRange_add hi))),
    fun i hi ↦ hk _ (hmap i hi), hpnw, hga, hcell, hcnw,
    hw.of_agree fun i hi ↦ hag _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi)))), fun i hi ↦ ?_, hcg⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  · obtain rfl : i = 0 := by omega
    obtain ⟨hsa, hlv, hdj, hno⟩ := htl 0 hi
    refine ⟨hsa.of_sameOutside (R := fun q ↦ ¬ InRange (scratchCell (sc.tbs 0) sc.off) scratchCellBytes q) hk
        (fun q hq ↦ hag q (.inr (.inr (.inr (Classical.not_not.mp hq))))) fun _ hj _ hR ↦
          hR (ProverAsm.Runtime.inRange_add hj),
      fun h0 ↦ hl _ (hlv h0), hdj, fun p hp ↦ ⟨fun ho ↦ ?_, (hno p hp).2⟩⟩
    rcases hown p ho with ho | hu
    · exact (hno p hp).1 ho
    · have hm := hmc p (.inr (.inr (.inr hp)))
      rw [Option.isNone_iff_eq_none.mp hu] at hm
      cases hm

/-- **`TOPOLOGY`'s setup keeps a pool not set up** (`TopologyInitSpec`'s post): its writes are the runtime's, the
scratch stack's, `TOPOLOGY`'s and what was unmapped, none a byte the pool is read by (`hoff`). -/
theorem PoolFresh.of_topologyInit {rt : Runtime} {S : Nat} (h : PoolFresh σ cell sc m.dmem)
    (hpost : RtPost rt S σ σ' (InRange (addrOf topologyLabel) 24) m m') (hng : NoGift σ σ' m) (hl : KeepsLive σ σ')
    (hoff : ∀ q, FreshReads cell sc q → ¬ σ.own q ∧ ¬ scratch m S q ∧ ¬ InRange (addrOf topologyLabel) 24 q) :
    PoolFresh σ' cell sc m'.dmem :=
  PoolFresh.carry h hpost.1.2 (fun q hq ↦ hpost.2.2.2.1 q (by
    obtain ⟨h1, h2, h3⟩ := hoff q hq
    rintro (hw | hw | hw | hw)
    · exact h1 hw
    · exact h2 hw
    · exact h3 hw
    · have hm := PoolFresh.mapped h hq
      rw [Option.isNone_iff_eq_none.mp hw] at hm
      cases hm)) hl hng

/-- **A fresh process on one thread**: once `TOPOLOGY`'s setup has found one thread, the pool is ready, though `POOL`
was never set up. -/
theorem ready_one_of_topologyInit {rt : Runtime} {S : Nat} {pool wp : BitVec 64} (h : PoolFresh σ cell sc m.dmem)
    (hpost : RtPost rt S σ σ' (InRange (addrOf topologyLabel) 24) m m') (hng : NoGift σ σ' m) (hl : KeepsLive σ σ')
    (hoff : ∀ q, FreshReads cell sc q → ¬ σ.own q ∧ ¬ scratch m S q ∧ ¬ InRange (addrOf topologyLabel) 24 q)
    (ht : TopologyAt 1 m'.dmem) : PoolReady σ' 1 pool wp cell sc m'.dmem :=
  PoolReady.of_fresh_one ht (PoolFresh.of_topologyInit h hpost hng hl hoff)

/-! ## The state `cpu::prove` takes, at the entry -/

/-- **`prove_execution`'s read-only regions are bytes of the image**, each of a byte or more. Proved
by `proveRoImage` (`Contract/Prove/RoImage`), from the lists of labels and sizes. -/
@[expose] def ProveRoImage : Prop :=
  ∀ r ∈ proveRo, 0 < r.2 ∧ ∃ r' ∈ imageRegions, ∀ p, InRange r.1 r.2 p → InRange r'.1 r'.2 p

/-- A read-only region is data memory, none of the runtime's and apart from every live block, as the image's are. -/
theorem ProveRoImage.safe (hro : ProveRoImage) (hi : ImageSafe σ d) (hl : LiveApart σ d) :
    (∀ r ∈ proveRo, Mapped d r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2 := by
  have key : ∀ r ∈ proveRo, ∀ i < r.2, (d.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hlt ↦ by
      obtain ⟨-, r', hr', hsub⟩ := hro r hr
      have hin := hsub _ (ProverAsm.Runtime.inRange_add hlt)
      obtain ⟨hm, -, -, hno⟩ := hi.1 r' hr'
      have hn := hno _ hin
      rw [eq_add_off] at hn
      exact ⟨mapped_in hm hin, hn⟩
  refine ⟨fun r hr ↦ ⟨fun i hlt ↦ (key r hr i hlt).1, fun i hlt ↦ (key r hr i hlt).2.1⟩, fun r hr b hb ↦ ?_⟩
  exact ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange
    (hl.2.2 b hb).2.2.2.2.1 (hro r hr).1 fun i hlt ↦ (key r hr i hlt).2.2 b hb)

/-- **The bytes the environment reads without a pool are data memory** at an entry. -/
theorem uninitReads_mapped {T : Nat} (hi : ImageSafe σ d) (hl : LiveApart σ d) (hnp : NoPanic d)
    (hw : Mapped d cell 8) (hin : Mapped d (tb + addrOf inTaskDtpoffLabel) 1) (hT : 0 < T)
    (htl : TlsScratch σ T sc.tbs sc.off sc.lines d) (hg : GPowTablesAt σ d) (hro : ProveRoImage) {q : BitVec 64}
    (hq : ProveUninitReads cell tb sc d q) : (d.get? q).isSome := by
  rcases hq with h | h | h | h | h | ⟨r, hr, h⟩ | h | ⟨b, hb, h⟩ | ⟨r, hr, h⟩
  · exact mapped_in (hi.1 _ topo_mem).1 h
  · exact mapped_in (hi.1 _ pool_mem).1 h
  · exact mapped_in hnp.1 h
  · exact mapped_in hw h
  · exact mapped_in hin h
  · obtain ⟨i, h1, hr⟩ := List.mem_flatMap.mp hr
    obtain rfl : i = 0 := by
      have := List.mem_range.mp h1
      omega
    have hs := (htl 0 hT).1
    rcases List.mem_cons.mp hr with rfl | hr
    · exact mapped_in hs.2.2.2.2.2.2.2.2.1 h
    · obtain rfl := List.mem_singleton.mp hr
      exact mapped_in hs.2.2.2.2.2.2.2.1 h
  · exact mapped_in hg.2.1 h
  · exact mapped_in (hl.2.2 b (ProverAsm.Contract.Layout.gPowBlocks_live hg.2 b hb)).1 h
  · exact mapped_in ((ProveRoImage.safe hro hi hl).1 r hr).1 h

/-- **The pool's state at an entry is the one `cpu::prove` takes** (`PoolEnv.State`), in a fresh process and after an
earlier call, on the dispatcher's `WORKER_ID` at `cell` and thread-local block at `tb`. The hypotheses `hcell`,
`hro` and `hb` are open (see the module's text); `hb` says nothing where `TOPOLOGY` is fresh or names one thread. -/
theorem entry_state (h : StaticsOk σ tb cell off L M m.dmem) (hs : StaticsMemSafe σ M) (hi : ImageSafe σ m.dmem)
    (hl : LiveApart σ m.dmem) (hhole : HoleUnmapped m.dmem) (hcell : cell = tb + addrOf workerIdDtpoffLabel)
    (hro : ProveRoImage) (hb : ∀ T, TopologyAt T m.dmem → T < 2 ^ 64) :
    ∃ E : PoolEnv, E.On cell tb off ∧ E.State σ m := by
  have hp := staticsOk_pool h hs hi hcell
  obtain ⟨htopo, -, hg, -, -, hnp, -, -, hin, -⟩ := h
  obtain ⟨hro1, hro2⟩ := ProveRoImage.safe hro hi hl
  obtain ⟨-, htnw, htgot, -⟩ := hi.1 _ topo_mem
  rcases hp with ⟨line, hf⟩ | ⟨T, pool, wp, sc, h0, ho, hr, hrs⟩
  · obtain ⟨T, hT⟩ : ∃ T, (TopologyAt T m.dmem ∧ T < 2 ^ 64) ∨ TopologyFresh m.dmem := by
      rcases htopo with hf | ⟨T, hT⟩
      · exact ⟨0, .inr (topologyFresh_of_fresh hf)⟩
      · exact ⟨T, .inl ⟨hT, hb T hT⟩⟩
    refine ⟨⟨T, 1, 0, 0, cell, tb, ⟨fun _ ↦ tb, off, fun _ ↦ line⟩⟩, ⟨rfl, rfl, rfl⟩, .inr ⟨rfl, rfl, hT, hf, htnw,
      htgot, hin, hg, hro1, hro2, hhole, fun q hq ↦ ?_⟩⟩
    obtain ⟨-, -, -, -, -, -, -, hw, htl, -⟩ := hf
    exact uninitReads_mapped hi hl hnp hw.1 hin.1 Nat.zero_lt_one htl hg hro hq
  · have hrd := fun q hq ↦ PoolReady.reads_mapped hr (q := q) hq
    obtain ⟨-, -, ⟨w0, hw, hw0⟩, htl, -⟩ := hr.1
    have hun := fun q hq ↦ uninitReads_mapped (tb := tb) hi hl hnp hw.1 hin.1 (Nat.zero_lt_of_lt hw0) htl hg hro
      (q := q) hq
    refine ⟨⟨T, T, pool, wp, cell, tb, sc⟩, ⟨rfl, rfl, ho⟩, .inl ⟨rfl, h0, hr, hin, hg, fun r hr' ↦
      ⟨(hro1 r hr').1, fun i hlt ↦ ⟨(hro1 r hr').2 i hlt, ?_⟩⟩, hro2, hhole, fun q hq ↦ ?_⟩⟩
    · obtain ⟨-, r', hr2, hsub⟩ := hro r hr'
      have hin' := hsub _ (ProverAsm.Runtime.inRange_add hlt)
      have hn := ((hrs r' hr2).2 _ hin').2
      rwa [eq_add_off] at hn
    · rcases hq with (hq | hq | hq | hq | hq) | hq
      · exact hrd q hq
      · exact mapped_in hin.1 hq
      · exact hun q (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
      · exact hun q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
      · exact hun q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))
      · exact hun q hq

/-! ## The scratch lines a call frees -/

/-- **What a call leaves the runtime of a scratch line was released** (`LeftForNext`'s clause on the runtime's memory):
the line that a worker's scratch holds after the call is live, so the runtime owns none of its bytes. -/
theorem PoolEnv.Next.releasedLine {E E' : PoolEnv} {Fd : BitVec 64 → Prop} {σ1 : RtState}
    {bl : List (BitVec 64 × Nat)} {i : Nat} {p : BitVec 64} (h : E.Next E' Fd σ σ1 m m' bl)
    (hla : LiveApart σ1 m'.dmem) (hi : i < E.T)
    (hp : InRange (lineBlock (E.sc.lines i)).1 (lineBlock (E.sc.lines i)).2 p) (ho : σ1.own p) :
    ReleasedLine E.sc.off (scratchedOf E.sc E.T) m'.dmem p := by
  obtain ⟨-, ⟨-, -, hoff⟩, ⟨-, hst⟩, -, -, hle, htbs⟩ := h
  have ht : TlsScratch σ1 E'.T E'.sc.tbs E'.sc.off E'.sc.lines m'.dmem := by
    rcases hst m' rfl with ⟨-, hr⟩ | ⟨h1, hu⟩
    · exact hr.2.1.1.2.2.2.1
    · rw [h1]
      exact hu.2.2.1.2.2.2.2.2.2.2.2.1
  refine ⟨⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hp⟩, fun s hs line hh hq ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  have hj' : j < E.T := List.mem_range.mp hj
  have hc := ht j (Nat.lt_of_lt_of_le hj' hle)
  rw [htbs j hj', hoff] at hc
  exact not_own_of_holdsLine hla hc.1 hc.2.1 hh hq ho

/-! ## What a call on one thread leaves -/

/-- **The pool a call on one thread leaves is what the next call takes**: a ready pool with one thread, the image safe
from the runtime and the dispatcher's scratch in the statics' memory `M`, is `StaticsOk`'s disjunct for a pool that is
set up. No clause says that `POOL` holds a pool. -/
theorem staticsPool_of_ready_one {pool wp : BitVec 64} (hr : PoolReady σ 1 pool wp cell sc d) (hi : ImageSafe σ d)
    (hM : ∀ p, InRegions (sc.regions 1) p → M p) :
    ∃ T pool wp sc', sc'.tbs 0 = sc.tbs 0 ∧ sc'.off = sc.off ∧ PoolReadyCore σ T pool wp cell sc' d ∧
      RodataSafe σ pool wp T d imageRegions ∧
      (∀ p, PoolMem pool wp T d p ∨ InRegions (sc'.regions T) p → M p) ∧ scratchedOf sc 1 = scratchedOf sc' T ∧
      ScratchesOff sc.off (scratchedOf sc 1) (PoolMem pool wp T d) ∧
      WorkersOffTls (sc.tbs 0) cell sc.off (scratchedOf sc 1) :=
  ⟨1, pool, wp, sc, rfl, rfl, hr.1, fun r hr' ↦ ⟨(hi.1 r hr').1, fun i hlt ↦
      ⟨((hi.1 r hr').2.2.2 i hlt).1, not_poolMem_one _⟩⟩,
    fun p hp ↦ hp.elim (fun h ↦ absurd h (not_poolMem_one p)) (hM p), rfl, fun _ _ _ _ h ↦ not_poolMem_one _ h,
    fun s hs h0 ↦ by
      unfold scratchedOf at hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      obtain rfl : i = 0 := Nat.lt_one_iff.mp (List.mem_range.mp hi)
      exact absurd rfl h0⟩

end

#guard_axioms topologyFresh_of_fresh
#guard_axioms staticsOk_ready_one
#guard_axioms ready_one_of_topologyInit
#guard_axioms entry_state
#guard_axioms staticsPool_of_ready_one
#guard_axioms PoolEnv.Next.releasedLine

end ProverAsm.Contract.Prove
