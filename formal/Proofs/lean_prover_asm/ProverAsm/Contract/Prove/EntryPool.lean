module

public import ProverAsm.Contract.Prove.EntryReady
public import ProverAsm.EntryChain.ScratchRelease
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Trace.Common

/-!
# The pool at a call of an entry

The entries' premise states the statics (`StaticsOk`): in a fresh process `TOPOLOGY` and `POOL` as the image holds
them, after an earlier call as it left them.

- `entry_state`: from it and the premises on the loaded image, the pool's state that `cpu::prove` takes
  (`PoolEnv.State`), at the entry itself: ready, or not set up yet.
- `PoolEnv.Next.releasedLine`: what a call leaves the runtime of a scratch line was released.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64

public section

variable [Kraken.Labels] {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList}
  {M : BitVec 64 → Prop}
  {sc : Scratches} {d : DataMem} {m m' : MachineData}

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

/-! ## The state `cpu::prove` takes, at the entry -/

/-- A read-only region is data memory, none of the runtime's and apart from every live block, as the image's are. -/
theorem proveRo_safe (hi : ImageSafe σ d) (hl : LiveApart σ d) :
    (∀ r ∈ proveRo, Mapped d r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2 := by
  have key : ∀ r ∈ proveRo, ∀ i < r.2, (d.get? (r.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hlt ↦ by
      obtain ⟨hm, -, -, hno⟩ := hi.1 r (roHost_mem (proveRo_host r hr).2)
      exact ⟨hm i hlt, hno i hlt⟩
  refine ⟨fun r hr ↦ ⟨fun i hlt ↦ (key r hr i hlt).1, fun i hlt ↦ (key r hr i hlt).2.1⟩, fun r hr b hb ↦ ?_⟩
  exact ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange
    (hl.2.2 b hb).2.2.2.2.1 (proveRo_host r hr).1 fun i hlt ↦ (key r hr i hlt).2.2 b hb)

/-- **The bytes the environment reads without a pool are data memory** at an entry. -/
theorem uninitReads_mapped {T : Nat} (hi : ImageSafe σ d) (hl : LiveApart σ d) (hnp : NoPanic d)
    (hw : Mapped d cell 8) (hin : Mapped d (tb + addrOf inTaskDtpoffLabel) 1) (hT : 0 < T)
    (htl : TlsScratch σ T sc.tbs sc.off sc.lines d) (hg : GPowTablesAt σ d) {q : BitVec 64}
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
  · exact mapped_in ((proveRo_safe hi hl).1 r hr).1 h

/-- The state of a pool that is not set up, from its two parts. -/
private theorem state_down {T : Nat} {line : BitVec 64 × Nat} (hstd : StdHeld σ m.dmem)
    (hu : ProveStateUninit σ T cell tb ⟨fun _ ↦ tb, off, fun _ ↦ line⟩ m)
    (hr : SetupReady σ cell tb ⟨fun _ ↦ tb, off, fun _ ↦ line⟩ m.dmem) :
    ∃ E : PoolEnv, E.On cell tb off ∧ E.State σ m :=
  ⟨⟨T, 1, 0, 0, cell, tb, ⟨fun _ ↦ tb, off, fun _ ↦ line⟩, false, σ.thr⟩, ⟨rfl, rfl, rfl⟩,
    .inr ⟨rfl, rfl, hu, hr⟩, hstd⟩

/-- The state of a pool that is set up, from its two parts. -/
private theorem state_up {threads : Nat} {pool wp : BitVec 64} (ho : sc.off = off) (hstd : StdHeld σ m.dmem)
    (hs : ProveState σ threads pool wp cell tb sc m)
    (ht : PoolEnv.ThreadsOk ⟨threads, threads, pool, wp, cell, tb, sc, true, σ.thr⟩ σ m.dmem) :
    ∃ E : PoolEnv, E.On cell tb off ∧ E.State σ m :=
  ⟨⟨threads, threads, pool, wp, cell, tb, sc, true, σ.thr⟩, ⟨rfl, rfl, ho⟩, .inl ⟨rfl, rfl, hs, ht⟩, hstd⟩

/-- **The pool's state at an entry is the one `cpu::prove` takes** (`PoolEnv.State`), in a fresh process and after an
earlier call, on the dispatcher's `WORKER_ID` at `cell` and thread-local block at `tb`, where the code reads them. -/
theorem entry_state (h : StaticsOk σ tb cell off L M m.dmem) (hs : StaticsMemSafe σ M) (hi : ImageSafe σ m.dmem)
    (hl : LiveApart σ m.dmem) (hTl : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ TlsCells tb cell off p)
    (hhole : HoleUnmapped m.dmem) (hImg : ImageData m) (hS : SetupSlots m) (hL : LoaderTls m)
    (hcell : cell = hostWorkerCell tb) (hoff : off = hostScratchOff) :
    ∃ E : PoolEnv, E.On cell tb off ∧ E.State σ m := by
  obtain ⟨htopo, hp, hg, -, -, hnp, hlock, hrand, hin, hkm, hkn, hM⟩ := h
  obtain ⟨hro1, hro2⟩ := proveRo_safe hi hl
  have hstd := stdHeld_of_entry hi hlock hrand
  rcases hp with ⟨hu, -, hw, hnw, hus, hhm, hhn, hnew, line, htl, hline, -⟩ |
    ⟨T, pool, wp, sc, h0, ho, hr, hrs, hMp, -, -, -, hX, -, hmade, -⟩
  · obtain ⟨-, htnw, htgot, -⟩ := hi.1 _ topo_mem
    obtain ⟨hmap, hnwp, hgot, -⟩ := hi.1 _ pool_mem
    obtain ⟨T, hT⟩ : ∃ T, (TopologyAt T m.dmem ∧ T < 2 ^ 64) ∨ TopologyFresh m.dmem := by
      rcases htopo with hf | ⟨T, hb, hT⟩
      · exact ⟨0, .inr (topologyFresh_of_fresh hf)⟩
      · exact ⟨T, .inl ⟨hT, hb⟩⟩
    have hX1 : WorkersMem σ 1 (fun _ ↦ tb) tb cell off M := fun i hi0 hi1 ↦
      absurd hi1 (Nat.not_lt.mpr hi0)
    have hreg : ∀ p, InRegions ((⟨fun _ ↦ tb, off, fun _ ↦ line⟩ : Scratches).regions 1) p → M p := by
      rintro p ⟨r, hr, hp⟩
      obtain ⟨i, -, hr⟩ := List.mem_flatMap.mp hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hM p (.inl hp)
      · obtain rfl := List.mem_singleton.mp hr
        exact hline p hp
    have hgotc : CellsGot 1 (fun _ ↦ tb) off :=
      hs.cellsGot (sc := ⟨fun _ ↦ tb, off, fun _ ↦ line⟩) hreg
        (threadWord_mem (sc := ⟨fun _ ↦ tb, off, fun _ ↦ line⟩) hcell hM hX1)
    have hfr : PoolFresh σ cell ⟨fun _ ↦ tb, off, fun _ ↦ line⟩ m.dmem :=
      ⟨hu, hnp, hmap, hnwp, hgot, hcell, hnw, hw, htl, hgotc⟩
    have hsr := setupReady_of_entry (sc := ⟨fun _ ↦ tb, off, fun _ ↦ line⟩) hi hs hM hTl hImg hS hL hcell hoff rfl rfl
      (htl 0 Nat.zero_lt_one).2.1 hg hus hkm hkn hhm hhn hnew
    have hrd : ∀ q, ProveUninitReads cell tb ⟨fun _ ↦ tb, off, fun _ ↦ line⟩ m.dmem q → (m.dmem.get? q).isSome :=
      fun q hq ↦ uninitReads_mapped (T := 1) (tb := tb) (sc := ⟨fun _ ↦ tb, off, fun _ ↦ line⟩) hi hl hnp hw.1 hin.1
        Nat.zero_lt_one htl hg hq
    exact state_down hstd ⟨rfl, hT, hfr, htnw, htgot, hin, hg, hro1, hro2, hhole, hrd⟩ hsr
  · have hlate := late_of_entry hi hl hs hM hTl h0 hr hX
    have hrdy : PoolReady σ T pool wp cell sc m.dmem :=
      ⟨hr, hs.cellsGot (fun p hp ↦ hMp p (.inr hp)) (threadWord_mem hr.2.2.2.2.1 hM hX), hlate.1, fun h2 ↦
        ⟨hlate.2 h2, hmade, fun _ hq ↦ threadRo_off_writes hi hs hX hL.2 (fun p hp ↦ hMp p (.inl hp)) hq⟩⟩
    have hrd := fun q hq ↦ PoolReady.reads_mapped hrdy (q := q) hq
    obtain ⟨-, -, ⟨w0, hw, hw0⟩, htl, -⟩ := id hr
    have hun := fun q hq ↦ uninitReads_mapped (tb := tb) hi hl hnp hw.1 hin.1 (Nat.zero_lt_of_lt hw0) htl hg
      (q := q) hq
    have hrds : ∀ r ∈ proveRo, Mapped m.dmem r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧
        ¬ PoolMem pool wp T m.dmem (r.1 + BitVec.ofNat 64 i) := fun r hr' ↦
      ⟨(hro1 r hr').1, fun i hlt ↦ ⟨(hro1 r hr').2 i hlt, ((hrs r (roHost_mem (proveRo_host r hr').2)).2 i hlt).2⟩⟩
    refine state_up (threads := T) ho hstd ⟨h0, hrdy, hin, hg, hrds, hro2, hhole, fun q hq ↦ ?_⟩
      (threadsOk_of_entry (E := ⟨T, T, pool, wp, cell, tb, sc, true, σ.thr⟩) (fun _ _ _ ↦ rfl) hi hl hs hM hrdy hX
        (threadImage_of_image hImg hS hL) h0)
    rcases hq with (hq | hq | hq | hq | hq) | hq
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
  obtain ⟨-, ⟨-, -, hoff⟩, ⟨-, hst⟩, -, -, hle, htbs, -⟩ := h
  have ht : TlsScratch σ1 E'.T E'.sc.tbs E'.sc.off E'.sc.lines m'.dmem := by
    rcases (hst m' rfl).1 with ⟨-, -, hr, -⟩ | ⟨-, h1, hu, -⟩
    · exact hr.2.1.1.2.2.2.1
    · rw [h1]
      exact hu.2.2.1.2.2.2.2.2.2.2.2.1
  refine ⟨⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hp⟩, fun s hs line hh hq ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  have hj' : j < E.T := List.mem_range.mp hj
  have hc := ht j (Nat.lt_of_lt_of_le hj' hle)
  rw [htbs j hj', hoff] at hc
  exact not_own_of_holdsLine hla hc.1 hc.2.1 hh hq ho

end

#guard_axioms topologyFresh_of_fresh
#guard_axioms entry_state
#guard_axioms PoolEnv.Next.releasedLine

end ProverAsm.Contract.Prove
