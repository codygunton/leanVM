module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Contract.Prove.ImageConst
public import ProverAsm.Contract.Prove.LateStart
public import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Heavy

/-!
# The ready state from 2656 to the end of `ood_sample`

`ReadyOff` (`LeftHeld.lean`) over the drop of the trace, the transcript's start, the commitment and `ood_sample`: the
stages that `commit_chain` runs. Two of them dispatch, so the workers' lines change, and with them the memory that the
statics hold. `WarmMem` is that memory, for the pool and the scratches of a state.

- `ReadyOff.dispatch`: one stage that dispatches, from its `DispatchRt` and its two clauses on memory.
- `ready_commit`: the chain, from what `commit_chain` says of its end.

**Open premises** of `ready_commit`, all at 2656: `hto`, that the buffers of `g_pow`'s `TABLES` are none of the pool's
blocks (writer: `layout::build`, or the call that built them); `hco`, that the stack and the frame are off the memory of
the statics (`WarmPre.apart` says it for the entry's memory); `hbs`, that the trace's blocks are.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Commit.X64.Ood.Entry (Lent Quieted OodStop OodEntry proofHdr_eq reg_off held_reg itR)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' σ3 : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {lines : Nat → BitVec 64 × Nat} {freed bs : List (BitVec 64 × Nat)} {m m' m3 : MachineData} {d : DataMem}

/-- **The memory that a warm call's statics hold**, the byte `p` of it: the pool's and its threads', the scratches, the
dispatcher's thread-locals, and the buffers of `g_pow`'s `TABLES`. -/
def WarmMem (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (cell : BitVec 64) (d : DataMem)
    (p : BitVec 64) : Prop :=
  (PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨ (∃ i < T, ThreadWord sc.tbs i p) ∨
      2 ≤ T ∧ LateOwn σ T sc.tbs p) ∨
    OwnThread (sc.tbs 0) cell sc.off p ∨ InRegions (gPowBlocks d) p

/-- A byte of the calls' stack, or of the frame with its return slot. -/
def CodeByte (S : Nat) (m : MachineData) (q : BitVec 64) : Prop := scratchRet m S q ∨ Fragment.InFrag m 2888 q

omit [Kraken.Labels] in
theorem codeByte_rsp (h : rspOf m' = rspOf m) : CodeByte S m' = CodeByte S m := by
  unfold CodeByte scratchRet Fragment.InFrag Fragment.fragBase
  rw [h]

/-- **What the stages from 2656 write**, but for the heap: the stack, the frame, and what the pool's threads write. -/
def StageZ (S : Nat) (m : MachineData) (σ : RtState) (T : Nat) (sc : Scratches) (q : BitVec 64) : Prop :=
  CodeByte S m q ∨ LateMem σ T sc.tbs q ∨ ∃ i < T, TlsByte sc i q

/-- The byte `q` is not the pool's, not its threads' and in no scratch. -/
def PoolOff (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (d : DataMem) (q : BitVec 64) : Prop :=
  ¬ PoolMem pool wp T d q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q) ∧ ¬ InRegions (sc.regions T) q

/-- The bytes of `WarmMem` that a dispatch does not write: the buffers of `TABLES`, and the dispatcher's `IN_TASK`. -/
def KeepByte (sc : Scratches) (d : DataMem) (q : BitVec 64) : Prop :=
  InRegions (gPowBlocks d) q ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q

theorem KeepByte.warm {q : BitVec 64} (h : KeepByte sc d q) : WarmMem σ T pool wp sc cell d q :=
  h.elim (fun h => .inr (.inr h)) fun h => .inr (.inl (.inr (.inr (.inl h))))

omit [Kraken.Labels] in
theorem cell_regions {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) : InRegions (sc.regions T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩

omit [Kraken.Labels] in
theorem line_regions {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) : InRegions (sc.regions T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩

/-! ## Where the memory is -/

/-- **Where a byte of `WarmMem` is**: in a live block, in a thread-local of the pool's threads, or in one of the
dispatcher's. -/
theorem warmMem_kind (hP : PoolReady σ T pool wp cell sc d) (hT : GPowTablesAt σ d) {q : BitVec 64}
    (h : WarmMem σ T pool wp sc cell d q) : (∃ b ∈ σ.live, InRange b.1 b.2 q) ∨ (∃ i < T, TlsByte sc i q) ∨
      ∃ r ∈ proveImageAll.cells (sc.tbs 0), InRange r.1 r.2 q := by
  have hT1 : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hP.1.1
    exact h1
  rcases h with (h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | ⟨h2, ⟨i, h0, hi, h | h⟩ | ⟨i, h0, hi, h⟩⟩) | (h | h | h | h) | ⟨b, hb, h⟩
  · exact .inl (poolMem_live (cold := none) hP h)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inr (.inl ⟨i, hi, .inl h⟩)
    · obtain rfl := List.mem_singleton.mp hr
      exact .inl ⟨_, line_live (cold := none) hP hi h, h⟩
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · exact .inl ⟨_, ((hP.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1, h⟩
  · exact .inr (.inl ⟨i, hi, .inr (.inr ⟨h0, h⟩)⟩)
  · exact .inr (.inl ⟨i, hi, .inr (.inl h)⟩)
  · exact .inr (.inl ⟨0, hT1, .inl h⟩)
  · exact .inr (.inl ⟨0, hT1, .inr (.inl (hP.1.2.2.2.2.1 ▸ h))⟩)
  · exact .inr (.inr ⟨_, List.mem_map.mpr ⟨_, proveImageAll_statics.inTask, rfl⟩, h⟩)
  · exact .inr (.inr ⟨_, List.mem_map.mpr ⟨_, proveImageAll_statics.hooks, rfl⟩, h⟩)
  · exact .inl ⟨b, gPow_live hT hb, h⟩

/-- **The memory fixes a pool's names**: two ready pools of one runtime in one memory have the same number of threads,
the same blocks (with two threads or more), and the same scratches. -/
theorem poolReady_names {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} (h : PoolReady σ T pool wp cell sc d)
    (h' : PoolReady σ T' pool' wp' cell sc' d) (ho : sc'.off = sc.off) :
    T' = T ∧ (2 ≤ T → pool' = pool ∧ wp' = wp) ∧ ∀ i < T, sc'.tbs i = sc.tbs i ∧ sc'.lines i = sc.lines i := by
  have word : ∀ {a : BitVec 64} {u v : BitVec 64}, WordAt d a 8 u.toNat → WordAt d a 8 v.toNat → u = v := fun h1 h2 ↦
    BitVec.eq_of_toNat_eq (h1.2.symm.trans h2.2)
  have hT : T' = T := by
    obtain ⟨a, b, h1, h3, -, h5, -⟩ := h.1.1
    obtain ⟨a', b', h1', h3', -, h5', -⟩ := h'.1.1
    have ea : a = a' := h1.2.symm.trans h1'.2
    have eb : b = b' := h3.2.symm.trans h3'.2
    omega
  subst hT
  refine ⟨rfl, fun h2 ↦ ?_, fun i hi ↦ ?_⟩
  · have hp := (h.1.2.1 h2).pool
    have hp' := (h'.1.2.1 h2).pool
    obtain rfl := word hp.1 hp'.1
    exact ⟨rfl, word hp'.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1⟩
  · have hs := h.1.2.2.2.1 i hi
    have hs' := h'.1.2.2.2.1 i hi
    have ht : sc'.tbs i = sc.tbs i := hs'.2.2.2.2.1.symm.trans hs.2.2.2.2.1
    have hc' := hs'.1
    rw [ht, ho] at hc'
    exact ⟨ht, Prod.ext (word hc'.2.2.1 hs.1.2.2.1) (hc'.2.1.2.symm.trans hs.1.2.1.2)⟩

/-- **`PoolPlaces` of a warm pool**, at any names of it. -/
theorem PoolWarm.places {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} (h : PoolWarm σ tb cell off M d)
    (hP : PoolReady σ T pool wp cell sc d) (ho : sc.off = off) (h2 : 2 ≤ T) : PoolPlaces σ T pool wp cell sc d := by
  obtain ⟨T', pool', wp', sc', -, h0, h3, hpl, -⟩ := h
  have ho := ho.trans h0.symm
  obtain ⟨rfl, hb, hs⟩ := poolReady_names h3 hP ho
  obtain ⟨rfl, rfl⟩ := hb h2
  obtain ⟨⟨s1, s2⟩, hl, hc, hw⟩ := hpl h2
  refine ⟨⟨fun q hq w hw => ?_, fun w h0 hw => ?_⟩, fun i hi q hq => ?_, fun i h0 hi q hq => ?_, by rw [ho]; exact hw.congr fun i hi => (hs i hi).1⟩
  · rw [(hs w hw).1]
    refine s1 q (hq.imp_left ?_) w hw
    rintro ⟨i, h0, hi, hq⟩
    exact ⟨i, h0, hi, by rwa [(hs i hi).1] at hq⟩
  · rw [(hs w hw).1]
    exact s2 w h0 hw
  · rw [(hs i hi).2] at hq
    exact hl i hi q hq
  · rw [(hs i hi).1, ho] at hq
    rw [(hs 0 (by omega)).1]
    exact hc i h0 hi q hq

/-- **What a warm pool's threads write or keep is off what no dispatch writes** (`Still`), at any names of the pool. -/
theorem PoolWarm.still_off {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} (h : PoolWarm σ tb cell off M d)
    (hP : PoolReady σ T pool wp cell sc d) (ho : sc.off = off) {p : BitVec 64}
    (hp : PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨ (∃ i < T, ThreadWord sc.tbs i p) ∨
      2 ≤ T ∧ LateOwn σ T sc.tbs p) : ¬ Still tb d p := by
  obtain ⟨T', pool', wp', sc', -, h0, h3, -, hin⟩ := h
  have ho := ho.trans h0.symm
  obtain ⟨rfl, hb, hs⟩ := poolReady_names h3 hP ho
  refine (hin p ?_).2
  rcases hp with hp | ⟨r, hr, hp⟩ | ⟨i, hi, hp⟩ | ⟨h2, hp⟩
  · obtain ⟨rfl, rfl⟩ := hb hp.1
    exact .inl hp
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    rw [(hs i (List.mem_range.mp hi)).1, (hs i (List.mem_range.mp hi)).2, ho] at hr
    exact .inr (.inl ⟨r, List.mem_flatMap.mpr ⟨i, hi, hr⟩, hp⟩)
  · unfold ThreadWord at hp
    rw [(hs i hi).1] at hp
    exact .inr (.inr (.inl ⟨i, hi, hp⟩))
  · refine .inr (.inr (.inr ⟨h2, ?_⟩))
    rcases hp with ⟨i, h0, hi, hp⟩ | ⟨i, h0, hi, hp⟩
    · rw [(hs i hi).1] at hp
      exact .inl ⟨i, h0, hi, hp⟩
    · rw [(hs i hi).1] at hp
      exact .inr ⟨i, h0, hi, hp⟩

/-- What a dispatch and the pool's threads use is of `WarmMem` or in a static of the image. -/
theorem shared_warm (hP : PoolReady σ T pool wp cell sc d) {q : BitVec 64} (h : Shared σ T pool wp cell sc d q) :
    WarmMem σ T pool wp sc cell d q ∨ ∃ l ∈ proveImageAll.statics, InRange (addrOf l.1) l.2 q := by
  have hst : ∀ {l : Label × Nat}, l ∈ readyStatics → ∀ {k}, k ≤ l.2 → InRange (addrOf l.1) k q →
      ∃ l ∈ proveImageAll.statics, InRange (addrOf l.1) l.2 q := fun hl _ hk hx =>
    ⟨_, proveImageAll_statics.statics _ hl, Nat.lt_of_lt_of_le hx hk⟩
  rcases h with (hx | hx | hx | hx | hx) | ⟨i, hi, ⟨hT, h0, ho, hx⟩ | hx⟩ | ⟨hT, ⟨i, h0, hi, hx⟩ | ⟨l, hl, hx⟩⟩
  · exact .inl (.inl (.inl hx))
  · exact .inr (hst (l := (topologyLabel, 24)) (by decide +kernel) (show topoBytes ≤ 24 by decide) hx)
  · exact .inr (hst (l := (poolLabel, 16)) (by decide +kernel) (show poolStaticBytes ≤ 16 by decide) hx)
  · exact .inl (.inr (.inl (.inr (.inl hx))))
  · exact .inr (hst (l := (globalPanicCountLabel, 8)) (by decide +kernel) (Nat.le_refl _) hx)
  · rw [((hP.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 ho] at hx
    exact .inl (.inl (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl hx⟩⟩))))
  · exact .inl (.inl (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))
  · exact .inl (.inl (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, hx⟩⟩))))
  · exact .inr ⟨l, proveImageAll_statics.starts l hl, hx⟩

/-- No byte is in a static that a call reads and in one that the pool's threads write. -/
theorem ready_start (hl : LinkOk proveImageAll) {q : BitVec 64} (h1 : ReadyByte q) (h2 : StartStatic q) : False := by
  obtain ⟨a, ha, h1⟩ := h1
  obtain ⟨b, hb, h2⟩ := h2
  have hdis : ∀ a ∈ readyStatics, a ∉ startStatics := by decide +kernel
  have hA := proveImageAll_statics.statics a ha
  have hB := proveImageAll_statics.starts b hb
  have nw : ∀ {l : Label × Nat}, l ∈ proveImageAll.statics → NoWrap (addrOf l.1) l.2 := fun {l} h =>
    hl.noWrap (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.mpr ⟨l, h, rfl⟩))
  exact Fragment.not_apart (nw hA) (nw hB) h1 h2 (hl.apart a hA b hB fun e => hdis a ha (e ▸ hb))

/-! ## One stage that dispatches -/

/-- What a dispatch may give the runtime was the runtime's, unmapped or in a live block. -/
theorem rtMem_src (hP : PoolReady σ T pool wp cell sc m.dmem) (hfl : ∀ b ∈ freed, b ∈ σ.live) {q : BitVec 64}
    (h : RtMem σ T sc.lines m.dmem q ∨ InRegions freed q) : SrcByte σ m q := by
  rcases h with (h | h | ⟨i, hi, h⟩) | ⟨b, hb, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_, line_live (cold := none) hP hi h, h⟩)
  · exact .inr (.inr ⟨b, hfl b hb, h⟩)

theorem heapSeg_of_dispatch (hP : PoolReady σ T pool wp cell sc m.dmem)
    (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines m m')
    (hk : KeptOff (fun q => RtMem σ T sc.lines m.dmem q ∨ InRegions freed q) m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun q => DispatchMem S σ pool wp T sc m q ∨ InRegions freed q ∨ CodeByte S m q)
    (hfl : ∀ b ∈ freed, b ∈ σ.live) : HeapSeg (StageZ S m σ T sc) σ m σ' m' where
  own q hq := by
    rcases hD.2.2.2.2.2.2.1 q hq with hx | hx | ⟨b, hb, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · rcases List.mem_append.mp hb with hb | hb
      · exact .inr (.inr ⟨b, hfl b hb, hx⟩)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact .inr (.inr ⟨_, line_live (cold := none) hP (List.mem_range.mp hi) hx, hx⟩)
  live b hb q hq := by
    by_cases hbl : b ∈ σ.live
    · exact .inr (.inr ⟨b, hbl, hq⟩)
    · exact rtMem_src hP hfl (hD.2.2.2.2.2.1 b hb hbl q hq)
  gone q hq := by
    by_cases hx : RtMem σ T sc.lines m.dmem q ∨ InRegions freed q
    · exact rtMem_src hP hfl hx
    · by_cases h : (m.dmem.get? q).isSome
      · exact (isNone_not_some hq (hk q hx h)).elim
      · exact .inr (.inl (by simpa using h))
  same := hs.mono fun q hq => by
    rcases hq with (hq | hq | hq | (hq | ⟨-, hq⟩) | ⟨i, hi, hq | hq⟩ | hq | hq) | ⟨b, hb, hq⟩ | hq
    · exact .inr (.inr (.inr (.inl (.inl (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))))))
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl (poolMem_live (cold := none) hP hq)))
    · exact .inr (.inr (.inr (.inr (.inl hq))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨i, hi, .inl hq⟩))))
    · exact .inr (.inr (.inl ⟨_, line_live (cold := none) hP hi hq, hq⟩))
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl ⟨b, hfl b hb, hq⟩))
    · exact .inr (.inr (.inr (.inl hq)))

/-- **The ready state over a stage that dispatches**, the scratches going to `lines` and the blocks `freed` handed back.

`hcode`: the stack and the frame are off the bytes that must keep their values; `hoff`: those of `WarmMem` among them
are
not the pool's and in no block of `freed`. The last two clauses give `hoff`'s first part for the next stage, and say
where the runtime's memory and `WarmMem` at the end come from. -/
theorem ReadyOff.dispatch (hl : LinkOk proveImageAll)
    (h : ReadyOff σ (sc.tbs 0) cell sc.off (WarmMem σ T pool wp sc cell m.dmem) m)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines m m')
    (hk : KeptOff (fun q => RtMem σ T sc.lines m.dmem q ∨ InRegions freed q) m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun q => DispatchMem S σ pool wp T sc m q ∨ InRegions freed q ∨ CodeByte S m q)
    (hfl : ∀ b ∈ freed, b ∈ σ.live) (hfw : ∀ q, InRegions freed q → ¬ Shared σ T pool wp cell sc m.dmem q)
    (hcode : ∀ q, KeepByte sc m.dmem q ∨ ReadyByte q → ¬ CodeByte S m q)
    (hoff : ∀ q, KeepByte sc m.dmem q → PoolOff σ T pool wp sc m.dmem q ∧ ¬ InRegions freed q) :
    HeapSeg (StageZ S m σ T sc) σ m σ' m' ∧
      ReadyOff σ' (sc.tbs 0) cell sc.off (WarmMem σ' T pool wp { sc with lines := lines } cell m'.dmem) m' ∧
      (∀ q, KeepByte sc m'.dmem q →
        KeepByte sc m.dmem q ∧ PoolOff σ' T pool wp { sc with lines := lines } m'.dmem q) ∧
      ∀ q, σ'.own q ∨ WarmMem σ' T pool wp { sc with lines := lines } cell m'.dmem q →
        WarmMem σ T pool wp sc cell m.dmem q ∨ σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q := by
  have hseg := heapSeg_of_dispatch hP hD hk hs hfl
  have himg := h.image_step hseg
  have hP' := hD.2.2.1
  have hla' := hD.1.2.1
  have hthr := hD.2.2.2.2.2.2.2
  -- the bytes that keep their values
  have hsame : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ CodeByte S m q → PoolOff σ T pool wp sc m.dmem q →
      ¬ InRegions freed q → m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 h4 h5 => hs q fun hq => by
    rcases hq with (hq | hq | hq | (hq | hq) | ⟨i, hi, hq | hq⟩ | hq | hq) | hq | hq
    · exact h3 (.inl (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)))
    · exact h1 hq
    · exact isNone_not_some hq h2
    · exact h4.1 hq
    · exact h4.2.1 hq
    · exact h4.2.2 (cell_regions hi hq)
    · exact h4.2.2 (line_regions hi hq)
    · exact h1 hq
    · exact isNone_not_some hq h2
    · exact h5 hq
    · exact h3 hq
  have hKs : ∀ q, KeepByte sc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq =>
    hsame q (h.safe q hq.warm).1 (h.map q hq.warm) (hcode q (.inl hq)) (hoff q hq).1 (hoff q hq).2
  have hRS : ∀ q, ReadyByte q → m'.dmem.get? q = m.dmem.get? q := fun q hq => by
    have hns := h.ready_src hq
    have hM : ¬ WarmMem σ T pool wp sc cell m.dmem q := fun hx => by
      obtain ⟨l, hl', hin⟩ := hq
      exact (h.safe q hx).2.2 ⟨(addrOf l.1, l.2), List.mem_append_right _ (List.mem_map.mpr
        ⟨l, proveImageAll_statics.statics l hl', rfl⟩), hin⟩
    refine hsame q (fun hx => hns (.inl hx)) ?_ (hcode q (.inr hq)) ⟨fun hx => hM (.inl (.inl hx)), fun ⟨h2, hx⟩ => ?_,
      fun hx => hM (.inl (.inr (.inl hx)))⟩ fun ⟨b, hb, hx⟩ => hns (.inr (.inr ⟨b, hfl b hb, hx⟩))
    · by_contra hx
      exact hns (.inr (.inl (by simpa using hx)))
    · exact (lateMem_iff.mp hx).elim (fun hx => hM (.inl (.inr (.inr (.inr ⟨h2, hx⟩))))) (ready_start hl hq)
  have hb : ∀ l ∈ readyStatics, ∀ i < l.2, m'.dmem.get? (addrOf l.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf l.1 + BitVec.ofNat 64 i) := fun l hl _ hi => hRS _ ⟨l, hl, Runtime.inRange_add hi⟩
  have htop : ∀ i < 24, m'.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i) := hb (topologyLabel, 24) (by decide +kernel)
  have hgp : ∀ i < 56, m'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := hb (gPowTablesLabel, 56) (by decide +kernel)
  have hdev : ∀ i < 4, m'.dmem.get? (addrOf hrkDevice + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf hrkDevice + BitVec.ofNat 64 i) := fun i hi =>
    hb (hrkDevice, 8) (by decide +kernel) i (show i < 8 by omega)
  have hgs : gPowBlocks m'.dmem = gPowBlocks m.dmem := gPowBlocks_same hgp
  have hgi : (gPowTablesLabel, 56) ∈ proveImageAll.statics := proveImageAll_statics.statics _ (by decide +kernel)
  have hT' : GPowTablesAt σ' m'.dmem := by
    refine gPowTables_carry h.ready.tables
      (fun i hi => ((himg _ (static_image hgi)).2 _ (Runtime.inRange_add hi)).1) hgp (fun b hb hbl => ?_)
      fun b hb _ q hq => hKs q (.inl ⟨b, hb, hq⟩)
    have hx : InRange b.1 b.2 b.1 := ProverAsm.Runtime.inRange_self (h.live.2.2 b hbl).2.2.2.2.1
    have ho := hoff b.1 (.inl ⟨b, hb, hx⟩)
    refine hD.2.1 b hbl (fun hy => ?_) fun hy => ho.2 ⟨b, hy, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact ho.1.2.2 (line_regions (List.mem_range.mp hi) hx)
  -- a byte of the new memory is one of the old, or in a new line
  have hcl : ∀ p, WarmMem σ' T pool wp { sc with lines := lines } cell m'.dmem p →
      WarmMem σ T pool wp sc cell m.dmem p ∨ ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p := by
    rintro p ((hx | ⟨r, hr, hx⟩ | hx | ⟨h2, hx⟩) | hx | hx)
    · rcases hD.2.2.2.1 p hx with hx | ⟨i, h0, hi, hx⟩
      · exact .inl (.inl (.inl hx))
      · exact .inl (.inl (.inr (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hx⟩⟩))))
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl (.inl (.inr (.inl (cell_regions hi hx))))
      · obtain rfl := List.mem_singleton.mp hr
        exact .inr ⟨i, hi, hx⟩
    · exact .inl (.inl (.inr (.inr (.inl hx))))
    · refine .inl (.inl (.inr (.inr (.inr ⟨h2, ?_⟩))))
      unfold LateOwn at hx ⊢
      rwa [hthr.2] at hx
    · exact .inl (.inr (.inl hx))
    · exact .inl (.inr (.inr (by rwa [hgs] at hx)))
  have hkind : ∀ p, WarmMem σ' T pool wp { sc with lines := lines } cell m'.dmem p →
      (m'.dmem.get? p).isSome ∧ ¬ σ'.own p := fun p hp => by
    rcases warmMem_kind hP' hT' hp with ⟨b, hb, hx⟩ | ⟨i, hi, hx⟩ | ⟨r, hr, hx⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact ⟨live_isSome hla' hb hx, hla'.1 b hb i hi⟩
    · exact PoolReady.tlsByte hP' hi hx
    · have := himg r (List.mem_append_right _ hr)
      exact ⟨BarFix.mapped this.1 hx, (this.2 p hx).1⟩
  -- the pool's new bytes are off what no dispatch writes
  have hS0 : ∀ p, Still (sc.tbs 0) m.dmem p → ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions freed p := by
    rintro p (hx | hx | hx)
    · exact ⟨(h.safe p (.inr (.inr hx))).1, h.map p (.inr (.inr hx)), (hoff p (.inl hx)).2⟩
    · have hns := h.ready_src hx
      refine ⟨fun hy => hns (.inl hy), ?_, fun ⟨b, hb, hy⟩ => hns (.inr (.inr ⟨b, hfl b hb, hy⟩))⟩
      by_contra hy
      exact hns (.inr (.inl (by simpa using hy)))
    · obtain ⟨h1, h2⟩ := h.image _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, proveImageAll_statics.hooks, rfl⟩))
      exact ⟨(h2 p hx).1, BarFix.mapped h1 hx, fun ⟨b, hb, hy⟩ => (h2 p hx).2 b (hfl b hb) hy⟩
  have hst : ∀ p, PoolMem pool wp T m'.dmem p ∨ InRegions (({ sc with lines := lines } : Scratches).regions T) p ∨
      (∃ i < T, ThreadWord sc.tbs i p) ∨ 2 ≤ T ∧ LateOwn σ' T sc.tbs p → ¬ Still (sc.tbs 0) m'.dmem p := by
    intro p hp hx
    have hx : Still (sc.tbs 0) m.dmem p := by
      unfold Still at hx ⊢
      rwa [hgs] at hx
    refine h.warm.still_off hP rfl ?_ hx
    rcases hp with hp | ⟨r, hr, hp⟩ | hp | ⟨h2, hp⟩
    · rcases hD.2.2.2.1 p hp with hy | ⟨i, h0, hi, hy⟩
      · exact .inl hy
      · exact .inr (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hy⟩⟩))
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr (.inl (cell_regions hi hp))
      · obtain rfl := List.mem_singleton.mp hr
        obtain ⟨h1, h2, h3⟩ := hS0 p hx
        rcases hD.2.2.2.2.1 i hi p hp with (hy | hy | ⟨j, hj, hy⟩) | hy
        · exact (h1 hy).elim
        · exact (isNone_not_some hy h2).elim
        · exact .inr (.inl (line_regions hj hy))
        · exact (h3 hy).elim
    · exact .inr (.inr (.inl hp))
    · refine .inr (.inr (.inr ⟨h2, ?_⟩))
      unfold LateOwn at hp ⊢
      rwa [hthr.2] at hp
  have hw : PoolWarm σ' (sc.tbs 0) cell sc.off (WarmMem σ' T pool wp { sc with lines := lines } cell m'.dmem)
      m'.dmem := PoolWarm.of_dispatchRt hD (fun h2 => (h.warm.places hP rfl h2).of_dispatchRt h2 h.live hP hD
        fun q hq => ⟨fun hx => hfw q hq (.inl (.inl hx)), fun j j0 hj hx =>
          hfw q hq (.inr (.inr ⟨h2, .inl ⟨j, j0, hj, .inl hx⟩⟩))⟩) fun p hp => ⟨.inl hp, hst p hp⟩
  have hR := h.ready
  refine ⟨hseg, ⟨?_, hw, fun p hp => ⟨(hkind p hp).2, ?_⟩, fun p hp => (hkind p hp).1, himg, hla'⟩, fun q hq => ?_,
    fun q hq => ?_⟩
  · exact {
      topology := by
        rcases hR.topology with h | ⟨T, hT, h⟩
        · refine .inl (h.of_agree fun i hi => ?_)
          rw [ProverAsm.Runtime.add_ofNat_add]
          exact htop _ (by omega)
        · exact .inr ⟨T, hT, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi =>
            htop i (by unfold topoBytes at hi; omega)⟩
      pool := .inr hw
      starts := ⟨fun l hl => (himg _ (static_image (proveImageAll_statics.starts l hl))).1, hR.starts.noWrap,
        fun p ⟨l, hl, hp⟩ => (himg _ (static_image (proveImageAll_statics.starts l hl))).2 p hp⟩
      tables := hT'
      tablesMem := fun p hp => .inr (.inr hp)
      panic := ProverAsm.Runtime.WordAt.of_agree hR.panic (hb (globalPanicCountLabel, 8) (by decide +kernel))
      env := hR.env.of_agree fun i hi => hb (envLockLabel, 12) (by decide +kernel) i (show i < 12 by omega)
      random := by
        obtain ⟨⟨a, ha, h1⟩, ⟨b, hb', h2⟩, h3⟩ := hR.random
        exact ⟨⟨a, ha, h1.of_agree (hb (hrkAvail, 1) (by decide +kernel))⟩,
          ⟨b, hb', h2.of_agree (hb (hrkInsecure, 1) (by decide +kernel))⟩,
          h3.imp (fun h => h.of_agree hdev) fun h => h.of_agree hdev⟩
      inTask := hR.inTask.of_agree fun _ hi => hKs _ (.inr (Runtime.inRange_add hi))
      thread := fun p hp => .inr (.inl hp) }
  · rcases hcl p hp with hx | ⟨i, hi, hx⟩
    · exact (h.safe p hx).2
    · have hb := line_live (cold := none) hP' hi hx
      exact ⟨(hD.1.2.2.2.1 _ hb).at_byte hx, fun ⟨r, hr, hy⟩ =>
        ((himg r (List.mem_append_left _ hr)).2 p hy).2 _ hb hx⟩
  · have hq0 : KeepByte sc m.dmem q := by unfold KeepByte at hq ⊢; rwa [hgs] at hq
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hoff q hq0
    refine ⟨hq0, fun hx => ?_, fun ⟨hT, hx⟩ => h2 ⟨hT, lateMem_threads hthr hx⟩, fun ⟨r, hr, hx⟩ => ?_⟩
    · rcases hD.2.2.2.1 q hx with hx | ⟨i, h0, hi, hx⟩
      · exact h1 hx
      · exact h2 ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h3 (cell_regions hi hx)
      · obtain rfl := List.mem_singleton.mp hr
        rcases hD.2.2.2.2.1 i hi q hx with (hy | hy | ⟨j, hj, hy⟩) | hy
        · exact (h.safe q hq0.warm).1 hy
        · exact isNone_not_some hy (h.map q hq0.warm)
        · exact h3 (line_regions hj hy)
        · exact h4 hy
  · have hrt : RtMem σ T sc.lines m.dmem q ∨ InRegions freed q →
        WarmMem σ T pool wp sc cell m.dmem q ∨ σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions freed q := by
      rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inl (.inl (.inr (.inl (line_regions hi hx))))
      · exact .inr (.inr (.inr hx))
    rcases hq with hq | hq
    · rcases hD.2.2.2.2.2.2.1 q hq with hx | hx | ⟨b, hb, hx⟩
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · rcases List.mem_append.mp hb with hb | hb
        · exact .inr (.inr (.inr ⟨b, hb, hx⟩))
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact .inl (.inl (.inr (.inl (line_regions (List.mem_range.mp hi) hx))))
    · rcases hcl q hq with hx | ⟨i, hi, hx⟩
      · exact .inl hx
      · exact hrt (hD.2.2.2.2.1 i hi q hx)

/-! ## The chain -/

/-- `WarmMem` depends on its own bytes, the static `TABLES` and the threads. -/
theorem warmMem_same (hthr : SameThreads σ σ3)
    (hM : ∀ q, WarmMem σ T pool wp sc cell m.dmem q → m3.dmem.get? q = m.dmem.get? q)
    (hgs : gPowBlocks m3.dmem = gPowBlocks m.dmem) :
    WarmMem σ3 T pool wp sc cell m3.dmem = WarmMem σ T pool wp sc cell m.dmem := by
  funext p
  have h1 : PoolMem pool wp T m3.dmem p ↔ PoolMem pool wp T m.dmem p :=
    ProverX64V3Clmul.Runtime.poolMem_congr_of (fun h2 q hq => hM q (.inl (.inl ⟨h2, .inr (.inl hq)⟩))) p
  unfold WarmMem LateOwn
  rw [hthr.2, hgs, propext h1]

variable {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p0 : BitVec 64}

/-- **The ready state from 2656 to 3748.** `m` is the state at 2656, `m3` at 3267 and `m'` at 3748; the last seven
premises are what `commit_chain` gives. `bs` are the blocks of the trace, which the code frees.

It gives the ready state with the memory `WarmMem` of the end, the runtime there, the piece of the run
(`RunSeg`), and where the runtime's memory and `WarmMem` at the end come from. -/
theorem ready_commit (hl : LinkOk proveImageAll) (hS : 8 ≤ S)
    (hR : ReadyAt σ (sc.tbs 0) cell sc.off (WarmMem σ T pool wp sc cell m.dmem) m)
    (hto : ∀ q, InRegions (gPowBlocks m.dmem) q → PoolOff σ T pool wp sc m.dmem q)
    (hco : ∀ q, WarmMem σ T pool wp sc cell m.dmem q ∨ ReadyByte q → ¬ CodeByte S m q)
    (hbs : ∀ q, InRegions bs q → ¬ WarmMem σ T pool wp sc cell m.dmem q) (hbl : ∀ b ∈ bs, b ∈ σ.live)
    (hst : ProverAsm.Commit.X64.Ood.Entry.Still S σ m bs σ3 m3) (hpv : ∀ q, InRegions (pv.block 1) q → Lent σ m bs q) (hr : rspOf m3 = rspOf m)
    (hc : CommitPre rt S σ3 T pool wp cell sc proveCommitLoc msg m3)
    (ho : OodEntry S σ3 T pool wp cell sc msg sponge proof pv p0 m3)
    (hq : OodStop rt S σ3 T pool wp cell sc msg sponge proof m3 m') :
    ∃ σe lines, ReadyAt σe (sc.tbs 0) cell sc.off (WarmMem σe T pool wp { sc with lines := lines } cell m'.dmem) m' ∧
      RtAt rt σe m'.dmem ∧ SameThreads σ σe ∧ RunSeg (StageZ S m σ T sc) σ m σe m' ∧
      ∀ q, σe.own q ∨ WarmMem σe T pool wp { sc with lines := lines } cell m'.dmem q →
        WarmMem σ T pool wp sc cell m.dmem q ∨ Lent σ m bs q := by
  -- 2656 to 3267: no dispatch
  have hls : ∀ q, Lent σ m bs q → SrcByte σ m q := fun q h =>
    h.imp_right (·.imp_right fun ⟨b, hb, hx⟩ => ⟨b, hbl b hb, hx⟩)
  have hseg1 : HeapSeg (StageZ S m σ T sc) σ m σ3 m3 := {
    own := fun q hx => hls q (hst.own q hx)
    live := fun b hb q hx => (hst.newLive b hb).elim (fun hbl => .inr (.inr ⟨b, hbl, hx⟩)) fun h => hls q (h q hx)
    gone := fun q hx => hls q (hst.gone q hx)
    same := hst.same.mono fun q hx => hx.elim (fun hx => (hls q hx).heap) fun hx => .inr (.inr (.inr (.inl hx))) }
  have hqM : ∀ q, WarmMem σ T pool wp sc cell m.dmem q → Quieted S σ m bs q := fun q hx =>
    ⟨⟨hR.map q hx, (hR.safe q hx).1⟩, fun hb => hbs q hb hx, fun hy => hco q (.inl hx) (.inl hy),
      fun hy => hco q (.inl hx) (.inr hy)⟩
  have hqS : ∀ q, ReadyByte q → Quieted S σ m bs q := fun q hx => by
    have hns := hR.ready_src hx
    refine ⟨⟨?_, fun hy => hns (.inl hy)⟩, fun ⟨b, hb, hy⟩ => hns (.inr (.inr ⟨b, hbl b hb, hy⟩)),
      fun hy => hco q (.inr hx) (.inl hy), fun hy => hco q (.inr hx) (.inr hy)⟩
    by_contra hy
    exact hns (.inr (.inl (by simpa using hy)))
  have hR3 := hR.toReadyOff.step hseg1 hst.threads hc.2.2.2.1.2.2.1 (fun q hx => hst.get q (hqM q hx))
    (fun q hx => hst.get q (hqS q hx)) fun b hb q hin hx => hst.keep b hb fun hy => hbs q ⟨b, hy, hin⟩ hx
  have hgs : gPowBlocks m3.dmem = gPowBlocks m.dmem := gPowBlocks_same fun i hi =>
    hst.get _ (hqS _ ⟨(gPowTablesLabel, 56), by decide +kernel, Runtime.inRange_add hi⟩)
  have hM3 := warmMem_same (cell := cell) (sc := sc) (pool := pool) (wp := wp) (T := T) hst.threads
    (fun q hx => hst.get q (hqM q hx)) hgs
  rw [← hM3] at hR3
  have hcb3 : CodeByte S m3 = CodeByte S m := codeByte_rsp hr
  have hP3 := hc.2.2.2.2.1
  have hpvM : ∀ q, InRegions (pv.block 1) q → ¬ WarmMem σ T pool wp sc cell m.dmem q := fun q hy hxM => by
    rcases hpv q hy with hy | hy | hy
    · exact (hR.safe q hxM).1 hy
    · exact isNone_not_some hy (hR.map q hxM)
    · exact hbs q hy hxM
  have hK3 : ∀ q, KeepByte sc m3.dmem q → PoolOff σ3 T pool wp sc m3.dmem q ∧ ¬ InRegions (pv.block 1) q := by
    intro q hx
    have hxM : WarmMem σ T pool wp sc cell m.dmem q := hM3 ▸ hx.warm
    refine ⟨?_, fun hy => hpvM q hy hxM⟩
    · rcases hx with hx | hx
      · obtain ⟨h1, h2, h3⟩ := hto q (hgs ▸ hx)
        exact ⟨fun hy => h1 ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun h2 q hq =>
          hst.get q (hqM q (.inl (.inl ⟨h2, .inr (.inl hq)⟩)))) q).mp hy),
          fun ⟨hT, hy⟩ => h2 ⟨hT, lateMem_threads hst.threads hy⟩, h3⟩
      · have hmem : itR sc ∈ ProverAsm.Commit.X64.Ood.Entry.heldR sc m3 msg := List.mem_cons_of_mem _ List.mem_cons_self
        have h1 := reg_off hc.2.2.2.1.1 hS ho hmem hx
        have h2 := held_reg hc ho hmem hx
        exact ⟨fun hy => h1.2.1 (.inl hy), fun hy => h1.2.1 (.inr hy), h2.2⟩
  have hco3 : ∀ q, KeepByte sc m3.dmem q ∨ ReadyByte q → ¬ CodeByte S m3 q := fun q hx => by
    rw [hcb3]
    exact hco q (hx.imp_left fun hx => hM3 ▸ hx.warm)
  -- 3267 to 3677: the commitment and `add_root`
  obtain ⟨σ1, l1, buf, cap, m1, hpre, ⟨hr1, hway⟩, -, σe, lines, hpost, -, hD, -, hho, -⟩ := hq
  rw [proofHdr_eq ho] at hway
  obtain ⟨haRt, haKept, haSame, haLive, haFresh⟩ := hway
  obtain ⟨hseg2, hR1, hK1, hsrc1⟩ := hR3.dispatch hl hP3 haRt haKept
    (haSame.mono fun q hx => hx.imp_right fun hx => hx.imp_right .inr) (fun b hb => (ho.block hb).1)
    (fun q hy hx => (shared_warm hP3 hx).elim (fun hx => hpvM q hy (hM3 ▸ hx)) fun ⟨l, hl', hx⟩ => by
      obtain ⟨b, hb, hy⟩ := hy
      exact ((hR3.image _ (static_image hl')).2 q hx).2 b (ho.block hb).1 hy) hco3 hK3
  -- 3677 to 3748: `ood_sample`
  obtain ⟨_, _, _, _, -, -, -, hk2, hs2, -⟩ := hpost
  have hfresh : ∀ q, InRange buf cap q → σ3.own q ∨ (m3.dmem.get? q).isNone ∨
      WarmMem σ3 T pool wp sc cell m3.dmem q ∨ InRegions (pv.block 1) q := fun q hx => by
    rcases haFresh q hx with (hy | hy | ⟨i, hi, hy⟩) | hy
    · exact .inl hy
    · exact .inr (.inl hy)
    · exact .inr (.inr (.inl (.inl (.inr (.inl (line_regions hi hy))))))
    · exact .inr (.inr (.inr hy))
  have hfrag : ∀ {o n : Nat}, o + n ≤ 2888 → ∀ q, InRange (frameAt m1 o) n q → CodeByte S m1 q := fun hon q hx => by
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact .inr (inFrag_slot hon hi)
  have hcb1 : CodeByte S m1 = CodeByte S m3 := codeByte_rsp hr1
  obtain ⟨hseg3, hRe, -, hsrce⟩ := ReadyOff.dispatch (S := S) hl hR1 hpre.2.2.2.2.1 hD
    (fun q hx => hk2 q fun hy => hx (hy.imp_right fun hy => ⟨_, List.mem_singleton_self _, hy⟩))
    (hs2.mono fun q hx => by
      rcases hx with hx | ⟨r, hr, hx⟩ | ⟨r, hr, hx⟩
      · exact .inl hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact .inr (.inr (hfrag (o := 960) (n := 288) (by decide) q hx))
        · exact .inr (.inl ⟨_, List.mem_singleton_self _, hx⟩)
        · exact .inr (.inr (hfrag (o := 2360) (n := 56) (by decide) q hx))
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        have hall : ∀ s ∈ [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)], s.1 + s.2 ≤ 2888 := by decide
        exact .inr (.inr (hfrag (hall s hs) q hx)))
    (fun b hb => List.mem_singleton.mp hb ▸ haLive)
    (fun q ⟨b, hb, hy⟩ hx => (hpre.2.2.1.sharedApart.2.2.2.1 q hx).2.2.2 ⟨b, by
      obtain rfl := List.mem_singleton.mp hb
      refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))))))
      exact List.mem_cons_of_mem _ List.mem_cons_self, hy⟩)
    (fun q hx => by
      rw [hcb1]
      exact hco3 q (hx.imp_left fun hx => (hK1 q hx).1))
    fun q hx => ⟨(hK1 q hx).2, fun ⟨b, hb, hy⟩ => by
      obtain rfl := List.mem_singleton.mp hb
      have hx3 := (hK1 q hx).1
      rcases haFresh q hy with (hz | hz | ⟨i, hi, hz⟩) | hz
      · exact (hR3.safe q hx3.warm).1 hz
      · exact isNone_not_some hz (hR3.map q hx3.warm)
      · exact (hK3 q hx3).1.2.2 (line_regions hi hz)
      · exact (hK3 q hx3).2 hz⟩
  -- where the memory comes from
  have s3 : ∀ q, σ3.own q ∨ (m3.dmem.get? q).isNone ∨ WarmMem σ3 T pool wp sc cell m3.dmem q ∨
      InRegions (pv.block 1) q → WarmMem σ T pool wp sc cell m.dmem q ∨ Lent σ m bs q := by
    rintro q (hx | hx | hx | hx)
    · exact .inr (hst.own q hx)
    · exact .inr (hst.gone q hx)
    · exact .inl (hM3 ▸ hx)
    · exact .inr (hpv q hx)
  have s1 : ∀ q, σ1.own q ∨ WarmMem σ1 T pool wp { sc with lines := l1 } cell m1.dmem q →
      WarmMem σ T pool wp sc cell m.dmem q ∨ Lent σ m bs q := fun q hx => s3 q (by
    rcases hsrc1 q hx with hx | hx | hx | hx
    · exact .inr (.inr (.inl hx))
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr hx)))
  have hthr : SameThreads σ σ1 := hst.threads.trans haRt.2.2.2.2.2.2.2
  have hhe : HoleKept m m' := hst.hole.trans hho
  refine ⟨σe, lines, ⟨hRe, fun q hx => hhe q hx (hR.hole q hx)⟩, hD.1, hthr.trans hD.2.2.2.2.2.2.2,
    ⟨(hseg1.trans (hseg2.mono fun q hx => ?_)).trans
    (hseg3.mono fun q hx => ?_), hhe⟩, fun q hx => ?_⟩
  · unfold StageZ at hx ⊢
    rw [hcb3] at hx
    exact hx.imp_right fun hx => hx.imp_left (lateMem_threads hst.threads)
  · unfold StageZ at hx ⊢
    rw [hcb1, hcb3] at hx
    exact hx.imp_right fun hx => hx.imp_left (lateMem_threads hthr)
  · rcases hsrce q hx with hx | hx | hx | ⟨b, hb, hx⟩
    · exact s1 q (.inr hx)
    · exact s1 q (.inl hx)
    · refine s3 q ?_
      by_contra hn
      refine isNone_not_some hx (haKept q (fun hy => hn ?_) ?_)
      · rcases hy with (hy | hy | ⟨i, hi, hy⟩) | hy
        · exact .inl hy
        · exact .inr (.inl hy)
        · exact .inr (.inr (.inl (.inl (.inr (.inl (line_regions hi hy))))))
        · exact .inr (.inr (.inr hy))
      · by_contra hy
        exact hn (.inr (.inl (by simpa using hy)))
    · obtain rfl := List.mem_singleton.mp hb
      exact s3 q (hfresh q hx)

end

end

#guard_axioms heapSeg_of_dispatch
#guard_axioms ReadyOff.dispatch
#guard_axioms ready_commit

end ProverAsm.Contract.Prove.EntryImage
