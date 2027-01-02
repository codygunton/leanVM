import ProverAsm.Contract.Prove.StopsNamed
import ProverAsm.Contract.Prove.ColdNamed
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.ReturnsWarm
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Heavy

/-!
# The build as one step of `prove_execution` (118 to 2656, x86-64)

`BuildStep` says what the build leaves of the memory and the heap of its start, in the words of the start: which bytes may have changed, and where a byte comes from that the runtime, the pool, its threads or a scratch has at the end.

- **`warm_step`**: for a pool that is there;
- **`cold_step`**: for a build that sets the pool up.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks)
open ProverAsm.Layout.X64.Build.Back
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped OffHeap)
open LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Extraction

/-- The byte `q` was the runtime's, unmapped, or in one of the blocks `old`, `freed`. -/
def Loose (σ : RtState) (old freed : List (BitVec 64 × Nat)) (d : DataMem) (q : BitVec 64) : Prop := σ.own q ∨ (d.get? q).isNone ∨ InRegions old q ∨ InRegions freed q

/-- **What a step leaves of its start**, from the state `m`, where the pool is as `P` says and has the lines `old`, to `m'`; it may free the blocks `freed`. `tb`: the thread's base.

- `back`: what the runtime and the scratches' lines have at the end was loose;
- `shared`: what the pool, its threads and the scratches use was loose, or was theirs or a static (`ReturnW`);
- `live`: another live block stays live, and is no scratch's line;
- `same`: no other byte changed, but for those of `Code`, the stack and the frame;
- `fresh`: a live block of the end was live, or was loose;
- `news`: the blocks `news` were loose. -/
structure BuildStep [Kraken.Labels] (Code : BitVec 64 → Prop) (σ : RtState) (P : PoolSt) (old : List (BitVec 64 × Nat)) (tb : BitVec 64) (freed : List (BitVec 64 × Nat)) (m : MachineData)
    (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (news : List (BitVec 64 × Nat)) (m' : MachineData) : Prop where
  back : ∀ q, RtMem σ' T' sc'.lines m'.dmem q → Loose σ old freed m.dmem q
  shared : ∀ q, (PoolMem pool' wp' T' m'.dmem q ∨ 2 ≤ T' ∧ LateMem σ' T' sc'.tbs q) ∨ InRegions (sc'.regions T') q → Loose σ old freed m.dmem q ∨ ReturnW σ tb P m.dmem q
  live : ∀ b ∈ σ.live, b ∉ freed → b ∉ old → b ∈ σ'.live ∧ b ∉ sc'.blocks T'
  same : SameOutside m.dmem m'.dmem fun q ↦ Loose σ old freed m.dmem q ∨ ReturnW σ tb P m.dmem q ∨ Code q
  fresh : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → Loose σ old freed m.dmem q
  news : ∀ b ∈ news, ∀ q, InRange b.1 b.2 q → Loose σ old freed m.dmem q

section
variable [Kraken.Labels] {σ : RtState} {tb q : BitVec 64} {P : PoolSt} {d : DataMem} {T : Nat} {tbs : Nat → BitVec 64}

/-- The words that the start of a thread writes are among the statics that a call may change. -/
theorem return_start (h : StartStatic q) : ReturnW σ tb P d q :=
  let ⟨l, hl, hq⟩ := h
  .inl ⟨_, List.mem_map.mpr ⟨l, List.mem_append_right _ hl, rfl⟩, hq⟩

/-- **The statics that the calls share** may change in a call, but for the count of panics. -/
theorem return_stat (h : StatByte tb q) : ReturnW σ tb P d q ∨ InRange (addrOf globalPanicCountLabel) 8 q := by
  have st : ∀ l ∈ returnStatics, InRange (addrOf l.1) l.2 q → ReturnW σ tb P d q := fun l hl hq ↦ .inl ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hq⟩
  have lc : ∀ l ∈ returnLocals, InRange (tb + addrOf l.1) l.2 q → ReturnW σ tb P d q := fun l hl hq ↦ .inr (.inl ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hq⟩)
  rcases h with ⟨l, hl, hq⟩ | h | ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩
  · simp only [readyStatics, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .inr hq | exact .inl (st _ (by simp [returnStatics]) hq)
  · exact .inl (return_start h)
  · simp only [topoStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (st (envLockLabel, 12) (by simp [returnStatics]) hq)
    · exact .inl (st (statxStateLabel, 1) (by simp [returnStatics]) hq)
    · exact .inl (lc (keysDtpoffLabel, 24) (by simp [returnLocals]) hq)
    · exact .inl (st (hrkOsFunctions, 8) (by simp [returnStatics]) hq)
    · exact .inl (st (hrkDevice, 8) (by simp [returnStatics]) hq)
    · exact .inl (st (hrkAvail, 1) (by simp [returnStatics]) hq)
    · exact .inl (st (hrkInsecure, 1) (by simp [returnStatics]) hq)
  · simp only [spawnStatics, List.cons_append, List.nil_append, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | hr
    · exact .inl (st (spawnMinLabel, 8) (by simp [returnStatics]) hq)
    · exact .inl (st (minStackDlsymLabel, 8) (by simp [returnStatics]) hq)
    · exact .inl (st (envLockLabel, 12) (by simp [returnStatics]) hq)
    · exact .inl (lc (spawnHooksDtpoffLabel, 16) (by simp [returnLocals]) hq)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact .inl (return_start ⟨l, hl, hq⟩)

omit [Kraken.Labels] in
/-- A range with the same word at both ends has the same bytes. -/
theorem zero_same {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : ProverAsm.Runtime.WordAt d a n v) (h' : ProverAsm.Runtime.WordAt d' a n v) (hq : InRange a n q) : d'.get? q = d.get? q := by
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  exact (h'.byte hi).trans (h.byte hi).symm

end

variable [Host] {rt : Runtime} {S T n : Nat} {σ σ' : RtState} {tb : BitVec 64} {off : Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {a : BuildArgs} {pool wp : BitVec 64} {sc sc' : Scratches} {m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {q : BitVec 64}

local notation "cellW" => tb + addrOf workerIdDtpoffLabel

/-- **The build with a pool that is there, as a step.** -/
theorem warm_step (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hE : BuildEndAt rt S σ σ' T pool wp cellW tb sc lines (onFoot a m) m m') :
    BuildStep (InRange (frameRegion S m).1 (frameRegion S m).2) σ (.warm T pool wp sc) (sc.blocks T) tb (buildFreed a m) m σ' T pool wp { sc with lines := lines } (witnessBlocks m'.dmem (proveBuildLoc.witness m)) m' := by
  have hla := F.runtime.2.2.1
  have hs := F.build_same hE
  have hP : PoolReady σ T pool wp cellW sc m.dmem := F.ready
  obtain ⟨_, -, -, -, -, -, hD, hk, -, -, -, hfresh, -⟩ := hE
  have hln : ∀ {i q}, i < T → InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → InRegions (sc.blocks T) q := fun hi hq ↦ ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩, hq⟩
  have htk : ∀ {q}, InRegions a.taken q → InRegions (buildFreed a m) q := fun ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_append_left _ hb, hq⟩
  have hrt : ∀ {q}, RtMem σ T sc.lines m.dmem q ∨ InRegions a.taken q → Loose σ (sc.blocks T) (buildFreed a m) m.dmem q := by
    rintro q ((h | h | ⟨i, hi, h⟩) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hln hi h)))
    · exact .inr (.inr (.inr (htk h)))
  have hln' : ∀ i < T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → Loose σ (sc.blocks T) (buildFreed a m) m.dmem q := fun i hi q h ↦ hrt (hD.2.2.2.2.1 i hi q h)
  have hpl : ∀ {q}, PoolMem pool wp T m.dmem q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q → ReturnW σ tb (.warm T pool wp sc) m.dmem q := by
    rintro q (h | ⟨h2, h⟩)
    · exact .inr (.inr (.inl h))
    · exact (lateMem_iff.mp h).elim (fun h ↦ .inr (.inr (.inr (.inr (.inr ⟨h2, h⟩))))) return_start
  have hcl : ∀ {i q}, i < T → InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ReturnW σ tb (.warm T pool wp sc) m.dmem q := fun hi hq ↦ .inr (.inr (.inr (.inl (cell_regions hi hq))))
  exact {
    back := fun q h ↦ by
      rcases h with h | h | ⟨i, hi, h⟩
      · rcases hD.2.2.2.2.2.2.1 q h with h | h | ⟨b, hb, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact (List.mem_append.mp hb).elim (fun hb ↦ .inr (.inr (.inr (htk ⟨b, hb, h⟩)))) fun hb ↦ .inr (.inr (.inl ⟨b, hb, h⟩))
      · by_contra hn
        have hm : (m.dmem.get? q).isSome := by_contra fun h ↦ hn (.inr (.inl (by simpa using h)))
        exact isNone_not_some h (hk q (fun h ↦ hn (hrt h)) hm)
      · exact hln' i hi q h
    shared := fun q h ↦ by
      rcases h with h | ⟨r, hr, h⟩
      · exact .inr (hpl (ProverAsm.Commit.X64.Ood.pool_back hD h))
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        have hi := List.mem_range.mp hi
        rcases List.mem_cons.mp hr with rfl | hr
        · exact .inr (hcl hi h)
        · obtain rfl := List.mem_singleton.mp hr
          exact .inl (hln' i hi q h)
    live := fun b hb hf ho ↦ by
      have h0 := inRange_self (a := b.1) (hla.2.2 b hb).2.2.2.2.1
      refine ⟨hD.2.1 b hb ho fun hx ↦ hf (List.mem_append_left _ hx), fun hx ↦ ?_⟩
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
      rcases hln' i (List.mem_range.mp hi) b.1 (by rw [show lineBlock (lines i) = b from e]; exact h0) with h | h | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
      · exact live_not_own hla hb h0 h
      · exact isNone_not_some h (live_mapped hla hb h0)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        exact ho (live_eq hla hb (line_live (cold := none) hP (List.mem_range.mp hj) h) h0 h ▸ hc)
      · exact hf (live_eq hla hb (F.owned c (List.mem_append_left _ hc)) h0 h ▸ hc)
    same := fun q hq ↦ hs q fun hx ↦ hq (by
      rcases hx with (h | h | h | h | h) | h | h
      · exact .inr (.inr (F.code_frame (.inl (inRange_le h (Nat.le_add_right _ 8)))))
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inr (.inl (hpl h))
      · rcases h with ⟨i, hi, h | h⟩ | h | h
        · exact .inr (.inl (hcl hi h))
        · exact .inl (.inr (.inr (.inl (hln hi h))))
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inr (htk h))))
      · exact .inr (.inr (F.code_frame h)))
    fresh := fun b hb ↦ (Classical.em (b ∈ σ.live)).imp_right fun h q hq ↦ hrt (hD.2.2.2.2.2.1 b hb h q hq)
    news := fun b hb q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      rcases ((hfresh b hb).1.2.2 i hi).1 with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact h.elim }

/-! ## The build that sets the pool up -/

section
variable {line : BitVec 64 × Nat} {M : BitVec 64 → Prop} {pool' wp' : BitVec 64} {W : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64}
  {hold bs news : List (BitVec 64 × Nat)}

/-- The memory that the ready state needs at a start with no pool: the thread's words, its scratch's line, and the buffers of `TABLES`. -/
abbrev coldMem (σ : RtState) (pool wp tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (m : MachineData) : BitVec 64 → Prop := WarmMem σ 1 pool wp (coldScratch tb off line) (tb + addrOf workerIdDtpoffLabel) m.dmem

/-- **The ready state at a start with no pool needs no more memory than that.** -/
theorem cold_ready (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m) (hu : PoolUninit m.dmem) (h2 : 2 ≤ n) (hR : ReadyState σ tb cellW off M m.dmem) :
    ReadyState σ tb cellW off (coldMem σ pool wp tb off line m) m.dmem :=
  { hR with
    pool := by
      rcases hR.pool with hc | ⟨T', p', wp', sc', -, -, h3, -⟩
      · obtain ⟨l, h1, h4⟩ := hc.scratch
        have s : ScratchAt m.dmem (scratchCell tb off) line := (F.ready.tls 0 Nat.one_pos).1
        obtain rfl := scratchAt_unique s (h1 0 Nat.one_pos).1
        exact .inl { hc with scratch := ⟨_, h1, fun p hp ↦ ⟨.inl (.inr (.inl (line_regions Nat.one_pos hp))), (h4 p hp).2⟩⟩ }
      · obtain rfl := topologyAt_unique F.ready.topo h3.1.1
        exact absurd hu (ready_not_uninit h3 h2)
    tablesMem := fun p hp ↦ .inr (.inr hp)
    thread := fun p hp ↦ .inr (.inl hp) }

private theorem cell_mem {l : Label × Nat} (hl : l ∈ proveImageAll.locals) : (tb + addrOf l.1, l.2) ∈ imageList tb := List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩)

/-- Where a byte of that memory is. -/
private theorem coldMem_kind (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m) (h : coldMem σ pool wp tb off line m q) :
    InRange (lineBlock line).1 (lineBlock line).2 q ∨ ((∃ r ∈ imageList tb, InRange r.1 r.2 q) ∧ (ReturnW σ tb (.cold line) m.dmem q ∨ InRange cellW 8 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q)) ∨
      InRegions (gPowBlocks m.dmem) q := by
  have cl : InRange (scratchCell tb off) scratchCellBytes q → (∃ r ∈ imageList tb, InRange r.1 r.2 q) ∧ (ReturnW σ tb (.cold line) m.dmem q ∨ InRange cellW 8 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) := fun hq ↦ by
    rw [scratchCell_obj F.loader.scratch] at hq
    exact ⟨⟨_, cell_mem (l := (scratchDtpoffLabel, scratchCellBytes)) (by decide +kernel), hq⟩, .inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(scratchDtpoffLabel, scratchCellBytes), by simp [returnLocals], rfl⟩, hq⟩))⟩
  have wk : InRange cellW 8 q → (∃ r ∈ imageList tb, InRange r.1 r.2 q) ∧ (ReturnW σ tb (.cold line) m.dmem q ∨ InRange cellW 8 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) := fun hq ↦
    ⟨⟨_, cell_mem (l := (workerIdDtpoffLabel, 8)) (by decide +kernel), hq⟩, .inr (.inl hq)⟩
  rcases h with (h | ⟨r, hr, h⟩ | ⟨i, hi, h | h⟩ | h) | (h | h | h | h) | h
  · exact absurd h.1 (by decide)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inr (.inl (cl h))
    · obtain rfl := List.mem_singleton.mp hr
      exact .inl h
  · exact .inr (.inl (wk h))
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by decide)
  · exact .inr (.inl (cl h))
  · exact .inr (.inl (wk h))
  · exact .inr (.inl ⟨⟨_, cell_mem proveImageAll_statics.inTask, h⟩, .inr (.inr h)⟩)
  · exact .inr (.inl ⟨⟨_, cell_mem proveImageAll_statics.hooks, h⟩, .inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(spawnHooksDtpoffLabel, 16), by simp [returnLocals], rfl⟩, h⟩))⟩)
  · exact .inr (.inr h)

/-- **What the pool, its threads and the scratches use at the end** is none of the thread's own number, of `IN_TASK`, and of the buffers of `TABLES`. -/
private theorem end_user (E : EndAt rt S σ σ' T pool' wp' tb off sc' a W Q iv pi w hold bs m m') (htb : sc'.tbs 0 = tb) (h : PoolLate σ' pool' wp' T sc'.tbs m'.dmem q ∨ InRegions (sc'.regions T) q) :
    ¬ InRange cellW 8 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧ ¬ InRegions (gPowBlocks m.dmem) q := by
  have hP := E.state.ready
  have h0 : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hP.1.1
    exact h1
  have hit := E.state.itOk.1
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hi := (E.image _ (cell_mem (l := (workerIdDtpoffLabel, 8)) (by decide +kernel))).2 q hx
    rcases h with (h | ⟨h2, h⟩) | ⟨r, hr, h⟩
    · obtain ⟨b, hb, h⟩ := poolMem_live (cold := none) hP h
      exact hi.2 b hb h
    · exact (hP.2.2.1 h2 q h).2.2.1 (.inr (.inr hx))
    · obtain ⟨i, hi', hr⟩ := List.mem_flatMap.mp hr
      have hi' := List.mem_range.mp hi'
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ((hP.1.2.2.2.1 0 h0).2.2.2.2.2.1 q (.inl (by rw [htb]; exact hx))).2.2 i hi' h
      · obtain rfl := List.mem_singleton.mp hr
        exact hi.2 _ (line_live (cold := none) hP hi' h) h
  · rw [← htb] at hx
    exact h.elim (fun h ↦ hit.shared q hx (late_shared h)) (hit.scratch q hx)
  · rw [← E.tablesSame] at hx
    obtain ⟨h1, h2⟩ := E.placed.buffers q hx
    exact h.elim (fun h ↦ h1 (late_shared h)) h2

/-- **The blocks of the `Witness` of a build that sets the pool up were loose at its start.** -/
theorem ended_new {c : Cx} (hσ : c.σ0 = ProverX64V3Clmul.Runtime.withHole σ c.m0.dmem) {cut m' : MachineData} (E : c.Ended cut m') :
    ∀ b ∈ witnessBlocks m'.dmem (proveBuildLoc.witness c.m0), ∀ q, InRange b.1 b.2 q → Loose σ [lineBlock c.line] (buildFreed c.a c.m0) c.m0.dmem q := by
  obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, St, hB, -⟩ := E
  obtain ⟨a2, gone, ha, ⟨i, rfl⟩, hg, -, W1, K⟩ := St.kept
  have hr := St.regs
  obtain ⟨σ2, lines, hE⟩ := BuildPostRtTabs.toEnd hB
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, hfresh, -⟩ := hE
  rw [show proveBuildLoc.witness m1 = proveBuildLoc.witness c.m0 from frameAt_regs hr _] at hfresh
  intro b hb q hq
  obtain ⟨j, hj, rfl⟩ := range_offset hq
  rcases K.loose W1 (((hfresh b hb).1.2.2 j hj).1.imp_right fun h ↦ h.resolve_right id) with h | h | ⟨g, hgm, hx⟩
  · rw [hσ] at h
    exact h.elim .inl fun h ↦ .inr (.inl h.2)
  · exact .inr (.inl h)
  · rcases hg g hgm with rfl | ht
    · exact .inr (.inr (.inl ⟨_, List.mem_singleton_self _, hx⟩))
    · exact .inr (.inr (.inr ⟨g, List.mem_append_left _ ht, hx⟩))

/-- The pool's storage at the start: with no pool, the one line of the thread's scratch. -/
def startPool (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) : PoolSt := if cold.isSome then .cold (sc.lines 0) else .warm T pool wp sc

/-- **A pool of one thread is as no pool**: it has the thread's scratch only. -/
theorem return_one (ho : ScratchDtpoff off) (h : ReturnW σ tb (.warm 1 pool wp (coldScratch tb off line)) m.dmem q) : ReturnW σ tb (.cold line) m.dmem q := by
  rcases h with h | h | h | ⟨r, hr, h⟩ | ⟨i, h0, hi, -⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact absurd h.1 (by decide)
  · obtain ⟨i, -, hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine .inr (.inl ⟨_, List.mem_map.mpr ⟨(scratchDtpoffLabel, scratchCellBytes), by simp [returnLocals], rfl⟩, ?_⟩)
      have e : scratchCell tb off = tb + addrOf scratchDtpoffLabel := scratchCell_obj ho
      exact e ▸ h
    · obtain rfl := List.mem_singleton.mp hr
      exact .inr (.inr h)
  · omega
  · exact absurd h.1 (by decide)

/-- A step says as much for a pool's storage that has more. -/
theorem BuildStep.wider {Code : BitVec 64 → Prop} {P P' : PoolSt} {old freed : List (BitVec 64 × Nat)} (h : BuildStep Code σ P old tb freed m σ' T pool wp sc' news m')
    (hP : ∀ q, ReturnW σ tb P m.dmem q → ReturnW σ tb P' m.dmem q) : BuildStep Code σ P' old tb freed m σ' T pool wp sc' news m' :=
  { h with
    shared := fun q hq ↦ (h.shared q hq).imp_right (hP q)
    same := h.same.mono fun q hq ↦ hq.imp_right fun hq ↦ hq.imp_left (hP q) }

/-- **The build that sets the pool up, as a step.** -/
theorem cold_step (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m) (E : EndAt rt S σ σ' T pool' wp' tb off sc' a W Q iv pi w hold bs m m') (htb : sc'.tbs 0 = tb)
    (K : RetainedAt σ (coldMem σ pool wp tb off line m) m σ' tb off T pool' wp' sc' m') (Y : StaysAt S σ (coldMem σ pool wp tb off line m) tb (buildFreed a m) m σ' T pool' wp' sc' m')
    (hnew : ∀ b ∈ news, ∀ q, InRange b.1 b.2 q → Loose σ [lineBlock line] (buildFreed a m) m.dmem q) :
    BuildStep (InRange (frameRegion S m).1 (frameRegion S m).2) σ (.cold line) [lineBlock line] tb (buildFreed a m) m σ' T pool' wp' sc' news m' := by
  have hla := F.runtime.2.2.1
  have hla' := E.state.rt.2.2.1
  have hP := E.state.ready
  have hll : ∀ {q}, InRange (lineBlock line).1 (lineBlock line).2 q → lineBlock line ∈ σ.live := fun h ↦ line_live (i := 0) F.ready Nat.one_pos h
  have himg : ∀ {q}, (∃ r ∈ imageList tb, InRange r.1 r.2 q) → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun ⟨r, hr, hq⟩ ↦ ((F.image r hr).2 _ hq).2
  have huser : ∀ {q}, InRegions (sc'.regions T) q → WarmMem σ' T pool' wp' sc' cellW m'.dmem q := fun h ↦ .inl (.inr (.inl h))
  have hfl : ∀ {q}, (∃ b ∈ buildFreed a m, b ∈ σ.live ∧ InRange b.1 b.2 q) → InRegions (buildFreed a m) q := fun ⟨b, hb, _, hq⟩ ↦ ⟨b, hb, hq⟩
  -- a line at the end was loose
  have hln : ∀ {i q}, i < T → InRange (lineBlock (sc'.lines i)).1 (lineBlock (sc'.lines i)).2 q → Loose σ [lineBlock line] (buildFreed a m) m.dmem q := fun {i q} hi h ↦ by
    have hr := line_regions hi h
    rcases Y.warm q (huser hr) with hM | h' | h' | h'
    · rcases coldMem_kind F hM with h' | ⟨⟨r, hr', h'⟩, -⟩ | h'
      · exact .inr (.inr (.inl ⟨_, List.mem_singleton_self _, h'⟩))
      · exact absurd h (((E.image r hr').2 q h').2 _ (line_live (cold := none) hP hi h))
      · exact absurd h' (end_user E htb (.inr hr)).2.2
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inr (hfl h')))
  have hlive : ∀ b ∈ σ.live, b ∉ buildFreed a m → b ∉ [lineBlock line] → (b ∈ σ'.live ∧ b ∉ sc'.blocks T) ∧ ((∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q)) := fun b hb hf ho ↦ by
    have h0 := inRange_self (a := b.1) (hla.2.2 b hb).2.2.2.2.1
    have hnl : b ∉ sc'.blocks T := fun hx ↦ by
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
      rcases hln (List.mem_range.mp hi) (q := b.1) (by rw [show lineBlock (sc'.lines i) = b from e]; exact h0) with h | h | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
      · exact live_not_own hla hb h0 h
      · exact isNone_not_some h (live_mapped hla hb h0)
      · obtain rfl := List.mem_singleton.mp hc
        exact ho (live_eq hla hb (hll h) h0 h ▸ hc)
      · refine hf (live_eq hla hb (F.owned c ?_) h0 h ▸ hc)
        exact List.mem_append_left _ hc
    by_cases hM : ∃ q, InRange b.1 b.2 q ∧ coldMem σ pool wp tb off line m q
    · obtain ⟨q, hq, hM⟩ := hM
      rcases coldMem_kind F hM with h | ⟨h, -⟩ | ⟨c, hc, h⟩
      · exact absurd (List.mem_singleton.mpr (live_eq hla hb (hll h) hq h)) ho
      · exact absurd hq (himg h b hb)
      · obtain rfl := live_eq hla hb (gPow_live F.tables hc) hq h
        exact ⟨⟨gPow_live E.tables (E.tablesSame ▸ hc), hnl⟩, fun q hq ↦ E.tablesBytes q ⟨b, List.mem_cons_of_mem _ hc, hq⟩⟩
    · obtain ⟨h1, h2⟩ := Y.block b hb hf fun q hq hx ↦ hM ⟨q, hq, hx⟩
      exact ⟨⟨h1, hnl⟩, h2⟩
  have hback : ∀ q, σ'.own q ∨ (m'.dmem.get? q).isNone → Loose σ [lineBlock line] (buildFreed a m) m.dmem q := fun q h ↦ by
    rcases K.back q (h.imp_right .inl) with h' | h' | ⟨b, hb, hq⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · by_cases hf : b ∈ buildFreed a m
      · exact .inr (.inr (.inr ⟨b, hf, hq⟩))
      by_cases ho : b ∈ [lineBlock line]
      · exact .inr (.inr (.inl ⟨b, ho, hq⟩))
      have hb' := (hlive b hb hf ho).1.1
      exact (h.elim (live_not_own hla' hb' hq) fun h ↦ isNone_not_some h (live_mapped hla' hb' hq)).elim
  exact {
    back := fun q h ↦ by
      rcases h with h | h | ⟨i, hi, h⟩
      · exact hback q (.inl h)
      · exact hback q (.inr h)
      · exact hln hi h
    shared := fun q h ↦ by
      obtain ⟨h1, h2, h3⟩ := end_user E htb h
      have key : WarmMem σ' T pool' wp' sc' cellW m'.dmem q → Loose σ [lineBlock line] (buildFreed a m) m.dmem q ∨ ReturnW σ tb (.cold line) m.dmem q := fun hw ↦ by
        rcases Y.warm q hw with hM | h | h | h
        · rcases coldMem_kind F hM with h | ⟨-, h | h | h⟩ | h
          · exact .inl (.inr (.inr (.inl ⟨_, List.mem_singleton_self _, h⟩)))
          · exact .inr h
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · exact .inl (.inr (.inr (.inr (hfl h))))
      rcases h with (h | ⟨hT, h⟩) | h
      · exact key (.inl (.inl h))
      · exact (lateMem_iff.mp h).elim (fun h ↦ key (.inl (.inr (.inr (.inr ⟨hT, h⟩))))) fun h ↦ .inr (return_start h)
      · exact key (huser h)
    live := fun b hb hf ho ↦ (hlive b hb hf ho).1
    same := fun q hq ↦ by
      have hm : (m.dmem.get? q).isSome := by_contra fun h ↦ hq (.inl (.inr (.inl (by simpa using h))))
      by_cases hl : ∃ b ∈ σ.live, InRange b.1 b.2 q
      · obtain ⟨b, hb, hx⟩ := hl
        exact (hlive b hb (fun h ↦ hq (.inl (.inr (.inr (.inr ⟨b, h, hx⟩))))) fun h ↦ hq (.inl (.inr (.inr (.inl ⟨b, h, hx⟩))))).2 q hx
      have ho : OffHeap σ q := ⟨fun h ↦ hq (.inl (.inl h)), fun b hb hx ↦ hl ⟨b, hb, hx⟩⟩
      by_cases hM : coldMem σ pool wp tb off line m q
      · rcases coldMem_kind F hM with h | ⟨-, h | h | h⟩ | ⟨b, hb, h⟩
        · exact absurd (.inl (.inr (.inr (.inl ⟨_, List.mem_singleton_self _, h⟩)))) hq
        · exact absurd (.inr (.inl h)) hq
        · exact zero_same F.ready.worker hP.1.2.2.1 h
        · exact zero_same F.inTask (htb ▸ E.state.inTask) h
        · exact absurd h (ho.2 b (gPow_live F.tables hb))
      by_cases hs : StatByte tb q
      · exact (return_stat hs).elim (fun h ↦ absurd (.inr (.inl h)) hq) fun h ↦ zero_same F.ready.noPanic hP.1.2.2.2.2.2.2.2.2 h
      exact Y.byte q hm ho hM hs fun h ↦ hq (.inr (.inr h))
    fresh := fun b hb ↦ (Classical.em (b ∈ σ.live)).imp_right fun h q hq ↦ by
      rcases K.back q (.inr (.inr ⟨b, hb, hq⟩)) with h' | h' | ⟨c, hc, hx⟩
      · exact .inl h'
      · exact .inr (.inl h')
      · by_cases hf : c ∈ buildFreed a m
        · exact .inr (.inr (.inr ⟨c, hf, hx⟩))
        by_cases ho : c ∈ [lineBlock line]
        · exact .inr (.inr (.inl ⟨c, ho, hx⟩))
        exact absurd (live_eq hla' hb (hlive c hc hf ho).1.1 hq hx ▸ hc) h
    news := hnew }

end

#guard_axioms warm_step
#guard_axioms cold_step
#guard_axioms ended_new

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
