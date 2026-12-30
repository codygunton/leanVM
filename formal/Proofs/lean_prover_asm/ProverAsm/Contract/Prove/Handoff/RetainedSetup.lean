module

public import ProverAsm.Contract.Prove.Handoff.Retained
public import ProverAsm.Contract.Prove.ColdMovedStart
public import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Heavy

/-!
# The memory that the process keeps over a build that sets the pool up

Such a build ends as one from a start `m1` with the pool put in place, which keeps the facts of the build's own start `m0` (`StartKept`). This module goes from the ready state
at `m0` to the one at the build's end.

- `StartKept.src`: a byte that the runtime or the heap can give at `m1` is one at `m0`;
- **`StartKept.ready`**: the ready state at `m1`, from the one at `m0`;
- **`StartKept.retained`**: the ready state at the build's end, each byte of its memory in the memory `M` at `m0`, or the runtime's, unmapped or in a live block there.

**Open**: the use of it for the run of `packets_run`, whose end is stated with the runtime that owns the hole: the step from that runtime to the caller's, for the ready state;
and what the run with the setup writes (`RetainedAt.seg`), which is more than `StageZ`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

namespace StartKept

/-- A byte that the setup could take is one that the runtime or the heap had. -/
theorem loose_src [Host] {S T : Nat} {σ0 σ1 : RtState} {tb cell p wp q : BitVec 64} {gone : List (BitVec 64 × Nat)} {a2 : BuildArgs} {m0 m1 : MachineData}
    {sc : Scratches} (K : StartKept S σ0 tb cell gone a2 m0 σ1 T p wp sc m1) (h : σ0.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions gone q) :
    SrcByte σ0 m0 q :=
  h.imp_right fun h ↦ h.imp_right fun ⟨b, hb, hq⟩ ↦ ⟨b, K.goneLive b hb (Nat.lt_of_le_of_lt (Nat.zero_le _) hq), hq⟩

variable [Host] {rt rt₀ rt₁ : Runtime} {S n off T : Nat} {σ0 σ1 σ' : RtState} {tb p wp pool wp0 : BitVec 64}
  {gone : List (BitVec 64 × Nat)} {a a2 : BuildArgs} {m0 m1 m' : MachineData} {sc sc0 : Scratches} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {q : BitVec 64} {M : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat}
variable (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 sc0 m0)
  (K : StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) gone a2 m0 σ1 T p wp sc m1)

include K
variable (W : WarmStart rt₀ S σ1 tb off prog img steps a2 T p wp sc m1)
include W

/-- **A byte that the runtime or the heap can give at the moved start is one at the build's own start.** -/
theorem src (h : SrcByte σ1 m1 q) : SrcByte σ0 m0 q := by
  rcases h with h | h | ⟨b, hb, hq⟩
  · exact K.loose_src (K.own q h)
  · by_contra hx
    have hm : (m0.dmem.get? q).isSome := by_contra fun h ↦ hx (.inr (.inl (by simpa using h)))
    by_cases hi : InRegions (imageRegions proveImage tb) q
    · obtain ⟨r, hr, hq⟩ := hi
      refine isNone_not_some h (BarFix.mapped (W.image r ?_).1 hq)
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (prove_sub_all.all hr)
      · exact List.mem_append_right _ (prove_sub_all.cells tb hr)
    · have f : Firm σ0 tb gone m0 q := ⟨hm, fun h ↦ hx (.inl h), hi, fun h ↦ hx (K.loose_src (.inr (.inr h)))⟩
      rw [K.same q f] at h
      exact isNone_not_some h hm
  · exact (K.fresh b hb).elim (fun h ↦ .inr (.inr ⟨b, h, hq⟩)) fun h ↦ K.loose_src (h q hq)

include F

/-- **The ready state at the moved start**, with the memory `WarmMem` of the pool that the setup made: safe, and each byte in `M`, or the runtime's, unmapped or in a live block at the
build's own start. -/
theorem ready (hT : T < 2 ^ 64) (h2 : 2 ≤ T) (hR : ReadyState σ0 tb (tb + addrOf workerIdDtpoffLabel) off M m0.dmem) :
    ReadyState σ1 tb (tb + addrOf workerIdDtpoffLabel) off (WarmMem σ1 T p wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem) m1.dmem ∧
      MemSafe proveImageAll σ1 (WarmMem σ1 T p wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem) ∧
      ∀ q, WarmMem σ1 T p wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem q → M q ∨ SrcByte σ0 m0 q := by
  have L := K.setup h2
  rw [W.offEq] at L
  have hP : PoolReady σ1 T p wp (tb + addrOf workerIdDtpoffLabel) sc m1.dmem := W.ready
  have hrt : RtAt rt₀ σ1 m1.dmem := ⟨W.runtime.2.1, W.runtime.2.2.1, W.runtime.2.2.2.2.1⟩
  have hcell : ∀ {l}, l ∈ proveImageAll.locals → (tb + addrOf l.1, l.2) ∈ proveImageAll.cells tb := fun hl ↦ List.mem_map.mpr ⟨_, hl, rfl⟩
  have hsw : ∀ q, InRange (scratchCell tb off) scratchCellBytes q ∨ InRange (tb + addrOf workerIdDtpoffLabel) 8 q →
      ∃ l ∈ proveImageAll.locals, l ≠ (spawnHooksDtpoffLabel, 16) ∧ InRange (tb + addrOf l.1) l.2 q := fun q hq ↦ by
    rcases hq with hq | hq
    · rw [scratchCell_obj F.loader.scratch] at hq
      exact ⟨(scratchDtpoffLabel, scratchCellBytes), by decide +kernel, by decide +kernel, hq⟩
    · exact ⟨(workerIdDtpoffLabel, 8), by decide +kernel, by decide +kernel, hq⟩
  have himg0 : ∀ r ∈ imageList tb, ∀ q, InRange r.1 r.2 q → ¬ SrcByte σ0 m0 q := fun r hr q hq h ↦ by
    obtain ⟨h1, h2⟩ := F.image r hr
    rcases h with h | h | ⟨b, hb, h⟩
    · exact (h2 q hq).1 h
    · exact isNone_not_some h (BarFix.mapped h1 hq)
    · exact (h2 q hq).2 b hb h
  have own_cell : ∀ q, OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q → ∃ l ∈ proveImageAll.locals, InRange (tb + addrOf l.1) l.2 q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · obtain ⟨l, hl, -, hq⟩ := hsw q (.inl hq)
      exact ⟨l, hl, hq⟩
    · obtain ⟨l, hl, -, hq⟩ := hsw q (.inr hq)
      exact ⟨l, hl, hq⟩
    · exact ⟨_, proveImageAll_statics.inTask, hq⟩
    · exact ⟨_, proveImageAll_statics.hooks, hq⟩
  have hgs : gPowBlocks m1.dmem = gPowBlocks m0.dmem := gPowBlocks_same fun i hi ↦ K.tables _ (ProverAsm.Runtime.inRange_add hi)
  have hstill : ∀ q, PoolMem p wp T m1.dmem q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ1 T sc.tbs q → ¬ Still tb m1.dmem q := by
    rintro q hq (hx | ⟨l, hl, hx⟩ | hx)
    · obtain ⟨h1, h2⟩ := W.placed.buffers q hx
      exact (poolPart_user hq).elim h1 h2
    · have hl := proveImageAll_statics.statics l hl
      rcases L.src q hq with h | h
      · obtain ⟨l', hl', -, h⟩ := hsw q h
        exact F.link.cellsOff (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩)) _ (hcell hl') q hx h
      · exact himg0 _ (static_image hl) q hx (K.loose_src h)
    · rcases L.src q hq with h | h
      · obtain ⟨l', hl', hne, h⟩ := hsw q h
        exact F.link.cellsApart l' hl' _ proveImageAll_statics.hooks hne q h hx
      · exact himg0 _ (List.mem_append_right _ (hcell proveImageAll_statics.hooks)) q hx (K.loose_src h)
  have hw : PoolWarm σ1 tb (tb + addrOf workerIdDtpoffLabel) off (WarmMem σ1 T p wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem) m1.dmem :=
    ⟨T, p, wp, sc, W.tbs, W.offEq, hP, W.places, fun q hq ↦ ⟨.inl hq, hstill q hq⟩⟩
  refine ⟨{
    topology := .inr ⟨T, hT, hP.1.1⟩
    pool := .inr hw
    starts := ⟨fun l hl ↦ (W.image _ (static_image (proveImageAll_statics.starts l hl))).1, hR.starts.noWrap,
      fun q ⟨l, hl, hq⟩ ↦ (W.image _ (static_image (proveImageAll_statics.starts l hl))).2 q hq⟩
    tables := W.tables
    tablesMem := fun q hq ↦ .inr (.inr hq)
    panic := hP.1.2.2.2.2.2.2.2.2
    env := L.std.1
    random := L.random
    inTask := W.inTask
    thread := fun q hq ↦ .inr (.inl (by rw [W.tbs, W.offEq]; exact hq)) }, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq | ⟨b, hb, hq⟩
    · obtain ⟨-, h1, h3⟩ := poolHeld_off hP hrt hq
      refine ⟨h1, h3, fun ⟨r, hr, hx⟩ ↦ ?_⟩
      rcases L.src q hq with h | h
      · obtain ⟨l, hl, -, h⟩ := hsw q h
        exact F.link.cellsOff r hr _ (hcell hl) q hx h
      · exact himg0 r (List.mem_append_left _ hr) q hx (K.loose_src h)
    · rw [W.tbs, W.offEq] at hq
      obtain ⟨l, hl, hq⟩ := own_cell q hq
      exact ⟨((W.image _ (List.mem_append_right _ (hcell hl))).2 q hq).1, (F.link.cellsGot _ (hcell hl)).at_byte hq, fun ⟨r, hr, hx⟩ ↦
        F.link.cellsOff r hr _ (hcell hl) q hx hq⟩
    · have hl := gPow_live W.tables hb
      obtain ⟨-, h1, h3⟩ := live_off hrt hl hq
      exact ⟨h1, h3, fun ⟨r, hr, hx⟩ ↦ ((W.image r (List.mem_append_left _ hr)).2 q hx).2 b hl hq⟩
  · rcases hq with hq | hq | hq
    · rcases L.src q hq with h | h
      · exact .inl (hR.thread q (h.imp_right .inl))
      · exact .inr (K.loose_src h)
    · rw [W.tbs, W.offEq] at hq
      exact .inl (hR.thread q hq)
    · rw [hgs] at hq
      exact .inl (hR.tablesMem q hq)

/-- **The ready state at the end of a build that sets the pool up**: from the build's result at the moved start, the memory that is kept, and where each of its bytes was at the build's
own start. -/
theorem retained (hT : T < 2 ^ 64) (h2 : 2 ≤ T) (hR : ReadyState σ0 tb (tb + addrOf workerIdDtpoffLabel) off M m0.dmem)
    (hE : BuildEndAt rt₁ S σ1 σ' T p wp (tb + addrOf workerIdDtpoffLabel) tb sc lines (onFoot a2 m1) m1 m') (hh : HoleKept m1 m') :
    ReadyAt σ' tb (tb + addrOf workerIdDtpoffLabel) off (WarmMem σ' T p wp { sc with lines := lines } (tb + addrOf workerIdDtpoffLabel) m'.dmem) m' ∧
      ∀ q, WarmMem σ' T p wp { sc with lines := lines } (tb + addrOf workerIdDtpoffLabel) m'.dmem q → M q ∨ SrcByte σ0 m0 q := by
  obtain ⟨h1, h3, h4⟩ := K.ready F W hT h2 hR
  have h := W.retained h1 h3 hE hh
  exact ⟨h.ready, fun q hq ↦ (h.src q hq).elim (h4 q) fun hx ↦ .inr (K.src W hx)⟩

end StartKept

end

#guard_axioms StartKept.src
#guard_axioms StartKept.ready
#guard_axioms StartKept.retained

end ProverAsm.Contract.Prove.EntryImage
