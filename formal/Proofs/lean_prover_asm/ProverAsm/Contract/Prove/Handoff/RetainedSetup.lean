module

public import ProverAsm.Contract.Prove.Handoff.Retained
public import ProverAsm.Contract.Prove.ColdMovedStart
public import ProverAsm.Contract.Prove.ReadyVocab
public import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Heavy

/-!
# The memory that the process keeps over a build that sets the pool up

Such a build ends as one from a start `m1` with the pool put in place, which keeps the facts of the build's own start `m0` (`StartKept`). This module goes from the ready state
at `m0` to the one at the build's end.

- `StartKept.src`: a byte that the runtime or the heap can give at `m1` is one at `m0`;
- **`StartKept.ready`**: the ready state at `m1`, from the one at `m0`;
- **`StartKept.stays`**: what stays over the build (`StaysAt`), from the build's own start;
- **`StartKept.retained`**: the ready state at the build's end, each byte of its memory in the memory `M` at `m0`, or the runtime's, unmapped or in a live block there.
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

variable [Host] {rt rt₀ rt₁ : Runtime} {S n off T : Nat} {σ0 σ1 σ' σr : RtState} {tb p wp pool wp0 : BitVec 64}
  {gone : List (BitVec 64 × Nat)} {a a2 : BuildArgs} {m0 m1 m' : MachineData} {sc sc0 : Scratches} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {q : BitVec 64} {M : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat}
variable (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 sc0 m0)
  (K : StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) gone a2 m0 σ1 T p wp sc m1)

include K
variable (W : WarmStart rt₀ S σ1 tb off prog img steps a2 T p wp sc m1)
include W

/-- **A byte that is the runtime's or unmapped at the moved start** was the runtime's, unmapped or in a block of `gone` at the build's own start. -/
theorem loose (h : σ1.own q ∨ (m1.dmem.get? q).isNone) : σ0.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions gone q := by
  rcases h with h | h
  · exact K.own q h
  · by_contra hx
    have hm : (m0.dmem.get? q).isSome := by_contra fun h ↦ hx (.inr (.inl (by simpa using h)))
    by_cases hi : InRegions (imageRegions proveImage tb) q
    · obtain ⟨r, hr, hq⟩ := hi
      refine isNone_not_some h (BarFix.mapped (W.image r ?_).1 hq)
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (prove_sub_all.all hr)
      · exact List.mem_append_right _ (prove_sub_all.cells tb hr)
    · have f : Firm σ0 tb gone m0 q := ⟨hm, fun h ↦ hx (.inl h), hi, fun h ↦ hx (.inr (.inr h))⟩
      rw [K.same q f] at h
      exact isNone_not_some h hm

/-- **A byte that the runtime or the heap can give at the moved start is one at the build's own start.** -/
theorem src (h : SrcByte σ1 m1 q) : SrcByte σ0 m0 q := by
  rcases h with h | h | ⟨b, hb, hq⟩
  · exact K.loose_src (K.loose W (.inl h))
  · exact K.loose_src (K.loose W (.inr h))
  · exact (K.fresh b hb).elim (fun h ↦ .inr (.inr ⟨b, h, hq⟩)) fun h ↦ K.loose_src (h q hq)

include F

/-- **The ready state at the moved start**, with the memory `WarmMem` of the pool that the setup made: safe, and each byte in `M`, or the runtime's, unmapped or in a block of `gone` at
the build's own start. Of the ready state at `m0` only clauses that do not name its runtime `σr` are used. -/
theorem ready (hT : T < 2 ^ 64) (h2 : 2 ≤ T) (hR : ReadyState σr tb (tb + addrOf workerIdDtpoffLabel) off M m0.dmem) :
    ReadyState σ1 tb (tb + addrOf workerIdDtpoffLabel) off (WarmMem σ1 T p wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem) m1.dmem ∧
      MemSafe proveImageAll σ1 (WarmMem σ1 T p wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem) ∧
      ∀ q, WarmMem σ1 T p wp sc (tb + addrOf workerIdDtpoffLabel) m1.dmem q → M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions gone q := by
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
      · exact .inr h
    · rw [W.tbs, W.offEq] at hq
      exact .inl (hR.thread q hq)
    · rw [hgs] at hq
      exact .inl (hR.tablesMem q hq)

/-- **The ready state at the end of a build that sets the pool up**: from the build's result at the moved start, the memory that is kept, and where each of its bytes was at the build's
own start. -/
theorem retained (hT : T < 2 ^ 64) (h2 : 2 ≤ T) (hR : ReadyState σr tb (tb + addrOf workerIdDtpoffLabel) off M m0.dmem)
    (hE : BuildEndAt rt₁ S σ1 σ' T p wp (tb + addrOf workerIdDtpoffLabel) tb sc lines (onFoot a2 m1) m1 m') (hh : HoleKept m1 m') :
    RetainedAt σ0 M m0 σ' tb off T p wp { sc with lines := lines } m' := by
  obtain ⟨h1, h3, h4⟩ := K.ready F W hT h2 hR
  have h := W.retained h1 h3 hE hh
  exact ⟨h.ready, fun q hq ↦ K.src W (h.back q hq), fun q hq ↦ (h.src q hq).elim (fun hx ↦ (h4 q hx).imp_right K.loose_src) fun hx ↦ .inr (K.src W hx)⟩

omit F K W in
/-- **The start's line is of the ready state's memory.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.WarmStartAt.line_sub {line : BitVec 64 × Nat} (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hR : ReadyState σr tb (tb + addrOf workerIdDtpoffLabel) off M m0.dmem) (hq : InRange (lineBlock line).1 (lineBlock line).2 q) : M q := by
  have s : ScratchAt m0.dmem (scratchCell tb off) line := (F.ready.tls 0 Nat.one_pos).1
  rcases hR.pool with hc | ⟨T', p', wp', sc', e1, e2, h3, -, hin⟩
  · obtain ⟨l, h1, h4⟩ := hc.scratch
    rw [scratchAt_unique s (h1 0 Nat.one_pos).1] at hq
    exact (h4 q hq).1
  · have h0 : 0 < T' := by
      obtain ⟨_, _, -, -, -, -, h⟩ := h3.1.1
      exact h
    have s' := (h3.1.2.2.2.1 0 h0).1
    rw [e1, e2] at s'
    rw [scratchAt_unique s s'] at hq
    exact (hin q (.inr (.inl (line_regions h0 hq)))).1

omit F K W in
/-- **What stays over a build that sets the pool up**, from the build's own start. -/
theorem stays {line : BitVec 64 × Nat} (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (K : StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) gone a2 m0 σ1 T p wp sc m1) (W : WarmStart rt₀ S σ1 tb off prog img steps a2 T p wp sc m1)
    (hg : ∀ b ∈ gone, b = lineBlock line ∨ b ∈ a.taken) (ha : a2 = a ∨ a2 = a.freeLanes) (hr : m1.regs = m0.regs) (hT : T < 2 ^ 64) (h2 : 2 ≤ T)
    (hR : ReadyState σr tb (tb + addrOf workerIdDtpoffLabel) off M m0.dmem)
    (hE : BuildEndAt rt₁ S σ1 σ' T p wp (tb + addrOf workerIdDtpoffLabel) tb sc lines (onFoot a2 m1) m1 m') :
    StaysAt S σ0 M tb (buildFreed a m0) m0 σ' T p wp { sc with lines := lines } m' := by
  obtain ⟨h1, h3, h4⟩ := K.ready F W hT h2 hR
  have hla := F.runtime.2.2.1
  have hgone : ∀ q, InRegions gone q → M q ∨ ∃ b ∈ buildFreed a m0, b ∈ σ0.live ∧ InRange b.1 b.2 q := fun q ⟨g, hgm, hq⟩ ↦ by
    rcases hg g hgm with rfl | ht
    · exact .inl (F.line_sub hR hq)
    · exact .inr ⟨g, List.mem_append_left _ ht, K.goneLive g hgm (Nat.lt_of_le_of_lt (Nat.zero_le _) hq), hq⟩
  have hloose : ∀ q, σ0.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions gone q →
      M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone ∨ ∃ b ∈ buildFreed a m0, b ∈ σ0.live ∧ InRange b.1 b.2 q := fun q h ↦ by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact (hgone q h).imp_right fun h ↦ .inr (.inr h)
  exact {
    byte := fun q hm ho hM hs hf ↦ by
      -- the byte at the moved start
      have key : m1.dmem.get? q = m0.dmem.get? q ∧ ¬ Shared σ1 T p wp (tb + addrOf workerIdDtpoffLabel) sc m1.dmem q ∧ ¬ InRegions (sc.regions T) q := by
        by_cases hx : InRegions (proveImage.writable ++ proveImage.cells tb) q
        · obtain ⟨r, hr, hq⟩ := hx
          have own : OwnThread tb (tb + addrOf workerIdDtpoffLabel) off q → False := fun h ↦ hM (hR.thread q h)
          rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
            rcases statics_shared l (prove_sub_all.statics hl) with h | h | rfl | rfl | rfl
            · exact absurd (stat_ready h hq) hs
            · exact absurd (.inr (.inl ⟨l, h, hq⟩)) hs
            · exact absurd (.inr (.inr (.inl ⟨(addrOf statxStateLabel, 1), by simp [topoStatics], hq⟩))) hs
            · exact absurd (.inr (.inr (.inl ⟨(addrOf hrkOsFunctions, 8), by simp [topoStatics, hrkOsFunctions], hq⟩))) hs
            · exact K.table q hq
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
            rcases locals_shared l (prove_sub_all.locals hl) with rfl | rfl | rfl | rfl | rfl
            · exact (own (.inl (by rw [scratchCell_obj F.loader.scratch]; exact hq))).elim
            · exact (own (.inr (.inl hq))).elim
            · exact (own (.inr (.inr (.inl hq)))).elim
            · exact absurd (.inr (.inr (.inl ⟨(tb + addrOf keysDtpoffLabel, 24), by simp [topoStatics], hq⟩))) hs
            · exact (own (.inr (.inr (.inr hq)))).elim
        · obtain ⟨e, -, h⟩ := K.idle hm ho hx
          exact ⟨e, h⟩
      obtain ⟨e, hsh, hsc⟩ := key
      have hn : ¬ SrcByte σ1 m1 q := fun h ↦ by
        rcases K.src W h with h | h | ⟨b, hb, h⟩
        · exact ho.1 h
        · exact isNone_not_some h hm
        · exact ho.2 b hb h
      have ef : frameRegion S m1 = frameRegion S m0 := by unfold frameRegion; rw [rspOf_regs hr]
      exact (W.byte_same hE (e ▸ hm) (fun h ↦ hn (.inl h)) (by rw [ef]; exact hf) (fun h ↦ hM (hR.thread q (.inr (.inr (.inl h)))))
        (fun ⟨b, hb, h⟩ ↦ hn (.inr (.inr ⟨b, W.taken_live hb, h⟩))) (fun h ↦ hsh (late_shared h)) hsc).trans e
    block := fun b hb hn hM ↦ by
      have hng : ∀ q, InRange b.1 b.2 q → ¬ InRegions gone q := fun q hq hx ↦ (hgone q hx).elim (hM q hq) fun ⟨c, hc, hcl, hx⟩ ↦ hn (live_eq hla hb hcl hq hx ▸ hc)
      have firm := fun q hq ↦ F.firm_live hb hq (hng q hq)
      have h0 := inRange_self (a := b.1) (hla.2.2 b hb).2.2.2.2.1
      have hb1 := K.live b hb fun hx ↦ hng _ h0 ⟨b, hx, h0⟩
      obtain ⟨h5, h6⟩ := W.kept hE hb1
        (fun q hq ⟨c, hc, hx⟩ ↦ hn (List.mem_append_left _ (freeLanes_taken ha (live_eq W.runtime.2.2.1 hb1 (W.taken_live hc) hq hx ▸ hc))))
        (fun q hq ↦ (K.off q (firm q hq)).2) fun q hq h ↦ (K.off q (firm q hq)).1 (late_shared h)
      exact ⟨h5, fun q hq ↦ (h6 q hq).trans (K.same q (firm q hq))⟩
    warm := fun q hq ↦ by
      rcases (W.stays h1 h3 hE).warm q hq with h | h | h | ⟨b, hb, hbl, h⟩
      · exact (h4 q h).elim .inl (hloose q)
      · exact hloose q (K.loose W (.inl h))
      · exact hloose q (K.loose W (.inr h))
      · have hb' : b ∈ buildFreed a m0 := by
          rcases List.mem_append.mp hb with hb | hb
          · exact List.mem_append_left _ (freeLanes_taken ha hb)
          · exact List.mem_append_right _ (K.trace ▸ hb)
        exact (K.fresh b hbl).elim (fun hl ↦ .inr (.inr (.inr ⟨b, hb', hl, h⟩))) fun hl ↦ hloose q (hl q h) }

end StartKept

end

#guard_axioms StartKept.src
#guard_axioms StartKept.ready
#guard_axioms StartKept.retained
#guard_axioms StartKept.stays

end ProverAsm.Contract.Prove.EntryImage
