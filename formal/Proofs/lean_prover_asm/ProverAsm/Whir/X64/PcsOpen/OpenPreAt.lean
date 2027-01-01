module

public import ProverAsm.Whir.X64.PcsOpen.OpenRegions
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Runtime.DispatchRt

/-!
# `pcs::open`: the opening's precondition holds at its call

`open_pre`: at the opening's call (`OpenStart`) all of `OpenPre` holds, for the arguments `openArgs`, on the stack that is left. So no fact of the opening's precondition is left to a caller of `pcs::open` but those of its own entry.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Prover

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {σ : RtState} {d : MachineData}

omit [Kraken.Labels] in
theorem slot_slices : ∀ k < queriesSlots.length, querySlot k ∈ queriesSlices := by decide +kernel

omit [Kraken.Labels] in
theorem tables_pos : ∀ t ∈ openTables ++ pcsOpenTables ++ calleeTables, 0 < t.2.length := by decide +kernel

omit [Kraken.Labels] in
theorem ro_sizes : (∀ v ∈ openJobTables, 0 < v.2.length) ∧ ∀ j ∈ openJumps, 0 < 4 * j.2.length := by decide +kernel

theorem openRo_pos : ∀ r ∈ openRo, 0 < r.2 := by
  intro r hr
  simp only [openRo, List.mem_append] at hr
  rcases hr with ((((hr | hr) | hr) | hr) | hr) | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact ro_sizes.1 t ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact ro_sizes.2 t ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact (by decide : 0 < 16)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact (by decide : 0 < 8)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact (by decide : 0 < vtableCall + 8)
  · rw [List.mem_singleton.mp hr]; exact (by decide : 0 < 48)

/-- **The tables that the opening and its callees read**, the query counts among them, are read-only regions. -/
theorem table_reg (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) : ∀ t ∈ tableRegions (openTables ++ pcsOpenTables ++ calleeTables), RoReg S σ0 a m0 t := by
  obtain ⟨-, -, -, -, ⟨-, -, ht, hap, hsafe, -⟩, -⟩ := h
  intro t hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨-, h1, h2, h3⟩ := ht x hx
  exact ⟨tables_pos x hx, h1, fun i hi => ((hsafe _ (List.mem_append_left _ hr)).2 i hi).1, ⟨h2, h3⟩, fun r hr' => flip (hap r (List.mem_append_left _ hr') x hx)⟩

/-- **So is what the opening's jobs read.** -/
theorem openRo_reg (h : PcsEntry rt S σ0 T pool wp tb cell sc a m0) : ∀ t ∈ openRo, RoReg S σ0 a m0 t := fun t ht => by
  obtain ⟨h1, h2, -⟩ := h.ro.2.1 t ht
  exact ⟨openRo_pos t ht, (h.safe.1 t ht).1, h2, h1, h.ro.2.2 t ht⟩

omit [Kraken.Labels] in
theorem query_table (h : Whir.Admissible a.μ a.ρ) : (((slotOf a).1, wordsLE (slotOf a).2) : Label × List UInt8) ∈ pcsOpenTables := List.mem_map.mpr ⟨_, slot_slices _ (slotIdx_lt h), rfl⟩

/-- **And the array of the query counts.** -/
theorem query_reg (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) : RoReg S σ0 a m0 a.queryArray := by
  have ht := table_reg h _ (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_right _ (query_table (entryOf h).adm)), rfl⟩)
  rwa [show ((Kraken.label! (slotOf a).1).toBitVec, (wordsLE (slotOf a).2).length) = a.queryArray from Prod.ext rfl (ProverAsm.Bus.X64.Balance.length_wordsLE _)] at ht

/-! ## A memory of which these bytes stay -/

/-- A word of a region that the run only reads. -/
theorem RoReg.word (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) {t : BitVec 64 × Nat} (ht : RoReg S σ0 a m0 t) {o n v : Nat} (ho : o + n ≤ t.2) (h : ProverAsm.Runtime.WordAt m0.dmem (t.1 + BitVec.ofNat 64 o) n v) : ProverAsm.Runtime.WordAt d.dmem (t.1 + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact C.same (ht.still C.entry.pre (by omega))

theorem RoReg.bytes (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) {t : BitVec 64 × Nat} (ht : RoReg S σ0 a m0 t) {bs : List UInt8} (hn : bs.length ≤ t.2) (h : BytesAt m0.dmem t.1 bs) : BytesAt d.dmem t.1 bs := fun i hi => (C.same (ht.still C.entry.pre (by omega))).trans (h i hi)

theorem RoReg.mapped_at (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) {t : BitVec 64 × Nat} (ht : RoReg S σ0 a m0 t) : Mapped d.dmem t.1 t.2 := fun i hi => by rw [C.same (ht.still C.entry.pre hi)]; exact ht.mapped i hi

/-- Read-only data stays as it was for the callees. -/
theorem Ctx.rodata (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) {ts : List (BitVec 64 × Nat)} (ht : ∀ t ∈ ts, ∀ i < t.2, Still S σ0 a m0 (t.1 + BitVec.ofNat 64 i)) (h : RodataSafe σ0 pool wp T m0.dmem ts) : RodataSafe σ pool wp T d.dmem ts :=
  fun t hr => ⟨fun i hi => by rw [C.same (ht t hr i hi)]; exact (h t hr).1 i hi, fun i hi => ⟨C.not_own (ht t hr i hi), fun hq => ((h t hr).2 i hi).2 (C.poolMem.mp hq)⟩⟩

theorem Ctx.tables (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hS : 352 ≤ S) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 352) {ts : List (Label × List UInt8)} (ht : ∀ t ∈ tableRegions ts, RoReg S σ0 a m0 t) (h : TablesAt m0 S ts) : TablesAt d (S - 352) ts := fun t hr => by
  have hreg := ht _ (List.mem_map.mpr ⟨t, hr, rfl⟩)
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h t hr
  have hoff := off_open (entryOf C.entry.pre) hS hrsp (b := (Kraken.label! t.1).toBitVec) (n := t.2.length) ⟨h4, h5⟩
  exact ⟨⟨hreg.bytes C (le_refl t.2.length) h1, h2⟩, hreg.mapped_at C, hoff.1, hoff.2⟩

/-- **A byte that stays, in no region of the caller's and not in the counts' array, is in no region of the opening's.** -/
theorem Ctx.off_all (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hS : 352 ≤ S) {g : Nat → BitVec 64} {ps : List (BitVec 64 × StackPoint)} (hnew : ∀ r ∈ newRs a g ps, NewReg new r) {RS : List (BitVec 64 × Nat)} (hp : RS.Perm (oldRs a ++ (fixRs a m0 ++ newRs a g ps)))
    {q : BitVec 64} (hq : Still S σ0 a m0 q) (h1 : ¬ InRegions (a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks) q) (h2 : ¬ InRange a.queryArray.1 a.queryArray.2 q) : ¬ InRegions RS q := by
  rintro ⟨r, hr, hin⟩
  have hr := hp.mem_iff.mp hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨r0, h0, e, h3⟩ := old_caller r hr
    exact h1 ⟨r0, caller_mem h0, by unfold InRange at hin ⊢; rw [← e]; omega⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [fixRs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hq.stack (conf_scr (entryOf C.entry.pre) hS hin)
    · exact h2 hin
  · rcases hnew r hr with ⟨h0, x, hx, e, h3⟩ | rfl
    · exact C.not_new hq ⟨x, hx, by unfold InRange at hin ⊢; rw [← e]; omega⟩
    · exact absurd hin (Nat.not_lt_zero _)

theorem shared_grind {q : BitVec 64} (h : DispatchReads pool wp T cell m0.dmem q) : TranscriptTier.GrindShared pool wp T tb cell m0.dmem q := (DispatchReads.panic_or_shared h).elim (fun h => .inr (.inl h)) .inl

/-- **The memory that the dispatches share is off the opening's stack and regions.** -/
theorem Ctx.sharedApart (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hS : 352 ≤ S) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 352) {g : Nat → BitVec 64} {ps : List (BitVec 64 × StackPoint)} (hnew : ∀ r ∈ newRs a g ps, NewReg new r)
    {RS : List (BitVec 64 × Nat)} (hp : RS.Perm (oldRs a ++ (fixRs a m0 ++ newRs a g ps))) : SharedApart σ (S - 352) pool wp T cell sc RS d [] := by
  have hE := entryOf C.entry.pre
  have hq : QueryArrayPre σ0 T pool wp tb cell sc a m0.dmem := C.entry.pre.2.2.2.2.2.2.2.2.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.shared0
  have ro : ∀ q, 2 ≤ T → ThreadRo q → Still S σ0 a m0 q := fun q hT hr => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h5 hT q hr
    exact ⟨(h6 hT).1 q (.inr hr), a2, fun h => List.not_mem_nil (a5 _ old_mem h), a1⟩
  have sub : ∀ {q}, InRegions (sc.regions T ++ RS) q → InRegions (sc.regions T) q ∨ InRegions RS q := fun ⟨r, hr, h⟩ => (List.mem_append.mp hr).imp (fun hr => ⟨r, hr, h⟩) fun hr => ⟨r, hr, h⟩
  refine ⟨fun q hq => h1 q (C.poolMem.mp hq), h2, h3, fun q hs => ?_, fun hT q hr => ?_, ?_⟩
  · have hs0 := C.shared hs
    have st := C.shared_still hs0
    obtain ⟨b1, b2, b3, b4⟩ := h4 q hs0
    refine ⟨fun h => b1 (scratch_open hE hS hrsp h), C.not_own st, b3, fun h => (sub h).elim (fun ⟨r, hr, h⟩ => b4 ⟨r, List.mem_append_left _ hr, h⟩) (C.off_all hS hnew hp st (fun ⟨r, hr, h⟩ => b4 ⟨r, List.mem_append_right _ hr, h⟩) fun h => ?_)⟩
    obtain ⟨c1, c2, -⟩ := hq.2.2.2 q h
    exact hs0.elim (fun h => c1 (shared_grind h)) c2
  · obtain ⟨b1, b2, b3, b4, b5⟩ := h5 hT q hr
    have st := ro q hT hr
    refine ⟨fun h => b1 (scratch_open hE hS hrsp h), C.not_own st, b3, b4, fun r hr' h => ?_⟩
    exact absurd ⟨r, hr', h⟩ (C.off_all hS hnew hp st (fun ⟨r, hr, h⟩ => List.not_mem_nil (b5 r hr h)) fun h => (hq.2.2.2 q h).2.2 hT hr)
  · have h := StartReady.of_agree h6 (fun hT q hq hm => by rw [C.same (C.shared_still (.inr (.inr ⟨hT, hq⟩)))]; exact hm) fun hT q hr => C.same (ro q hT hr)
    unfold StartReady StartApart StartMem at h ⊢
    rwa [C.heap.thr.2]

/-- A byte of a scratch stays: its cell's, or its lines'. -/
theorem Ctx.scratch_still (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) {q : BitVec 64} (hq : InRegions (sc.regions T) q) : Still S σ0 a m0 q := by
  have h := C.entry.pre
  have hoff : ¬ scratchRet m0 S q := h.2.2.2.2.2.2.2.2.2.2.2.1 q hq
  have hsp : ScratchPre T sc (a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks ++ tableRegions (openTables ++ pcsOpenTables ++ calleeTables)) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
    exact h
  have hold : ¬ InRange (a.oodBlock m0.dmem).1 (a.oodBlock m0.dmem).2 q := fun h => hsp q hq ⟨_, List.mem_append_left _ old_mem, h⟩
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨h1, h2⟩ := PoolReady.tlsByte C.ready0 hi (.inl hin)
    exact ⟨h1, h2, hold, hoff⟩
  · have h0 : 0 < (sc.lines i).2 := by
      have : q.toNat - (sc.lines i).1.toNat < 2 ^ 64 := by omega
      unfold InRange lineBlock lineBytes at hin
      simp only at hin
      omega
    have hb := (C.ready0.1.2.2.2.1 i hi).2.1 h0
    obtain ⟨j, hj, rfl⟩ := exists_off hin
    exact ⟨(C.rt0.2.2.1.2.2 _ hb).1 j hj, C.rt0.2.2.1.1 _ hb j hj, hold, hoff⟩

/-- **The scratches are off the opening's regions and what it reads.** -/
theorem Ctx.scratchPre (C : Ctx rt S σ0 T pool wp tb cell sc a m0 new txt σ d) (hS : 352 ≤ S) {g : Nat → BitVec 64} {ps : List (BitVec 64 × StackPoint)} (hnew : ∀ r ∈ newRs a g ps, NewReg new r)
    {RS : List (BitVec 64 × Nat)} (hp : RS.Perm (oldRs a ++ (fixRs a m0 ++ newRs a g ps))) : ScratchPre T sc (RS ++ tableRegions (openTables ++ calleeTables)) := by
  have hsp : ScratchPre T sc (a.regions ++ a.owned ++ [a.oodBlock m0.dmem] ++ a.psBufs.blocks ++ tableRegions (openTables ++ pcsOpenTables ++ calleeTables)) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := C.entry.pre
    exact h
  intro q hq hin
  have hno := hsp q hq
  obtain ⟨r, hr, h⟩ := hin
  rcases List.mem_append.mp hr with hr | hr
  · refine C.off_all hS hnew hp (C.scratch_still hq) (fun ⟨r, hr, h⟩ => hno ⟨r, List.mem_append_left _ hr, h⟩) (fun h => hno ⟨a.queryArray, List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_right _ (query_table (entryOf C.entry.pre).adm)), ?_⟩), h⟩) ⟨r, hr, h⟩
    exact Prod.ext rfl (ProverAsm.Bus.X64.Balance.length_wordsLE _)
  · refine hno ⟨r, List.mem_append_right _ ?_, h⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨t, by simp only [List.mem_append] at ht ⊢; tauto, rfl⟩

end
end
end ProverAsm.Whir.X64.PcsOpen
