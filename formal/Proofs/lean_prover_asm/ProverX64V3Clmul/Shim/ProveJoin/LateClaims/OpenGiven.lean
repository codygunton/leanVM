import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Shared
import ProverAsm.Contract.Whir.PcsEntry
import ProverAsm.Heavy

/-!
# What `prove_execution` gives the opening of the linked file and of the threads

At a cut of `prove_execution` (`Cut`), from what it keeps of the image, the heap and its frame:

- **`Cut.pcs_image`**: the clause `PcsImage` of `pcs::open`'s entry;
- **`Cut.cells_off`**: a thread's `SCRATCH` cell is off the thread's `IN_TASK`, the pool's memory, the heap and what the program only reads. The dispatches of the Keccak reduction and of the opening ask it;
- **`Cut.image_free`**: no byte that the program only reads is one that a dispatch, the pool's threads or a scratch uses.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Whir ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Commit.X64.Keep (eq_of_inRange_one)

/-! ## The opening's constants are in the file -/

theorem open_tables : ∀ t ∈ (openTables ++ calleeTables) ++ openJobTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by heavy_decide

theorem open_jumps : ∀ j ∈ openJumps, j ∈ proveImageAll.jumps ∧ 0 < j.2.length := by heavy_decide

theorem open_tls : ∀ l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel], l ∈ proveImageAll.tls := by heavy_decide

theorem open_once : (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) ∈ proveImageAll.slots ∧ "__errno_location" ∈ proveImageAll.got := by heavy_decide

theorem open_vtables : ∀ v ∈ (openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) ++ TranscriptTier.grindVtables, (v.1, vtableCall + 8) ∈ proveImageAll.reads := by heavy_decide

/-- What the opening only reads is among what the program only reads. -/
theorem open_fixed [Host] : ∀ r ∈ openReadOnly, r ∈ proveImageAll.fixed ∧ 0 < r.2 := by
  have tab : ∀ ts : List (Label × List UInt8), (∀ t ∈ ts, t ∈ (openTables ++ calleeTables) ++ openJobTables) → ∀ r ∈ tableRegions ts, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun ts hs r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨table_fixed (open_tables t (hs t ht)).1, (open_tables t (hs t ht)).2⟩
  have vts : ∀ vs : List (Label × Label), (∀ v ∈ vs, v ∈ (openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) ++ TranscriptTier.grindVtables) →
      ∀ r ∈ vtableRegions (dispatchVtables vs), r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun vs hs r hr ↦ by
    obtain ⟨_, h, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨read_fixed (open_vtables v (hs v hv)), Nat.succ_pos _⟩
  have grind : ∀ r ∈ grindVtableRegions, r ∈ proveImageAll.fixed ∧ 0 < r.2 := vts _ fun v hv ↦ List.mem_append_right _ hv
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact grind r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact tab _ (fun t ht ↦ List.mem_append_left _ ht) r hr
  unfold openRo at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact grind r hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact vts _ (fun v hv ↦ List.mem_append_left _ hv) r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact tab _ (fun t ht ↦ List.mem_append_right _ ht) r hr
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact ⟨jump_fixed (open_jumps j hj).1, Nat.mul_pos (by decide) (open_jumps j hj).2⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (show t ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel].map addrOf from ht)
      exact ⟨tls_fixed (open_tls l hl), show 0 < 16 by decide⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨slot_fixed open_once.1, show 0 < 8 by decide⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨got_fixed open_once.2, show 0 < 8 by decide⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData} {q : BitVec 64}

namespace Cut

/-- **No byte that the program only reads is one that a dispatch, the pool's threads or a scratch uses.** -/
theorem image_free (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) (h : InRegions proveImageAll.fixed q) :
    ¬ (DispatchReads pool' wp' T' cell m.dmem q ∨ WorkerMem σ' wp' T' sc'.tbs m.dmem q) ∧ ¬ InRegions (sc'.regions T') q := ⟨C.fixed_pool h, (C.free_fixed h).scr⟩

/-- **A thread's `SCRATCH` cell** is off the thread's `IN_TASK`, the pool's memory, the live heap and what the program only reads. -/
theorem cells_off (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) {i : Nat} (hi : i < T') (h : InRange (scratchCell (sc'.tbs i) sc'.off) scratchCellBytes q) :
    q ≠ tb + addrOf inTaskDtpoffLabel ∧ ¬ PoolMem pool' wp' T' m.dmem q ∧ ¬ InRegions σ'.live q ∧ ¬ InRegions proveImageAll.fixed q := by
  have hw := C.tls_word hi (.inl h)
  have hr : InRegions (sc'.regions T') q := ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  refine ⟨fun e ↦ C.task_scr (e ▸ hr), fun hp ↦ ?_, fun ⟨b, hb, hq⟩ ↦ hw.2.2 b hb hq, fun hx ↦ (C.free_fixed hx).scr hr⟩
  obtain ⟨b, hb, hq⟩ := C.pool_heap (.inl hp)
  exact hw.2.2 b hb hq

variable (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 m)
include C

/-- **The clause on the image of `pcs::open`'s entry**, at a call from `prove_execution`, with the `ProverState` at 960 of its frame. -/
theorem pcs_image (hh : ∀ r ∈ proveImageAll.fixed, 8 ≤ r.1.toNat) : PcsImage (S - 2944) σ' T' pool' wp' tb cell sc' (xf mx 960) m := by
  have H := C.home
  have h := C.start
  have hS := C.room
  have h1 : S ≤ (rspOf mx).toNat ∧ (rspOf mx).toNat + 8 ≤ 2 ^ 64 := H.rsp
  have ret : ∀ {q}, scratchRet m (S - 2944) q → scratchRet mx S q := fun hx ↦ h.callee_ret H (by omega) (by omega) hx
  have F : ∀ {r : BitVec 64 × Nat}, r ∈ openReadOnly → ∀ {q}, InRange r.1 r.2 q → InRegions proveImageAll.fixed q := fun hr _ hq ↦ ⟨_, (open_fixed _ hr).1, hq⟩
  obtain ⟨_, _, _, _, hI⟩ := C.image
  refine ⟨C.link, ⟨fun r hr ↦ ?_, fun r hr hq ↦ (C.free_fixed (F hr hq)).task rfl⟩, fun r hr ↦ hh r (open_fixed r hr).1, fun q ⟨r, hr, hq⟩ ⟨b, hb, hq'⟩ ↦ (C.image_off (fixed_image (F hr hq))).2.2 b hb hq',
    fun q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩ ↦ ?_, ?_, fun hx ↦ hx.elim C.task_dispatch fun ⟨i, hi, hx⟩ ↦ (C.cells_off hi hx).1 rfl, fun hx ↦ (C.free_fixed (threadRo_fixed hx)).task rfl, fun b hb ↦ ?_⟩
  · have hf := open_fixed r hr
    exact ⟨hf.2, C.link.noWrap r (List.mem_append_left _ hf.1), C.link.got r (List.mem_append_left _ hf.1), fun q hq ↦ (C.free_fixed (F hr hq)).map, fun q hq ↦ (C.free_fixed (F hr hq)).rt,
      fun q hq hx ↦ (C.free_fixed (F hr hq)).stack (ret hx), fun q hq ↦ C.fixed_pool (F hr hq), fun q hq ↦ (C.free_fixed (F hr hq)).scr⟩
  · obtain rfl := List.mem_singleton.mp hr'
    refine (C.free_fixed (F (List.mem_append_right _ hr) hq)).stack (H.stkR.mpr ?_)
    have e : (xf mx 960).toNat = (rspOf mx).toNat - 2936 + 960 := H.xgf_nat (o := 960) (by omega)
    have := (inRange_iff (a := xf mx 960) (n := proverStateBytes) (by rw [e]; unfold proverStateBytes; omega)).mp hq'
    unfold proverStateBytes at this
    omega
  · obtain ⟨c, hc, hq⟩ := task_cell (tb := tb)
    exact gotApart_byte (hI.held.cellsGot c hc) hq
  · have hl := (C.kept.frame.live b hb).2
    have e1 : (rspOf m).toNat = (rspOf mx).toNat - 2944 := by rw [h.rsp]; exact H.sub (by omega)
    unfold Apart at hl ⊢
    rw [Fragment.sub_toNat h1.1] at hl
    rw [Fragment.sub_toNat (by omega), e1]
    omega

end Cut
end

#guard_axioms Cut.image_free
#guard_axioms Cut.cells_off
#guard_axioms Cut.pcs_image

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
