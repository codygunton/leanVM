module

public import ProverAsm.Witness.LaterCall
public import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Layout.X64.Build.S4.Args
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Witness.Place.Entry
import ProverAsm.Heavy

/-!
# One state at the entry of a table's fill with a pool of two threads (x86-64)

**`fill_two`**: all premises of the clause on the fills hold together at one state of `ColdLib.host2` with two threads and a pool that is set up: the call of `SET`'s fill. **`fill_two_returns`**: so the clause says something there.

- The pool, the runtime and `TABLES` are those of a later call of the prover (`Witness/LaterCall.lean`): the pool's setup of the small host, then the two buffers of `TABLES` and one more block.
- The arguments and the rest of the image are those of `ColdFill.lean`. Each window has the height `64`, so the fill has two tasks for the pool.

**What it does not show**: that a run of the prover comes to this state, or that the worker has started. Its handle is not set yet. The C library of this host makes no thread.
-/

namespace ProverAsm.Witness.ColdFill

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Layout ProverAsm.Layout.TableFill
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL dL bufs own_sub)

@[expose] public section

section
variable [Kraken.Labels] [End] (G C : Label → Nat)

/-- The bytes that are as at the later call: the heap and the statics. -/
def Later (p : BitVec 64) : Prop := (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000) ∨ ∃ s ∈ proveImageAll.statics, InRange (addrOf s.1) s.2 p

open Classical in
/-- The memory: the later call's heap and statics, the rest as in `ColdFillState.lean`. Every byte below `0x40001000`. -/
@[irreducible] noncomputable def dT : DataMem :=
  writeBytes ∅ 0#64 (fun i ↦ ((if Later (BitVec.ofNat 64 i) then dL G C else dC G C).get? (BitVec.ofNat 64 i)).getD 0) 0x40001000

/-- The state at the fill's entry. -/
noncomputable def mT : MachineData := { mC G C with dmem := dT G C }

/-- **The call**: `SET`'s fill with the pool of two threads; `B` bytes of stack for the C library, `S` for the fill. -/
noncomputable def callT (B S : Nat) : Call where
  rt := wrt B
  S := S
  σ := σL
  T := 2
  pool := pE
  wp := wE
  cell := cellW
  tb := tbP
  sc := scW C
  kind := .set
  a := argsC
  m0 := mT G C
  cold := none

end

end

public section

variable [Host] [End] {G C : Label → Nat} {B S : Nat} {q : BitVec 64}

/-! ## The memory -/

omit [Host] [End] in
private theorem some_getD {d : DataMem} {p : BitVec 64} (h : (d.get? p).isSome) : some ((d.get? p).getD 0) = d.get? p := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  rw [hx]
  rfl

open Classical in
theorem dT_get (p : BitVec 64) : (dT G C).get? p = if p.toNat < 0x40001000 then some (((if Later p then dL G C else dC G C).get? p).getD 0) else none := by
  unfold dT
  rw [get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  by_cases h : p.toNat < 0x40001000
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem dT_some (h : q.toNat < 0x40001000) : ((dT G C).get? q).isSome := by
  rw [dT_get, ite_eq_left h]
  rfl

theorem dT_later (h : Later q) (hq : q.toNat < 0x40001000) : (dT G C).get? q = (dL G C).get? q := by
  rw [dT_get, ite_eq_left hq, ite_eq_left h]
  exact some_getD (LaterCall.dL_some hq)

theorem dT_cold (h : ¬ Later q) (hq : q.toNat < 0x40001000) : (dT G C).get? q = (dC G C).get? q := by
  rw [dT_get, ite_eq_left hq, ite_eq_right h]
  exact some_getD (dX_some hq)

theorem dT_heap (h : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) : (dT G C).get? q = (dL G C).get? q := dT_later (.inl h) (by omega)

theorem dT_static (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) (h : InRange (addrOf s.1) s.2 q) : (dT G C).get? q = (dL G C).get? q :=
  dT_later (.inr ⟨s, hs, h⟩) (by have := static_low hF hs h; omega)

omit [End] in
theorem not_later (hF : HostFacts G C) (h : 0x20000000 ≤ q.toNat) : ¬ Later q := by
  rintro (hx | ⟨s, hs, hx⟩)
  · omega
  · have := static_low hF hs hx
    omega

/-- The arguments and the threads' block are as in `ColdFillState.lean`. -/
theorem dT_args (hF : HostFacts G C) (h : 0x20000000 ≤ q.toNat ∧ q.toNat < 0x40001000) : (dT G C).get? q = (dC G C).get? q := dT_cold (not_later hF h.1) h.2

/-- The dispatcher's block is as at the later call too. -/
theorem dT_block (hF : HostFacts G C) (h : 0x28000000 ≤ q.toNat ∧ q.toNat < 0x40001000) : (dT G C).get? q = (dL G C).get? q := by
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := WarmProve.windows_at hF
  rw [dT_args hF (by omega), dC_high hF h.1, LaterCall.dL_high hF (by omega) (by omega), WarmProve.dW_off (by omega) (by omega) (by omega)]

theorem dT_fixed (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : (dT G C).get? q = (dC G C).get? q := by
  obtain ⟨h1, h2⟩ := WarmProve.fixed_off hF hr hq
  refine dT_cold ?_ (by omega)
  rintro (hx | ⟨s, hs, hx⟩)
  · omega
  · exact h2 s hs hx

theorem fileT (hF : HostFacts G C) : FileAt proveImageAll (dT G C) := (fileC hF).of_same fun _ hr _ hq ↦ dT_fixed hF hr hq

/-! ## Where the pool and the threads are -/

/-- **The bytes that the pool and its threads use**: the pool's blocks and the worker's record, the threads' words, and statics but `TABLES`. -/
theorem work_at (hF : HostFacts G C) (h : DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) :
    ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ ¬ (0x10000300 ≤ q.toNat ∧ q.toNat < 0x10000310) ∧ ¬ (0x10000340 ≤ q.toNat ∧ q.toNat < 0x10000350)) ∨ (∃ i < 2, ThreadWord tbE i q) ∨ ∃ s ∈ proveImageAll.statics, s ≠ (gPowTablesLabel, 56) ∧ InRange (addrOf s.1) s.2 q := by
  have arr : ∀ q, InRange wE (workerBytes * 2) q → (dT G C).get? q = (WarmProve.dW G C).get? q := fun q hq ↦ by
    have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
    rw [dT_heap (by omega)]
    exact LaterCall.dL_high hF (by omega) (by omega)
  have stat : ∀ l ∈ WarmProve.dispatchStatics, l ∈ proveImageAll.statics ∧ l ≠ (gPowTablesLabel, 56) := by decide +kernel
  have start : ∀ l ∈ startStatics, l ≠ (gPowTablesLabel, 56) := by decide +kernel
  have hc : ∀ {q}, InRange cellW 8 q → ThreadWord tbE 0 q := fun h ↦ .inl (by rw [← WarmProve.tb_eq]; exact h)
  have not_yet : ∀ i < 2, ¬ ProverAsm.Runtime.WordAt (dT G C) (onceAddr wE i) 4 0 := fun i hi hw ↦ by
    have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
    refine WarmProve.not_started (G := G) (C := C) hi (hw.of_agree fun j hj ↦ (arr _ ?_).symm)
    exact rgN' (A := 0x10000310) (n := 48) (ha i hi j hj) (by decide)
  rcases h with (h | h | h | h | h) | ⟨i, hi, ⟨-, -, hw, -⟩ | h⟩ | ⟨-, h⟩
  · have := WarmProve.pool_mem ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ ↦ arr) q).mp h)
    exact .inl (by omega)
  · obtain ⟨h1, h2⟩ := stat (topologyLabel, 24) List.mem_cons_self
    exact .inr (.inr ⟨_, h1, h2, Nat.lt_of_lt_of_le h (by decide)⟩)
  · obtain ⟨h1, h2⟩ := stat (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .inr (.inr ⟨_, h1, h2, Nat.lt_of_lt_of_le h (by decide)⟩)
  · exact .inr (.inl ⟨0, by decide, hc h⟩)
  · obtain ⟨h1, h2⟩ := stat (globalPanicCountLabel, 8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact .inr (.inr ⟨_, h1, h2, h⟩)
  · exact absurd hw (not_yet i hi)
  · exact .inr (.inl ⟨i, hi, .inl h⟩)
  · rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨l, hl, h⟩
    · obtain rfl : i = 1 := by omega
      have := rgN (A := 0x10000350) (n := 48) h (by decide)
      exact .inl (by omega)
    · exact .inr (.inl ⟨i, hi, .inr ⟨h0, l, hl, h⟩⟩)
    · exact .inr (.inr ⟨l, WarmProve.start_statics l hl, start l hl, h⟩)

omit [End] in
theorem word_at (hT : ThreadFacts C) {i : Nat} (hi : i < 2) (h : ThreadWord tbE i q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  obtain ⟨l, hl, -, h⟩ := WarmProve.word_local h
  exact WarmProve.local_block hT hi hl h

/-- The same bytes, by address. -/
theorem work_low (hF : HostFacts G C) (hT : ThreadFacts C) (h : DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) :
    (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ ¬ (0x10000300 ≤ q.toNat ∧ q.toNat < 0x10000310) ∧ ¬ (0x10000340 ≤ q.toNat ∧ q.toNat < 0x10000350)) ∨
      (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) := by
  rcases work_at hF h with h | ⟨i, hi, h⟩ | ⟨s, hs, -, h⟩
  · omega
  · have := word_at hT hi h
    omega
  · have := static_low hF hs h
    omega

omit [End] in
/-- A byte of the two scratches. -/
theorem regs_at (hT : ThreadFacts C) (h : InRegions ((scW C).regions 2) q) : ∃ i < 2, InRange (tbE i + addrOf scratchDtpoffLabel) scratchCellBytes q := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hi := List.mem_range.1 hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨i, hi, ?_⟩
    rw [← WarmProve.cell_eq hT i]
    exact h
  · exact absurd h (WarmProve.no_line (i := i))

omit [End] in
theorem regs_low (hT : ThreadFacts C) (h : InRegions ((scW C).regions 2) q) :
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := by
  obtain ⟨i, hi, h⟩ := regs_at hT h
  exact WarmProve.local_block hT hi WarmProve.scratch_mem h

/-- **No scratch is where the pool and its threads work.** -/
theorem work_regs (hF : HostFacts G C) (hT : ThreadFacts C) (h : DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) :
    ¬ InRegions ((scW C).regions 2) q := fun hx ↦ by
  have hl := regs_low hT hx
  rcases work_at hF h with h | ⟨i, hi, h⟩ | ⟨s, hs, -, h⟩
  · omega
  · obtain ⟨j, hj, hx⟩ := regs_at hT hx
    obtain ⟨l, hm, hne, h⟩ := WarmProve.word_local h
    exact WarmProve.local_ne hT hi hj hm WarmProve.scratch_mem hne h hx
  · have := static_low hF hs h
    omega

omit [Host] [End] in
theorem scratch_regs {i : Nat} (hi : i < 2) (h : InScratch (scratchCell ((scW C).tbs i) (scW C).off) ((scW C).lines i) q) :
    InRegions ((scW C).regions 2) q :=
  h.elim (fun h ↦ ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩) fun h ↦ absurd h (WarmProve.no_line (i := i))

/-- The dispatcher's `IN_TASK` is neither. -/
theorem task_off (hF : HostFacts G C) (hT : ThreadFacts C) (h : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q) :
    ¬ (DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) ∧ ¬ InRegions ((scW C).regions 2) q := by
  have h0 : InRange (tbE 0 + addrOf inTaskDtpoffLabel) 1 q := by rw [← WarmProve.tb_eq]; exact h
  have h1 := WarmProve.local_at hT (i := 0) (by decide) WarmProve.inTask_mem h0
  dsimp only at h1
  have n1 : ((inTaskDtpoffLabel, 1) : Label × Nat) ≠ (workerIdDtpoffLabel, 8) ∧ ((inTaskDtpoffLabel, 1) : Label × Nat) ≠ (scratchDtpoffLabel, scratchCellBytes) := by decide +kernel
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases work_at hF hx with hx | ⟨i, hi, hx⟩ | ⟨s, hs, -, hx⟩
    · omega
    · rcases hx with hx | ⟨hi0, l, hl, hx⟩
      · exact WarmProve.local_ne hT (by decide) hi WarmProve.inTask_mem WarmProve.worker_mem n1.1 h0 hx
      · have := WarmProve.local_at hT hi (WarmProve.start_mem hl) hx
        omega
    · have := static_low hF hs hx
      omega
  · obtain ⟨j, hj, hx⟩ := regs_at hT hx
    exact WarmProve.local_ne hT (by decide) hj WarmProve.inTask_mem WarmProve.scratch_mem n1.2 h0 hx

/-! ## The runtime and the pool -/

theorem rtT (hF : HostFacts G C) : RtAt (wrt B) σL (dT G C) := by
  obtain ⟨h1, ⟨l1, l2, l3⟩, g1, g2, g3⟩ := LaterCall.heapL (G := G) (C := C) hF
  obtain ⟨-, -, c1, -⟩ := rtC (B := B) (G := G) (C := C) hF
  refine ⟨(wrt B).inv_frame _ _ _ ⟨_, h1⟩ fun p hp ↦ dT_heap (own2 (own_sub hp)).1, ⟨l1, l2, fun b hb ↦ ⟨fun i hi ↦ dT_some ?_, (l3 b hb).2⟩⟩, fun l hl ↦ ⟨?_, (g1 l hl).2⟩, g2, g3⟩
  · have := LaterCall.live_atL hb (ProverAsm.Runtime.inRange_add hi)
    omega
  · refine (c1 l hl).1.of_agree fun i hi ↦ dT_cold ?_ ?_
    all_goals
      obtain ⟨e, h2, h3⟩ := hF.slot l (List.mem_append_right _ hl)
      have e' : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
    · rintro (hx | ⟨s, hs, hx⟩)
      · omega
      · have := static_low hF hs hx
        omega
    · omega

theorem rspT : rspOf (mT G C) = 0x40000008#64 := rfl

theorem stackT (hS : S ≤ 0x1000000) (h : scratchRet (mT G C) S q) : 0x3F000008 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  have e : rspOf (mC G C) = 0x40000008#64 := rfl
  refine stackC (G := G) (C := C) hS ?_
  unfold scratchRet at h ⊢
  rw [e]
  rwa [rspT] at h

theorem rtPreT (hF : HostFacts G C) (hS : S ≤ 0x1000000) : RtPre (wrt B) S σL (mT G C) := by
  obtain ⟨h1, h2, h3⟩ := rtT (B := B) hF
  refine ⟨⟨by rw [rspT]; exact Nat.le_trans hS (by decide), by rw [rspT]; decide, fun i hi ↦ ?_⟩, h1, h2, fun q hq ho ↦ ?_, h3, fun l hl i hi hs ↦ ?_⟩
  · have := stackT (G := G) (C := C) hS (ProverAsm.Runtime.inRange_add hi)
    exact dT_some (by omega)
  · have := stackT hS hq
    have := (own2 (own_sub ho)).1
    omega
  · have := stackT hS hs
    obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

theorem poolT (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σL 2 pE wE cellW (scW C) (dT G C) := by
  have harr : ∀ q, InRange wE (workerBytes * 2) q → (dL G C).get? q = (WarmProve.dW G C).get? q := fun q hq ↦ by
    have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
    exact LaterCall.dL_high hF (by omega) (by omega)
  have block : ∀ {q : BitVec 64}, (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) → (dT G C).get? q = (dL G C).get? q :=
    fun h ↦ h.elim (fun h ↦ dT_block hF (by omega)) fun h ↦ dT_heap (by omega)
  have stat := WarmProve.dispatch_statics
  refine PoolReady.of_agree (LaterCall.poolL hF hT) ⟨rfl, rfl⟩ (rtT (B := 0) hF).2.1 (fun q _ hm ↦ dT_some ?_) (fun q hq _ ↦ ?_) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ .inl h)
    fun q ⟨i, _, hi, hx⟩ ↦ block (word_at hT hi (.inl hx))
  · rw [LaterCall.dL_get] at hm
    by_contra hx
    rw [ite_eq_right hx] at hm
    cases hm
  · rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
    · have := WarmProve.pool_mem ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ ↦ harr) q).mp h)
      exact dT_heap (by omega)
    · exact dT_static hF (stat (topologyLabel, 24) List.mem_cons_self) (Nat.lt_of_lt_of_le h (by decide))
    · exact dT_static hF (stat (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)) (Nat.lt_of_lt_of_le h (by decide))
    · exact block (word_at hT (i := 0) (by decide) (.inl (by rw [← WarmProve.tb_eq]; exact h)))
    · exact dT_static hF (stat (globalPanicCountLabel, 8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) h
    · exact block (regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩)

/-! ## `TABLES` -/

theorem gptT (hF : HostFacts G C) {i : Nat} (hi : i < 56) : (dT G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = (dL G C).get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) :=
  dT_static hF two_statics.2.1 (ProverAsm.Runtime.inRange_add hi)

theorem blocksT (hF : HostFacts G C) : gPowBlocks (dT G C) = bufs := (gPowBlocks_same fun _ hi ↦ gptT hF hi).trans (LaterCall.blocksL hF)

theorem tablesT (hF : HostFacts G C) : GPowTablesAt σL (dT G C) ∧ TablesBuilt (dT G C) := by
  refine ⟨gPowTables_same (LaterCall.tablesL hF) (fun _ hi ↦ gptT hF hi) fun q hq ↦ dT_heap ?_, (wordOf_congr fun i hi ↦ ?_).trans (LaterCall.gPow_once (bp := 0x10100750) hF).2⟩
  · rw [LaterCall.blocksL hF] at hq
    have := LaterCall.bufs_at hq
    omega
  · rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact gptT hF (by omega)

/-! ## The bytes that the call reads and writes -/

/-- The fill writes the same bytes as there. -/
theorem wsT : (callT G C B S).ws = (callC G C B S).ws := by
  have h1 : (callT G C B S).ws = argsC.regions ++ [(off (0x20000000#64) 96, 8), (tbP + addrOf inTaskDtpoffLabel, 1)] := rfl
  have h2 : (callC G C B S).ws = argsC.regions ++ [(off (0x20000000#64) 96, 8), (tbP + addrOf inTaskDtpoffLabel, 1)] := rfl
  rw [h1, h2]

/-- What the fill reads: the arguments, or something that the program only reads, or `TABLES`, or its buffers. -/
theorem srcT (hF : HostFacts G C) (h : (callT G C B S).Src q) :
    readC q ∨ (∃ r ∈ proveImageAll.fixed, InRange r.1 r.2 q) ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions bufs q := by
  rcases h with h | ⟨r, hr, h⟩ | h | h | ⟨v, hv, h⟩ | h
  · exact .inl h
  · refine .inr (.inl ⟨r, ?_, h⟩)
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact table_fixed (rodata_tables ht)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
      · exact read_fixed (buildVtables_mem initVt_mem.1)
  · exact .inr (.inr (.inl h))
  · rw [show (callT G C B S).m0.dmem = dT G C from rfl, blocksT hF] at h
    exact .inr (.inr (.inr h))
  · exact .inr (.inl ⟨_, read_fixed (buildVtables_mem (jobVt_mem v (List.mem_append_right _ hv))), slot_in h⟩)
  · exact .inr (.inl ⟨_, tls_fixed inTask_tls, h⟩)

/-- A byte may be given to the fill if it is off the pool, off the scratches, off the runtime and off the stack. -/
theorem usableT (hS : S ≤ 0x1000000) (h1 : q.toNat < 0x3F000008) (h2 : ¬ (DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q))
    (h3 : ¬ σL.own q) (h4 : GotApart q 1) (h5 : ¬ InRegions ((scW C).regions 2) q) : (callT G C B S).Usable q where
  mapped := dT_some (by omega)
  pool hx := h2 (BarFix.PoolNet.bytes hx)
  off := ⟨h3, h4, fun i hi hx ↦ h5 (scratch_regs hi hx)⟩
  stack hx := by
    have := stackT (G := G) (C := C) hS hx
    omega

theorem src_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x1000000) (h : (callT G C B S).Src q) :
    (callT G C B S).Usable q ∧ ¬ InRegions (callT G C B S).ws q := by
  have ws : InRegions (callT G C B S).ws q → (0x20000060 ≤ q.toNat ∧ q.toNat < 0x20000068) ∨ (0x21000000 ≤ q.toNat ∧ q.toNat < 0x21008000) ∨ 0x30000000 ≤ q.toNat := fun hx ↦ by
    rw [wsT] at hx
    have := wsC (B := B) (S := S) hF hx
    omega
  have own : σL.own q → 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := fun ho ↦ (own2 (own_sub ho)).1
  rcases srcT hF h with h | ⟨r, hr, h⟩ | h | h
  · unfold readC at h
    exact ⟨usableT hS (by omega) (fun hx ↦ by have := work_low hF hT hx; omega) (fun ho ↦ by have := own ho; omega) (WarmProve.got_byte hF (by omega)) fun hx ↦ by have := regs_low hT hx; omega,
      fun hx ↦ by have := ws hx; omega⟩
  · obtain ⟨h1, h2⟩ := WarmProve.fixed_off hF hr h
    refine ⟨usableT hS (by omega) (fun hx ↦ ?_) (fun ho ↦ by have := own ho; omega) (got_one ((link_ok hF).got r (List.mem_append_left _ hr)) h) fun hx ↦ by have := regs_low hT hx; omega,
      fun hx ↦ by have := ws hx; omega⟩
    rcases work_at hF hx with hx | ⟨i, hi, hx⟩ | ⟨s, hs, -, hx⟩
    · omega
    · have := word_at hT hi hx
      omega
    · exact h2 s hs hx
  · have h1 := static_low hF two_statics.2.1 h
    refine ⟨usableT hS (by omega) (fun hx ↦ ?_) (fun ho ↦ by have := own ho; omega) (WarmProve.got_byte hF (by omega)) fun hx ↦ by have := regs_low hT hx; omega,
      fun hx ↦ by have := ws hx; omega⟩
    rcases work_at hF hx with hx | ⟨i, hi, hx⟩ | ⟨s, hs, hne, hx⟩
    · omega
    · have := word_at hT hi hx
      omega
    · exact hne (WarmProve.static_one hF hs two_statics.2.1 hx h)
  · have h1 := LaterCall.bufs_at h
    refine ⟨usableT hS (by omega) (fun hx ↦ by have := work_low hF hT hx; omega) (fun ho ↦ ?_) (WarmProve.got_byte hF (by omega)) fun hx ↦ by have := regs_low hT hx; omega,
      fun hx ↦ by have := ws hx; omega⟩
    obtain ⟨b, hb, hq⟩ := h
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact (LaterCall.apartL (G := G) (C := C) hF).1 b (LaterCall.live_newL (List.mem_cons_of_mem _ hb)) i hi ho

theorem ws_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x1000000) (h : InRegions (callT G C B S).ws q) :
    (callT G C B S).Usable q ∧ ¬ PoolBytes σL 2 pE wE cellW tbE (dT G C) q ∧ (2 ≤ 2 → ¬ ThreadRo q) := by
  rw [wsT] at h
  have hq := wsC (B := B) (S := S) hF h
  have ho : ¬ σL.own q := fun ho ↦ by
    have := (own2 (own_sub ho)).1
    omega
  have hr : ¬ ThreadRo q := fun hx ↦ by
    obtain ⟨r, hr, hx⟩ := WarmProve.ro_fixed hx
    have := (WarmProve.fixed_off hF hr hx).1
    omega
  have hg : GotApart q 1 := WarmProve.got_byte hF (by omega)
  have hit : C inTaskDtpoffLabel + 1 ≤ 160 := (hF.cell _ proveImageAll_statics.inTask).2
  have key : ¬ (DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) ∧ ¬ InRegions ((scW C).regions 2) q := by
    rcases hq with hq | hq | ⟨-, hq⟩
    · exact ⟨fun hx ↦ by have := work_low hF hT hx; omega, fun hx ↦ by have := regs_low hT hx; omega⟩
    · exact ⟨fun hx ↦ by have := work_low hF hT hx; omega, fun hx ↦ by have := regs_low hT hx; omega⟩
    · exact task_off hF hT hq
  exact ⟨usableT hS (by omega) key.1 ho hg key.2, key.1, fun _ ↦ hr⟩

/-! ## The entry -/

theorem startT (hF : HostFacts G C) (hT : ThreadFacts C) : StartReady σL 2 tbE (dT G C) := by
  refine fun _ ↦ ⟨fun q hq ↦ dT_some ?_, (WarmProve.pool_places (G := G) hF hT).start, ?_⟩
  · rcases hq with hq | hq
    · have := work_low (G := G) hF hT (q := q) (.inr (.inr ⟨Nat.le_refl 2, hq⟩))
      omega
    · obtain ⟨r, hr, h⟩ := WarmProve.ro_fixed hq
      have := (WarmProve.fixed_off hF hr h).1
      omega
  · have hs : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → (dT G C).get? q = (dP G C).get? q := fun _ hr _ hq ↦ (dT_fixed hF hr hq).trans (dC_fixed hF hr hq)
    have hl : LoaderAt proveImageAll (C scratchDtpoffLabel) (mT G C) := (loaded hF).loader.of_same (m' := mT G C) hs
    have h1 := (fileT hF).slot _ threadSlots_mem.1
    have h2 := (fileT hF).slot _ threadSlots_mem.2
    exact ⟨fun l hm ↦ hl.got l (WarmProve.got_syms l hm), h1, h2, fun l hm ↦ hl.tls l (WarmProve.thread_tls l hm)⟩

/-- The pool's memory is none of the statics that a dispatch reads. -/
theorem statT (hF : HostFacts G C) (hT : ThreadFacts C) (h : PoolMem pE wE 2 (dT G C) q) : ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange cellW 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) := by
  obtain ⟨h1, h2⟩ := ((poolT hF hT).1.2.1 (Nat.le_refl 2)).statics q h
  rintro (h | h | h | h)
  · exact h1 (.inl h)
  · exact h1 (.inr (.inl h))
  · exact h1 (.inr (.inr h))
  · exact h2 h

theorem workT (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x1000000) (hq : DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q) :
    ¬ scratchRet (mT G C) S q ∧ ¬ σL.own q ∧ GotApart q 1 ∧ ¬ InRegions ((scW C).regions 2 ++ []) q := by
  have h := work_low hF hT hq
  refine ⟨fun hx ↦ by have := stackT hS hx; omega, fun ho ↦ by have := own2 (own_sub ho); omega, WarmProve.got_byte hF (by omega), ?_⟩
  rw [List.append_nil]
  exact work_regs hF hT hq

theorem roT (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x1000000) (hq : ThreadRo q) :
    ¬ scratchRet (mT G C) S q ∧ ¬ σL.own q ∧ GotApart q 1 ∧ ¬ InRegions ((scW C).regions 2) q := by
  obtain ⟨r, hr, h⟩ := WarmProve.ro_fixed hq
  have h1 := (WarmProve.fixed_off hF hr h).1
  exact ⟨fun hx ↦ by have := stackT hS hx; omega, fun ho ↦ by have := (own2 (own_sub ho)).1; omega, got_one ((link_ok hF).got r (List.mem_append_left _ hr)) h,
    fun hx ↦ by have := regs_low hT hx; omega⟩

omit [End] in
theorem staticsT (hF : HostFacts G C) : NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes := by
  obtain ⟨-, h1, h2, -⟩ := sharedC (B := 0) (S := 0) hF (Nat.zero_le _)
  exact ⟨h1, h2⟩

theorem sharedT (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x1000000) : SharedApart σL S pE wE 2 cellW (scW C) [] (mT G C) [] := by
  unfold SharedApart
  refine ⟨fun _ hq ↦ statT hF hT hq, (staticsT hF).1, (staticsT hF).2, fun _ hq ↦ workT hF hT hS hq, fun _ q hq ↦ ?_, startT hF hT⟩
  obtain ⟨h1, h2, h3, h4⟩ := roT hF hT hS hq
  exact ⟨h1, h2, h3, h4, fun _ hr ↦ absurd hr List.not_mem_nil⟩

theorem ctxT (hF : HostFacts G C) (h : readC q) : (dT G C).get? q = (dC G C).get? q := dT_args hF (by unfold readC at h; omega)

/-- **The fill's precondition holds there**, with the pool of two threads. -/
theorem entryT (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x1000000) : Entry (callT G C B S) := by
  have E := entry (B := B) hF hS
  have hl := link_ok hF
  have hf := fileT hF
  have word : ∀ {a : BitVec 64} {n : Nat}, UsizeAt (dT G C) a n → (∀ i < 8, readC (a + BitVec.ofNat 64 i)) → UsizeAt (dC G C) a n := fun h hi ↦
    ProverAsm.Contract.Layout.usizeAt_agree h fun i h8 ↦ (ctxT hF (hi i h8)).symm
  have hb : ∀ {q}, InRegions (gPowBlocks (dT G C)) q → 0x100004D0 ≤ q.toNat ∧ q.toNat < 0x101004E0 := fun h ↦ LaterCall.bufs_at (by rwa [blocksT hF] at h)
  have tls : ProverAsm.Runtime.WordAt (dT G C) (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := by
    have h : ProverAsm.Runtime.WordAt (dC G C) (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := E.tlsWord
    refine h.of_agree fun i hi ↦ dT_fixed hF (tls_fixed inTask_tls) ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  have task : ProverAsm.Runtime.WordAt (dT G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 := (taskC hF).2.2.of_agree fun i hi ↦ dT_args hF (by
    obtain ⟨e, h1, -⟩ := taskC hF
    rw [e, nat_add (by omega)]
    omega)
  have wins : ∀ w ∈ argsC.windows, w.2 = 0 ∨ w.2 = argsC.height := E.winsH
  have ctxR : ∀ i < 96, readC (off (0x20000000#64) i) := E.ctxReads
  have wslR : ∀ i < 16 * 8, readC (off (0x20000100#64) i) := E.wslReads
  have rowsR : ∀ ta : BitVec 64, UsizeAt (dC G C) (off (0x20000000#64) 24) ta.toNat → ∀ i < 8, readC (off ta (traceRowsOff .set + 24 + i)) := E.rowsReads
  have padR : ∀ pp : BitVec 64, UsizeAt (dC G C) (off (0x20000000#64) 8) pp.toNat → ∀ i < 8 * ProverAsm.Model.Witness.Tables.TableKind.set.padding.size, readC (off pp i) := E.padReads
  have reads : ∀ q, readC q → ¬ InRange (addrOf gPowTablesLabel) 56 q := fun q h ↦ (E.readsGt q h).1
  have winAt : WindowsAt (dT G C) (0x20000100#64) argsC.windows := ProverAsm.Layout.X64.Build.S4.windowsAt_agree winsC fun q hq ↦ ctxT hF (by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact wslR i hi)
  exact {
    df := rfl
    align := by
      show (rspOf (mT G C)).toNat % 16 = 8
      rw [rspT]
      decide
    rtPre := rtPreT hF hS
    ready := poolT hF hT
    shared := sharedT hF hT hS
    scr := fun q hq hs ↦ by
      have := regs_low hT hq
      have := stackT hS hs
      omega
    panicNw := E.panicNw
    tlsNw := E.tlsNw
    tlsWord := tls
    inTask := task
    self := trivial
    rcx := rfl
    winLen := rfl
    winsH := wins
    rowsLe := Nat.zero_le _
    keccakIn := fun h ↦ nomatch h
    ctxAt := ctxC fun _ hq ↦ ctxT hF hq
    winAt := winAt
    ctxNw := show (0x20000000#64).toNat + 96 ≤ 2 ^ 64 by decide
    wslNw := show (0x20000100#64).toNat + 16 * 8 ≤ 2 ^ 64 by decide
    det := fun d hd ↦ ctxC fun q hq ↦ (hd q hq).trans (ctxT hF hq)
    ctxReads := ctxR
    wslReads := wslR
    selfReads := fun _ h ↦ nomatch h
    rowsReads := fun ta h ↦ rowsR ta (word h fun i hi ↦ by rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]; exact ctxR (24 + i) (by omega))
    padReads := fun pp h ↦ padR pp (word h fun i hi ↦ by rw [ProverAsm.Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add]; exact ctxR (8 + i) (by omega))
    vts := (job_slots hl hf).2.1
    tables := fun t ht ↦ hf.table t (rodata_tables ht)
    rc := (hf.table _ (keccakFTables_sub (List.mem_singleton_self _))).1
    gInitVt := (job_slots hl hf).2.2
    rodNw := E.rodNw
    gTables := (tablesT hF).1
    built := (tablesT hF).2
    readsGt := fun q hq ↦ ⟨reads q hq, fun h ↦ by
      have hq : readC q := hq
      unfold readC at hq
      have := hb h
      omega⟩
    gbRod := fun q hq ↦ by
      have h1 := hb hq
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have := rodata_low hF hx
        omega
      · have := static_low hF two_statics.2.1 hx
        omega
    src := fun q hq ↦ src_two hF hT hS hq
    wsUse := fun q hq ↦ ws_two hF hT hS hq
    wsNw := by
      rw [wsT]
      exact E.wsNw
    wsPw := by
      rw [wsT]
      exact E.wsPw }

/-- **The pool's placement there.** -/
theorem placementT (hF : HostFacts G C) (hT : ThreadFacts C) : Wave0.Runtime.PoolPlacement σL 2 pE wE cellW (scW C) (dT G C) where
  scratch _ hq := work_regs hF hT hq
  starts _ := (WarmProve.pool_places (G := G) hF hT).start
  tables i hi q hq hx := by
    have := static_low hF two_statics.2.1 hx
    rcases hq with hq | hq
    · have := regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
      omega
    · have := word_at hT hi hq
      omega
  buffers q hq := by
    rw [blocksT hF] at hq
    have := LaterCall.bufs_at hq
    exact ⟨fun hx ↦ by have := work_low hF hT hx; omega, fun hx ↦ by have := regs_low hT hx; omega⟩

end

/-! ## On the host -/

public section

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open Frozen.P05

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

theorem threads2 : ThreadFacts (startOf cellsAt) :=
  ⟨fun l hl ↦ ⟨cells2 (ProverAsm.Witness.Place.Entry.warm_in.1 l hl).1, (ProverAsm.Witness.Place.Entry.warm_in.1 l hl).2⟩, ProverAsm.Witness.Place.Entry.warm_in.2⟩

/-- **All premises of the clause on the fills hold together with a pool of two threads.** -/
theorem fill_two : ∃ B Sw s, FillMet (wrt B) Sw (B + 124480) cellJ tbP offJ 2 s ∧ TopologyAt 2 s.data.dmem ∧ ¬ PoolUninit s.data.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨B, Sw, h1, h2, hl, -, hdk, -, hrc⟩ := library_together
  have e2 : drainFrame = 128 := rfl
  have hb : (wrt B).budget = B := rfl
  have hE := entryT (B := B) (S := B + 124480) hostFacts2 threads2 (by omega)
  refine ⟨B, Sw, ⟨mT slotOf (startOf cellsAt), Kraken.label! ProverAsm.Statement.Build.X64.setVtable.fill⟩, ⟨fun c hc ↦ code_at_prover hl c ?_,
    ⟨B, B + 51888, hrc, by omega, h2, by omega, by omega, by omega, by omega⟩, (loneLib_of_contracts hrc.1 hdk.bcmp).mem,
    ProverAsm.Statement.Build.X64.setVtable, List.mem_of_getElem? (i := 2) rfl, rfl, σL, 2, pE, wE, _, argsC, WarmProve.tb_eq.symm, rfl, hE, placementT hostFacts2 threads2⟩, hE.ready.1.1, ?_⟩
  · simp only [List.mem_append] at hc ⊢
    rcases hc with (hc | hc) | hc
    · exact .inl (.inl (.inl (.inl hc)))
    · exact .inl (.inl (.inr hc))
    · exact .inl (.inr hc)
  · intro hu
    exact absurd (((hE.ready.1.2.1 (Nat.le_refl 2)).pool.2.1).2.symm.trans hu.2) (by decide)

/-- **The clause on the fills applies there.** -/
theorem fill_two_returns : ∃ s, TopologyAt 2 s.data.dmem ∧ ¬ PoolUninit s.data.dmem ∧ Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧
    WordAt e.data.dmem (tbP + addrOf inTaskDtpoffLabel) 1 0 ∧ ∃ σ T p wp sc, Wave0.Runtime.PoolPlacement σ T p wp cellJ sc e.data.dmem) ∨ AtStop e) s := by
  obtain ⟨_, _, s, h, h1, h2⟩ := fill_two
  exact ⟨s, h1, h2, h.run fun _ _ ↦ p05_tableFillReturn_fixed⟩

end

#guard_axioms fill_two
#guard_axioms fill_two_returns

end ProverAsm.Witness.ColdFill
