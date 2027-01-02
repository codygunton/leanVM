import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpeningBytes
import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenStates
import ProverAsm.Heavy

/-!
# What `pcs::open` reads and the regions of its call, for the cut's state

- `fix_open`, `fix_t`: all that the opening's jobs and its callees only read are objects of the linked file's image;
- `regR`: the regions of the call, for `n` claims; `regR_apart`: they are apart from each other.
-/

namespace ProverAsm.Witness.OpeningCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.Bus (transcriptRun)
open ProverAsm.Statement.Bus.X64 (PsPre)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut ProverAsm.Witness.ReductionCut
open ProverAsm.Statement.Whir (StackPoint StackClaimsAt pointOf ringBlock)
open ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Witness.TwoState.OpenTwo (arrayL array_mem array_label array_other apart_array openTables_mem pcsTables_mem jobTables_mem jumps_mem callee_slots open_slots grind_slot once_slot index_mem queries_mem queries_label pcsRo_sub read_open)
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## What the opening only reads -/

theorem open_read : ∀ v ∈ (TranscriptTier.grindVtableLabel, TranscriptTier.grindClaimSym) :: (openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables), (v.1, vtableCall + 8) ∈ proveImageAll.reads := by decide +kernel

theorem open_vts : ∀ v ∈ openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (v.1, vtableCall + 8) ∈ proveImageAll.reads := fun v hv ↦ by
  refine ⟨?_, open_read v (List.mem_cons_of_mem _ hv)⟩
  simp only [List.append_assoc, List.mem_append] at hv
  rcases hv with h | h
  · exact open_slots v h
  · exact callee_slots v (by simp only [List.mem_append]; tauto)

theorem grind_read : (TranscriptTier.grindVtableLabel, 48) ∈ proveImageAll.reads := open_read _ List.mem_cons_self
theorem errno_got : "__errno_location" ∈ proveImageAll.got := errno_mem

theorem open_sizes : (∀ t ∈ openJobTables, 0 < t.2.length) ∧ (∀ j ∈ openJumps, 0 < 4 * j.2.length) ∧ (∀ t ∈ openTables ++ calleeTables, 0 < t.2.length) ∧ ∀ t ∈ pcsOpenTables, 0 < t.2.length := by decide +kernel

theorem open_tables : ∀ t ∈ (openTables ++ pcsOpenTables) ++ calleeTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length := fun t ht ↦ by
  simp only [List.mem_append] at ht
  rcases ht with (h | h) | h
  · exact ⟨openTables_mem t (List.mem_append_left _ h), open_sizes.2.2.1 t (List.mem_append_left _ h)⟩
  · exact ⟨pcsTables_mem t h, open_sizes.2.2.2 t h⟩
  · exact ⟨openTables_mem t (List.mem_append_right _ h), open_sizes.2.2.1 t (List.mem_append_right _ h)⟩

theorem fix_t [Kraken.Labels] : ∀ r ∈ tableRegions ((openTables ++ pcsOpenTables) ++ calleeTables), Fix r := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  exact ⟨(open_tables t ht).2, table_fixed (open_tables t ht).1⟩

theorem fix_grind [Kraken.Labels] : Fix (addrOf TranscriptTier.grindVtableLabel, 48) := ⟨Nat.succ_pos _, read_fixed (l := (TranscriptTier.grindVtableLabel, 48)) grind_read⟩
theorem fix_errno [Kraken.Labels] : Fix (gotAddr "__errno_location", 8) := ⟨Nat.succ_pos _, got_fixed errno_got⟩
theorem fix_array [Kraken.Labels] : Fix (addrOf arrayL, 24) := ⟨Nat.succ_pos _, table_fixed (pcsTables_mem _ array_mem)⟩

/-- **All that the opening's jobs read is an object of the image.** -/
theorem fix_open [Kraken.Labels] : ∀ r ∈ openRo, Fix r := fun r hr ↦ by
  unfold openRo at hr
  rcases List.mem_append.1 hr with hr | hr
  swap
  · obtain rfl := List.mem_singleton.1 hr
    exact fix_grind
  rcases List.mem_append.1 hr with hr | hr
  swap
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    exact ⟨Nat.succ_pos _, read_fixed (l := (v.1, vtableCall + 8)) (open_vts v hv).2⟩
  rcases List.mem_append.1 hr with hr | hr
  swap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Nat.succ_pos _, slot_fixed (once_slot _ List.mem_cons_self)⟩
    · exact fix_errno
  rcases List.mem_append.1 hr with hr | hr
  swap
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (show t ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel].map addrOf from ht)
    exact ⟨Nat.succ_pos _, tls_fixed (index_mem l hl)⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    exact ⟨open_sizes.1 t ht, table_fixed (jobTables_mem t ht)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    exact ⟨open_sizes.2.1 j hj, jump_fixed (jumps_mem j hj)⟩

/-- The table of the query counts' addresses, and a window of the `Once`'s vtable. -/
theorem label_far [Kraken.Labels] {G C : Label → Nat} (hF : HostFacts G C) : NoWrap queriesRegion.1 queriesRegion.2 ∧ ∀ p, InRange queriesRegion.1 queriesRegion.2 p → LowStack.Far p := by
  obtain ⟨-, h1, -⟩ := ProverAsm.Witness.TwoState.read_obj hF queries_label (ProverAsm.Witness.TwoState.slots_calm _ (queries_mem 0 (List.mem_range.mpr (by decide))).1) (show 16 * queriesSlots.length ≤ 0x4000 by decide)
  have h0 := (ProverAsm.Witness.TwoState.read_obj hF queries_label (ProverAsm.Witness.TwoState.slots_calm _ (queries_mem 0 (List.mem_range.mpr (by decide))).1) (show 16 * queriesSlots.length ≤ 0x4000 by decide)).1
  obtain ⟨e, -, -⟩ := ProverAsm.Witness.TwoState.part_at hF queries_label (o := 0) (n := 960) (by decide)
  rw [show addrOf queriesTableLabel + BitVec.ofNat 64 0 = addrOf queriesTableLabel from BitVec.add_zero _] at e
  have hw : NoWrap queriesRegion.1 queriesRegion.2 := by unfold NoWrap; exact Nat.le_trans h1 (by decide)
  refine ⟨hw, fun p hp ↦ .inr ?_⟩
  have := (NativeRustcX64.Sym.inRange_iff hw).1 hp
  have e' : queriesRegion.1.toNat = _ := e
  unfold ProverAsm.Witness.ImageWindows.idxAddr at e'
  omega

theorem once_wrap [Kraken.Labels] {G C : Label → Nat} (hF : HostFacts G C) : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8) := by
  have h1 := (ProverAsm.Witness.TwoState.read_obj hF (ProverAsm.Witness.TwoState.slot_label (once_slot _ List.mem_cons_self)) (ProverAsm.Witness.TwoState.slots_calm _ (once_slot _ List.mem_cons_self)) (n := vtableCallMut + 8) (by decide)).2.1
  unfold NoWrap
  exact Nat.le_trans h1 (by decide)

/-! ## The regions of the call -/

/-- The blocks that the call takes. -/
def takenP : List (BitVec 64 × Nat) := [(aQ, 409600), (aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 917504)]

/-- The call's regions but for the claims' points, each as large as it can be. -/
def bigR : List (BitVec 64 × Nat) := [(fA 960, 288), (fA 1344, 240), (fA 720, 24), (aS, 0x3000), (fA 848, 32), (aRc, 48), (aOp, 0x400), (aSl, 1536)] ++ takenP ++ [(aZ, 384)] ++ [(aPf, 0x100000)]

theorem bigR_ok : bigR.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧ ∀ r ∈ bigR, r.1.toNat + r.2 ≤ 0x11687ee0 ∨ 0x116bdc20 ≤ r.1.toNat := by unfold Apart; decide +kernel

theorem takenP_sub : ∀ b ∈ takenP ++ [(aZ, 384)], b ∈ takP := by decide +kernel

/-- The regions, for `n` claims with the points `l i`. -/
def regR (n : Nat) (l : Nat → Nat) : List (BitVec 64 × Nat) :=
  [(fA 960, 288), (fA 1344, 240), (fA 720, 24), (aS, 56 * n), (fA 848, 32), (aRc, 48), (aOp, 360), (aSl, 1536)] ++ (((List.range n).map fun i ↦ (sP i, 24 * l i)).filter (0 < ·.2)) ++ takenP ++ [(aZ, 384)] ++ [(aPf, 0x100000)]

/-- They are apart. -/
theorem regR_apart {n : Nat} {l : Nat → Nat} (hn : n ≤ 212) (hl : ∀ i, l i ≤ 15) : (regR n l).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have eS : ∀ i < 212, (sP i).toNat = 0x11687ee0 + 0x410 * i := fun i hi ↦ by unfold sP; rw [BitVec.toNat_ofNat]; omega
  have hp : ((((List.range n).map fun i ↦ (sP i, 24 * l i)).filter (0 < ·.2)) : List (BitVec 64 × Nat)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) := by
    refine List.Pairwise.filter _ (List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {i j} hi hj h ↦ .inl ?_))
    have hi := List.mem_range.1 hi
    have hj := List.mem_range.1 hj
    have := eS i (by omega)
    have := eS j (by omega)
    have := hl i
    dsimp only
    omega
  have hb : List.Forall₂ (fun r r' : BitVec 64 × Nat ↦ r.1 = r'.1 ∧ r.2 ≤ r'.2) ([(fA 960, 288), (fA 1344, 240), (fA 720, 24), (aS, 56 * n), (fA 848, 32), (aRc, 48), (aOp, 360), (aSl, 1536)] ++ (takenP ++ [(aZ, 384)] ++ [(aPf, 0x100000)])) bigR := by
    have e : ∀ L : List (BitVec 64 × Nat), List.Forall₂ (fun r r' : BitVec 64 × Nat ↦ r.1 = r'.1 ∧ r.2 ≤ r'.2) L L := fun L ↦ List.forall₂_same.2 fun _ _ ↦ ⟨rfl, Nat.le_refl _⟩
    exact .cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, by show 56 * n ≤ 0x3000; omega⟩ (.cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, Nat.le_refl _⟩ (.cons ⟨rfl, by decide⟩ (e _)))))))
  have small : ∀ {L L' : List (BitVec 64 × Nat)}, List.Forall₂ (fun r r' : BitVec 64 × Nat ↦ r.1 = r'.1 ∧ r.2 ≤ r'.2) L L' → (∀ r ∈ L, ∃ r' ∈ L', r.1 = r'.1 ∧ r.2 ≤ r'.2) ∧
      (L'.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) → L.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) := fun {L L'} h ↦ by
    induction h with
    | nil => exact ⟨fun _ h ↦ absurd h List.not_mem_nil, id⟩
    | cons h1 _ ih =>
      refine ⟨fun r hr ↦ ?_, fun hp ↦ ?_⟩
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨_, List.mem_cons_self, h1⟩
        · obtain ⟨r', h, h'⟩ := ih.1 r hr
          exact ⟨r', List.mem_cons_of_mem _ h, h'⟩
      · obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
        refine List.pairwise_cons.2 ⟨fun r hr ↦ ?_, ih.2 p2⟩
        obtain ⟨r', h, h2, h3⟩ := ih.1 r hr
        have := p1 r' h
        unfold Apart at this ⊢
        rw [h1.1, h2]
        omega
  obtain ⟨s1, s2⟩ := small hb
  have sym : ∀ {a b : BitVec 64 × Nat}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  have perm : (regR n l).Perm (([(fA 960, 288), (fA 1344, 240), (fA 720, 24), (aS, 56 * n), (fA 848, 32), (aRc, 48), (aOp, 360), (aSl, 1536)] ++ (takenP ++ [(aZ, 384)] ++ [(aPf, 0x100000)])) ++ (((List.range n).map fun i ↦ (sP i, 24 * l i)).filter (0 < ·.2))) := by
    unfold regR
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    refine List.Perm.append_left _ ?_
    have := List.perm_append_comm (l₁ := ((List.range n).map fun i ↦ (sP i, 24 * l i)).filter (0 < ·.2)) (l₂ := takenP ++ ([(aZ, 384)] ++ [(aPf, 0x100000)]))
    simpa only [List.append_assoc] using this
  refine (perm.pairwise_iff sym).2 (List.pairwise_append.2 ⟨s2 bigR_ok.1, hp, fun a ha b hb ↦ ?_⟩)
  obtain ⟨a', h1, h2, h3⟩ := s1 a ha
  have h4 := bigR_ok.2 a' h1
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hb).1
  have hi := List.mem_range.1 hi
  have := eS i (by omega)
  have := hl i
  unfold Apart
  rw [h2]
  dsimp only
  omega

#guard_axioms fix_open
#guard_axioms regR_apart

end ProverAsm.Witness.OpeningCut
