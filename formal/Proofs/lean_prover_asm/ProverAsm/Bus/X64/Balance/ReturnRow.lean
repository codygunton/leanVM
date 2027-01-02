module

public import ProverAsm.Bus.X64.Balance.CutRows
import ProverAsm.Contract.Bus.LayoutPlacements
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Heavy

/-!
# The return of `leaf::prove_balance` is C8.07's cut

`AtReturn.back_row`: the state at the return (`AtReturn`) is `BalanceBack`. Besides `AtReturn.row` it says what the caller's drops free: the addresses that the drops of the proof and of the result read from memory
are those of the blocks that the call hands over, each once.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.DropGlue (vecFree arrayFree ptrOf)
open ProverAsm.Model.End (fieldOf)
open LeanVM.Protocol.Compile (Sponge)
open LeanVM.Protocol.Verifier (ColumnClaim)
open LeanVM.Prover

public section

private theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

/-- The three words of a `Vec`'s header. -/
theorem VecOf.fields {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {n : Nat} (h : VecOf d a b n) : fieldOf d a 0 = b.2 ∧ ptrOf d a 1 = b.1 ∧ fieldOf d a 2 = n := by
  obtain ⟨⟨_, -, hp, hl, -⟩, hc⟩ := h
  refine ⟨fieldOf_of_usizeAt (by rw [Nat.mul_zero, off_zero]; exact hc), ?_, fieldOf_of_usizeAt hl⟩
  unfold ptrOf
  rw [fieldOf_of_usizeAt (k := 1) hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The drop of a `Vec` frees its block**, if it has one. -/
theorem VecOf.free {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {n : Nat} (h : VecOf d a b n) (size : Nat) : vecFree d a = (vb size b).map (·.1) := by
  obtain ⟨h1, h2, -⟩ := h.fields
  unfold vecFree vb
  rw [h1, h2]
  split <;> rfl

theorem ClaimsAt.free {d : DataMem} {p : BitVec 64} {B : ClaimBufs} {cs : List ColumnClaim} (h : ClaimsAt d p B cs) :
    vecsFree 56 [0] d p = (((List.range cs.length).flatMap fun i ↦ vb 24 (B.points i, (cs.getD i default).point.length)) ++ vb 56 B.buf).map (·.1) := by
  obtain ⟨hv, -, hc⟩ := h
  obtain ⟨-, h1, h2⟩ := hv.fields
  unfold vecsFree arrayFree
  rw [h1, h2, hv.free 56, List.map_append, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun i hi ↦ ?_
  have hi := List.mem_range.mp hi
  beta_reduce
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, off_zero, List.getD_eq_getElem _ _ hi]
  exact (hc i hi).1.free 24

/-- The blocks of a side's forms in the order of their drops: the forms' own, then the array. -/
def FormBufs.drops (B : FormBufs) : List (BitVec 64 × Nat) := ((List.range 6).flatMap fun t ↦ vb 24 (B.coeffs t) ++ vb 40 (B.prods t)) ++ [(B.buf, 432)]

theorem FormsAt.free {d : DataMem} {p : BitVec 64} {B : FormBufs} {fs : Array BusForm} (h : FormsAt d p B fs) : vecsFree 72 [0, 24] d p = B.drops.map (·.1) := by
  obtain ⟨hv, -, h6, ht⟩ := h
  obtain ⟨-, h1, h2⟩ := hv.fields
  unfold vecsFree arrayFree FormBufs.drops
  rw [h1, h2, hv.free 72, List.map_append, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun t hi ↦ ?_
  obtain ⟨a1, -, a3, -⟩ := ht t (by rw [h6]; exact List.mem_range.mp hi)
  beta_reduce
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, off_zero, List.map_append]
  exact congrArg₂ _ (a1.free 24) (a3.free 40)

theorem FormBufs.drops_perm (B : FormBufs) : B.drops.Perm B.blocks := List.perm_append_singleton _ _

theorem Sent.free {c : Call} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {σ' : RtState} {m : MachineData} (h : Sent c pv sp bytes σ' m) : proofFree m.dmem (balancePs c.m0) = (pv.block 1).map (·.1) := by
  obtain ⟨-, -, ⟨⟨h1, h2, -⟩, -⟩, -⟩ := h
  have e1 : fieldOf m.dmem (off (balancePs c.m0) TranscriptTier.proofOff) 0 = pv.cap.toNat := by
    unfold fieldOf
    rw [Nat.mul_zero, BitVec.add_zero]
    exact h1.2
  have e2 : fieldOf m.dmem (off (balancePs c.m0) TranscriptTier.proofOff) 1 = pv.ptr.toNat := h2.2
  unfold proofFree vecFree VecHdr.block ptrOf
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  by_cases h0 : pv.cap = 0
  · simp [h0]
  · have h1 : pv.cap.toNat ≠ 0 := fun h' ↦ h0 (BitVec.eq_of_toNat_eq h')
    rw [ite_eq_right h0, ite_eq_right h1]
    rfl

theorem perm_blocks {α : Type} {A X Y Z D F : List α} (h : D.Perm F) : (A ++ (X ++ Y ++ Z ++ D)).Perm (A ++ Z ++ F ++ (Y ++ X)) := by
  rw [List.append_assoc A Z F, List.append_assoc A (Z ++ F), List.append_assoc (X ++ Y) Z D]
  exact .append_left _ ((List.Perm.append List.perm_append_comm (.append_left _ h)).trans List.perm_append_comm)

/-- **The state at the return is C8.07's cut**, with the blocks that the caller's drops free. -/
theorem AtReturn.back_row [Kraken.Labels] {c : Call} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8} {σ' : RtState} {st : MachineState}
    (h : AtReturn c z Fs Cs pv s sp bytes σ' st) : BalanceBack c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 st := by
  have hown : ∀ b ∈ pv.block 1, b ∈ pv.block 1 ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims := fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
  have hcl : ∀ b ∈ Cs.blocks (busProofOf c.a s).claims, b ∈ pv.block 1 ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims := fun _ hb ↦ List.mem_append_right _ hb
  have hz : ∀ b ∈ vb 24 z, b ∈ pv.block 1 ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims := fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  refine ⟨σ', _, s, sp, bytes, h.back, h.walked, h.sent.row hown, h.claims.row hcl, ⟨z.1, ⟨h.point.1.1, h.point.2⟩, held_vb hz h.point.1.le⟩,
    fun l hl ↦ (h.forms l hl).row fun _ hb ↦ List.mem_append_left _ (List.mem_append_right _ (formBlocks_mem hl _ hb)), ?_, h.claims.own fun _ hb ↦ hcl _ (List.mem_append_left _ hb)⟩
  obtain ⟨_, hrun, -⟩ := h.back.run
  have hnd := ProverAsm.Whir.Rec.Kit.own_nodup h.back.own hrun.1.2.1
  have hperm : (pv.block 1 ++ ((((List.range (busProofOf c.a s).claims.length).flatMap fun i ↦ vb 24 (Cs.points i, ((busProofOf c.a s).claims.getD i default).point.length)) ++ vb 56 Cs.buf) ++ vb 24 z ++
      (List.range 3).flatMap fun l ↦ (Fs l).drops)).Perm (pv.block 1 ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims) :=
    perm_blocks (.flatMap_left _ fun l _ ↦ (Fs l).drops_perm)
  refine ⟨_, ?_, hperm.nodup_iff.mpr hnd, fun b hb ↦ hperm.mem_iff.mp hb⟩
  unfold busFree
  rw [h.sent.free, h.claims.free, h.point.1.free 24, List.map_append, List.map_append, List.map_append, List.map_flatMap]
  congr 2
  exact List.flatMap_congr fun l hl ↦ (h.forms l (List.mem_range.mp hl)).free.symm

#guard_axioms AtReturn.back_row

end

end ProverAsm.Bus.X64.Balance.CutState
