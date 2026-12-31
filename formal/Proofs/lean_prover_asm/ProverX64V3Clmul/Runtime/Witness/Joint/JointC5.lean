import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Commit.X64.Merkle.Spec
import ProverAsm.Commit.X64.Absorb.Placed
import ProverAsm.Commit.X64.Finish.FinSpec
import ProverAsm.Commit.X64.Finish.DropSpec
import ProverAsm.Witness.CallState
import ProverAsm.Bus.X64.Kit
import ProverAsm.Contract.Prove.ImageProject

/-!
# The credited rows of C5 on the joint host

Each row's credited theorem, its premises instantiated on `hostS` (`Joint/Host.lean`), for the runtime `wrt 64`: the
runtime's contracts at 64 bytes by `stand_contracts`, the Merkle callees' contracts by their own proofs.

- C5.02 `Merkle.new_spec`: `NewSpec (wrt 64) (608 + Sc 64) lanes`, `new`'s label its placed code's.
- C5.03 `Absorb.absorb_spec`: `AbsorbSpec (wrt 64) (absorbStack 64) 4`, from `LeafHasher::hash`'s,
  `hash_many_from_state_uninit`'s and `complete`'s proofs.
- C5.03 (complete) `Complete.complete_spec`: `CompleteSpec (fsz + hashManyStack 64) 4`.
- C5.05 (finish) `Finish.finish_spec`: `FinishSpec (wrt 64) 128 lanes`, `drop_in_place::<Progress>`'s contract from its
  placed code (`Finish.drop_spec`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand
open ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (HashManySpec hashManyStack leafHashStack)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C5.02 on the joint host**: `MerkleBuilder::new` and `keccak_f` are placed, `new`'s label is its code's, and
`malloc`, `calloc` meet their contracts at 64 bytes, so `new` meets its contract on `608 + Sc 64` bytes. -/
example (lanes : Nat) : ∃ k kf, Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ Kraken.label! newLabel = Host.addrOf k ∧
    MallocSpec (wrt 64) 64 ∧ CallocSpec (wrt 64) 64 ∧
    NewSpec (wrt 64) (608 + ProverAsm.Commit.X64.Merkle.Sc 64) lanes := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderNew
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, -, -, -, -, hmal, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hent : Kraken.label! newLabel = Host.addrOf k := hk.label (j := 0) rfl
  exact ⟨k, kf, hk, hf, hent, hmal, hcal, ProverAsm.Commit.X64.Merkle.new_spec hk hent (Nat.le_refl _) hmal hcal
    (ProverAsm.Keccak.X64.Scalar.keccakF_correct hf)⟩

/-- **C5.03 (complete) on the joint host**: `complete`, `hash_many_from_state_uninit` and `keccak_f` are placed and
`memcpy` meets its contract at 64 bytes, so `complete` meets its contract at the batch width `4`. -/
example : ∃ k kh kf, Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k ∧
    Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ HashManySpec 64 ∧
    CompleteSpec (ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64) 4 := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨kh, hh⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hh hf hmc
  exact ⟨k, kh, kf, hk, hh, hf, hhm, ProverAsm.Commit.X64.Complete.complete_spec hk hhm (Nat.le_refl _)⟩

section
open ProverAsm.Commit.X64.Absorb

/-- **C5.03 on the joint host**: `absorb`, its two closures, `LeafHasher::hash`, `hash_many_from_state_uninit`,
`keccak_f` and `complete` are placed and the runtime's `Once::call`, `calloc`, `memset` and `memcpy` meet their contracts
at 64 bytes. So the callees' contracts that `absorb_spec` takes hold, from their proofs, and `absorb` meets its contract
at the batch width `4` on `absorbStack 64` bytes. -/
example : ∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k ∧
    ProverAsm.Statement.Keccak.LeafHashSpec 64 ∧ HashManySpec 64 ∧
    CompleteSpec (ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64) 4 ∧ AbsorbSpec (wrt 64) (absorbStack 64) 4 := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderAbsorb
  obtain ⟨_, hi⟩ := placedS_Commit_MerkleProgressClosure0
  obtain ⟨_, hc⟩ := placedS_Commit_MerkleProgressClosure02
  obtain ⟨_, hl⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨_, hh⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨_, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨_, hm⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨⟨-, -, hmc, -, hms, -, -, hcal, -⟩, -, hon⟩ := stand_contracts (Nat.le_refl 64) 0
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hh hf hmc
  have hleaf := ProverAsm.Commit.X64.LeafHash.leaf_hash_correct hl ⟨hhm, hms, hmc⟩
  have hcomp := ProverAsm.Commit.X64.Complete.complete_spec hm hhm (Nat.le_refl _)
  have hb : ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64 ≤ leafHashStack 64 ∧ 64 ≤ leafHashStack 64 := by
    simp only [ProverAsm.Commit.X64.Complete.fsz, leafHashStack]
    omega
  have hSo : ProverAsm.Commit.X64.OnceInit.initStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ absorbStack 64 := by
    simp only [absorbStack, ProverAsm.Commit.X64.OnceInit.initStack, ProverAsm.Commit.X64.Once.closureFrame,
      onceFrame, leafHashStack]
    omega
  -- `absorb_spec` at a stack `S` above `LeafHasher::hash`'s frame, then at `absorbStack 64`.
  have hS : ∀ S, leafHashStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ S →
      ProverAsm.Commit.X64.OnceInit.initStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ S → AbsorbSpec (wrt 64) S 4 :=
    fun S hS0 hSo => absorb_spec hk (by decide) (by decide) hi hc (hon _) hcal hSo hleaf hS0 hhm
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hb.1) _) hS0) hmc
      (Nat.le_trans (Nat.add_le_add_right hb.2 _) hS0) hcomp (Nat.le_trans (Nat.add_le_add_right hb.1 _) hS0)
  exact ⟨k, hk, hleaf, hhm, hcomp, hS _ (Nat.le_refl _) hSo⟩

end

/-- **C5.05 (finish) on the joint host**: `finish` and `drop_in_place::<Progress>` are placed, `realloc` and `free` meet
their contracts at 64 bytes, so `drop_in_place::<Progress>` meets its contract on 128 bytes, and `finish` meets its
contract on 128 bytes at every batch width from 1 to 512. -/
example (lanes : Nat) (hl0 : 0 < lanes) (hl : lanes ≤ 512) : ∃ k kd,
    Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k ∧
    Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd ∧ ReallocSpec (wrt 64) 64 ∧
    ProverAsm.Commit.X64.Finish.DropSpec (wrt 64) 128 ∧ FinishSpec (wrt 64) 128 lanes := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderFinish
  obtain ⟨kd, hd⟩ := placedS_Commit_MerkleProgressProgress
  obtain ⟨⟨-, -, -, -, -, -, -, -, hreal, -, hfree, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hdrop := ProverAsm.Commit.X64.Finish.drop_spec hd hfree (S := 128) (by decide)
  exact ⟨k, kd, hk, hd, hreal, hdrop,
    ProverAsm.Commit.X64.Finish.finish_spec hk hreal (S := 128) (by decide) hdrop hl0 hl⟩

/-! ## A pre-state of `complete` -/

section
open ProverAsm.Witness.TwoState ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells XmssAsm.Witness
open ProverAsm.Witness.Commit (Ent w usizeAt_of)
open ProverAsm.Model.Merkle LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit
open ProverAsm.Runtime.LibcWitness.Two (End)

/-- A builder of one leaf, uncut, rows of 8 bytes hashed directly, at the batch width `4`; its leaf written (`0`). -/
def stOne : Builder :=
  ⟨1, 0, ⟨8, 8, 0⟩, 4, fun j i => if j = 0 ∧ i = 0 then some #v[0, 0, 0, 0] else none, fun _ _ => 0⟩

/-- The builder's place, its nodes' buffer, its counters' box and its one level's counters. -/
abbrev pB : BitVec 64 := 0x20010000#64
abbrev npB : BitVec 64 := 0x20020000#64
abbrev upB : BitVec 64 := 0x20021000#64
abbrev uB : BitVec 64 := 0x20022000#64

/-- The builder's bytes in memory, by field (`BuilderAt`), and the leaf's 32 bytes. -/
def esB : List Ent := [
  (pB, 8, w 0), (off pB 8, 8, w 8), (off pB 16, 200, stateBytes (zeroPrefix keccakF1600 0)),
  (off pB 224, 8, w 1), (off (off pB 224) 8, 8, w npB.toNat), (off (off pB 224) 16, 8, w 1),
  (off pB 248, 8, w npB.toNat), (off pB 256, 8, w 1), (off pB 264, 8, w 0), (off pB 272, 8, w upB.toNat),
  (off pB 280, 8, w 1), (off pB 304, 8, w 3), (off pB 312, 8, w 1), (off pB 320, 8, w 0),
  (npB, 32, List.replicate 32 0), (off upB (16 * 0), 8, w uB.toNat), (off upB (16 * 0 + 8), 8, w 1),
  (off uB (8 * 0), 8, w 0)]

/-- `complete`'s stack. -/
abbrev sC : Nat := ProverAsm.Commit.X64.Complete.fsz + ProverAsm.Statement.Keccak.hashManyStack 64

theorem data_B : Data esB where
  len := by unfold esB; decide +kernel
  lay := by unfold esB; decide +kernel
  area := by unfold esB; decide +kernel

theorem regions_B : builderRegions pB npB upB [uB] none stOne = [(pB, 328), (npB, 32), (upB, 16), (uB, 8)] := by
  decide

theorem regs_B : CallRegs [(pB, 328), (npB, 32), (upB, 16), (uB, 8)] 0x200F0008 0x20100008 :=
  area_regs (by decide +kernel) (by unfold Apart; decide +kernel)

section
variable [End]

/-- The entry of `complete(0, 0, 1)` on that builder, in the joint call state. -/
def mB : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20010000, rsi := 0, rdx := 0, rcx := 1 }
  dmem := dT slotOf (startOf cellsAt) esB

theorem mB_dmem : mB.dmem = dT slotOf (startOf cellsAt) esB := by unfold mB; rfl

theorem hold_B (i : Nat) (h : i < 18) : HoldsAt (dT slotOf (startOf cellsAt) esB) (esB[i]'h).1 (esB[i]'h).2.2 :=
  dT_holds data_B _ (List.getElem_mem h)

theorem stack_B : StackAt mB sC 0x200F0008 0x20100008 where
  rsp := rfl
  room := by decide
  low := by decide
  top := by decide

/-- **The builder is in memory.** -/
theorem builderAt_B : BuilderAt (dT slotOf (startOf cellsAt) esB) pB 4 stOne npB upB [uB] none := by
  have u := fun (i : Nat) (h : i < 18) {n : Nat} (hb : (esB[i]'h).2.2 = w n) (hn : n < 2 ^ 64) =>
    usizeAt_of (n := n) (hb ▸ hold_B i h) hn
  refine ⟨rfl, ⟨0, rfl, by decide⟩, by decide, ⟨u 1 (by decide) rfl (by decide), ?_⟩,
    ⟨1, u 3 (by decide) rfl (by decide), u 4 (by decide) rfl (by decide), u 5 (by decide) rfl (by decide),
      by decide, by decide, by decide, by decide⟩,
    u 6 (by decide) rfl (by decide), u 7 (by decide) rfl (by decide), u 8 (by decide) rfl (by decide),
    u 12 (by decide) rfl (by decide), u 13 (by decide) rfl (by decide), by unfold NoWrap; decide,
    (show Mapped _ (BitVec.ofNat 64 0x20020000) 32 from dT_mapped data_B (by decide)), ?_,
    u 9 (by decide) rfl (by decide), u 10 (by decide) rfl (by decide), by decide, ?_, ?_⟩
  · show (if (8 : Nat) = 8 then _ else _)
    split
    · exact ⟨u 0 (by decide) rfl (by decide), hold_B 2 (by decide)⟩
    · next h => exact absurd rfl h
  · intro j i v hj hj' hi hv
    have h0 : Nat.log2 1 = 0 := by decide
    change j ≤ Nat.log2 1 at hj'
    obtain rfl : j = 0 := by omega
    change i < 1 >>> 0 at hi
    obtain rfl : i = 0 := by simp at hi; omega
    obtain rfl : v = #v[0, 0, 0, 0] := by simpa [stOne] using hv.symm
    rw [show off npB (32 * (flatStart stOne.numLeaves 0 - flatStart stOne.numLeaves stOne.cut + 0)) = npB by decide,
      show LeanVM.Protocol.KeccakHash.digestBytes #v[0, 0, 0, 0] = List.replicate 32 0 by decide]
    exact hold_B 14 (by decide)
  · intro j hj
    obtain rfl : j = 0 := by simpa using hj
    have hc : unitCount stOne 0 = 1 := by decide
    refine ⟨u 15 (by decide) rfl (BitVec.isLt _), hc ▸ u 16 (by decide) rfl (by decide), fun v hv => ?_⟩
    obtain rfl : v = 0 := by omega
    exact u 17 (by decide) rfl (by decide)
  · exact ProverAsm.Witness.TranscriptTier.wordAt_of_holdsAt (n := 4) (hold_B 11 (by decide)) (by decide)

/-- **`complete(0, 0, 1)`'s precondition holds** on the joint host: its one leaf is written, so the level climbs to the
root. -/
theorem completePre_B : ProverAsm.Contract.Commit.Merkle.CompletePre sC 4 stOne npB upB [uB] none 0 0 1 mB := by
  have hD := data_B
  have hs := stack_B
  have hpre := hs.rtPre factsS hD mB_dmem
  have hR := regs_B
  have hreg : ProverAsm.Statement.Commit.X64.Regions sT mB sC [(pB, 328), (npB, 32), (upB, 16), (uB, 8)] := hR.regions factsS hs
  have hgot := (ProverAsm.Bus.X64.gotAt_of_regions (syms := ["memcpy"]) hpre hreg (by decide)).1
  rw [show ([(pB, 328), (npB, 32), (upB, 16), (uB, 8)] : List (BitVec 64 × Nat)).filter (fun r => 0 < r.2) =
    [(pB, 328), (npB, 32), (upB, 16), (uB, 8)] from rfl] at hgot
  refine ⟨hpre.1, rfl, by rw [mB_dmem]; exact builderAt_B,
    by rw [mB_dmem]; exact dT_mapped hD (A := 0x20010000) (n := 328) (by decide),
    by unfold ProverAsm.Contract.Commit.Merkle.NodesBound; decide, ?_, ?_, rfl, rfl, rfl, by decide, ⟨0, rfl⟩, rfl,
    by decide, ?_, hs.tables factsS hD mB_dmem fun t ht => ProverAsm.Contract.Prove.EntryImage.absorb_mem ht, ?_, ?_⟩
  · rw [show reg mB .rdi = pB from rfl, regions_B]
    exact fun r hr => hs.off (hR.noWrap r hr) (hR.stack r hr)
  · rw [show reg mB .rdi = pB from rfl, regions_B]
    exact hR.apart
  · show (∀ i, 0 ≤ i → i < 0 + 1 → (stOne.nodes 0 i).isSome = true) ∧ _
    refine ⟨fun i _ hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      rfl
    · split
      · trivial
      · next h => exact absurd (show 1 = stOne.width 0 by decide) h
  · rw [show reg mB .rdi = pB from rfl, regions_B]
    intro r hr t ht
    obtain ⟨A, e, h1⟩ := ProverAsm.Witness.EntryProve.region_at factsS
      (List.mem_append_left _ (ProverAsm.Contract.Prove.EntryImage.table_fixed
        (ProverAsm.Contract.Prove.EntryImage.absorb_mem ht)))
    have e : (Kraken.label! t.1).toBitVec = BitVec.ofNat 64 A := e
    have h1 : A + t.2.length ≤ 0x5000000 := h1
    refine .inr ?_
    rw [e, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]
    have : 0x20000000 ≤ r.1.toNat := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    omega
  · rw [show reg mB .rdi = pB from rfl, regions_B]
    exact hgot

end

/-- **C5.03 (complete)'s precondition can hold on the joint host**: a state meets `CompletePre`. -/
example : ∃ m, ProverAsm.Contract.Commit.Merkle.CompletePre sC 4 stOne npB upB [uB] none 0 0 1 m := by
  obtain ⟨E⟩ := ProverAsm.Witness.WarmProve.end_exists
  exact ⟨mB, completePre_B⟩

end

end ProverX64V3Clmul.Runtime.Witness.Joint
