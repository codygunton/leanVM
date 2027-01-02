import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Commit.X64.Merkle.Spec
import ProverAsm.Commit.X64.Absorb.Placed
import ProverAsm.Commit.X64.Finish.FinSpec
import ProverAsm.Commit.X64.Finish.DropSpec
import ProverAsm.Witness.CallState
import ProverAsm.Bus.X64.Kit
import ProverAsm.Contract.Prove.ImageProject
import ProverAsm.Witness.TransformTwo

/-!
# The credited rows of C5 on the joint host

Each row's credited theorem, its premises instantiated on `hostS` (`Joint/Host.lean`), for the runtime `wrt 64`: the
runtime's contracts at 64 bytes by `stand_contracts`, the Merkle callees' contracts by their own proofs.

- C5.02 `Merkle.new_spec`: `NewSpec (wrt 64) (608 + Sc 64) lanes`, `new`'s label its placed code's.
- C5.03 `Absorb.absorb_spec`: `AbsorbSpecTo (wrt 64) (absorbStack 64) 4`, its stop the null `calloc` of the flags'
  closure, from `LeafHasher::hash`'s, `hash_many_from_state_uninit`'s and `complete`'s proofs.
- C5.03 (complete) `Complete.complete_runs`: `CompleteRuns (fsz + hashManyStack 64) 4`.
- C5.05 (finish) `Finish.finish_spec`: `FinishSpec (wrt 64) 128 lanes`, `drop_in_place::<Progress>`'s contract from its
  placed code (`Finish.drop_spec`).

One state on the joint host meets each contract's precondition, in the joint call state of `Witness/TwoState.lean`:

- `completePre_B`: `CompletePre` of `complete(0, 0, 1)` on a builder of one written leaf.
- `finishPre_F`, `absorbPre_A`: `FinishPre` and `AbsorbPre` (one row of one word). These ask the builder's three
  buffers to be live heap blocks, so the state has three more allocations than the joint call state (`alloc_step`,
  `base_heap`, with `RtPre` there by `rtPre_heap`).

`new`'s precondition holds in `Witness/Merkle.lean` (`new_pre`), on a host of its own.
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
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ HashManySpec (wrt 64) 64 ∧
    ProverAsm.Commit.X64.Complete.CompleteRuns (wrt 64) (ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64) 4 := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨kh, hh⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, hmc, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hh hf hmc
  exact ⟨k, kh, kf, hk, hh, hf, hhm, ProverAsm.Commit.X64.Complete.complete_runs hk hhm (Nat.le_refl _)⟩

section
open ProverAsm.Commit.X64.Absorb

/-- **C5.03 on the joint host**: `absorb`, its two closures, `LeafHasher::hash`, `hash_many_from_state_uninit`,
`keccak_f` and `complete` are placed and the runtime's `Once::call`, `calloc`, `memset` and `memcpy` meet their contracts
at 64 bytes. So the callees' contracts that `absorb_spec` takes hold, from their proofs, and `absorb` meets its contract
at the batch width `4` on `absorbStack 64` bytes. -/
example : ∃ k kc, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k ∧
    ProverAsm.Statement.Keccak.LeafHashSpec (wrt 64) 64 ∧ HashManySpec (wrt 64) 64 ∧
    ProverAsm.Commit.X64.Complete.CompleteRuns (wrt 64) (ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64) 4 ∧
    AbsorbSpecTo (wrt 64) (absorbStack 64) 4 (ClaimNull (ProverAsm.Commit.X64.Once.boxCalls kc)) := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderAbsorb
  obtain ⟨_, hi⟩ := placedS_Commit_MerkleProgressClosure0
  obtain ⟨kc, hc⟩ := placedS_Commit_MerkleProgressClosure02
  obtain ⟨_, hl⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨_, hh⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨_, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨_, hm⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨⟨-, -, hmc, -, hms, -, -, hcal, -⟩, -, hon⟩ := stand_contracts (Nat.le_refl 64) 0
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hh hf hmc
  have hleaf := ProverAsm.Commit.X64.LeafHash.leaf_hash_correct hl ⟨hhm, hms, hmc⟩
  have hcomp := ProverAsm.Commit.X64.Complete.complete_runs hm hhm (Nat.le_refl _)
  have hb : ProverAsm.Commit.X64.Complete.fsz + hashManyStack 64 ≤ leafHashStack 64 ∧ 64 ≤ leafHashStack 64 := by
    simp only [ProverAsm.Commit.X64.Complete.fsz, leafHashStack]
    omega
  have hSo : ProverAsm.Commit.X64.OnceInit.initStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ absorbStack 64 := by
    simp only [absorbStack, ProverAsm.Commit.X64.OnceInit.initStack, ProverAsm.Commit.X64.Once.closureFrame,
      onceFrame, leafHashStack]
    omega
  -- `absorb_spec` at a stack `S` above `LeafHasher::hash`'s frame, then at `absorbStack 64`.
  have hS : ∀ S, leafHashStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ S →
      ProverAsm.Commit.X64.OnceInit.initStack 64 + ProverAsm.Commit.X64.Absorb.fsz ≤ S →
      AbsorbSpecTo (wrt 64) S 4 (ClaimNull (ProverAsm.Commit.X64.Once.boxCalls kc)) :=
    fun S hS0 hSo => absorb_spec hk (by decide) (by decide) hi hc (hon _) hcal hSo hleaf hS0 hhm
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left _ _) hb.1) _) hS0) hmc
      (Nat.le_trans (Nat.add_le_add_right hb.2 _) hS0) hcomp (Nat.le_trans (Nat.add_le_add_right hb.1 _) hS0)
  exact ⟨k, kc, hk, hleaf, hhm, hcomp, hS _ (Nat.le_refl _) hSo⟩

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
open ProverAsm.Witness.Commit (Ent w zs usizeAt_of storeAll LayOk holdsAt_storeAll)
open LeanVM.Parameters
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
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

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
theorem completePre_B : ProverAsm.Contract.Commit.Merkle.CompletePre (wrt 64) sC 4 stOne npB upB [uB] none 0 0 1 mB := by
  have hD := data_B
  have hs := stack_B
  have hpre := hs.rtPre factsS hD mB_dmem
  have hR := regs_B
  have hreg : ProverAsm.Statement.Commit.X64.Regions sT mB sC [(pB, 328), (npB, 32), (upB, 16), (uB, 8)] := hR.regions factsS hs
  have hgot := (ProverAsm.Bus.X64.gotAt_of_regions (syms := ["memcpy"]) hpre hreg (by decide)).1
  rw [show ([(pB, 328), (npB, 32), (upB, 16), (uB, 8)] : List (BitVec 64 × Nat)).filter (fun r => 0 < r.2) =
    [(pB, 328), (npB, 32), (upB, 16), (uB, 8)] from rfl] at hgot
  have hrule : DataRule (wrt 64) (fun p ↦ scratchRet mB sC p ∨
      ProverAsm.Statement.TranscriptTier.InRegions (ProverAsm.Contract.Commit.Merkle.builderRegions (reg mB .rdi) npB upB [uB] none stOne).tail p) mB := by
    refine DataRule.of_inv (CallRule.of (show (0x20100008#64).toNat % 16 = 8 by decide) rfl) hpre.2.1 fun q hq ↦ hq.elim (hpre.2.2.2.1 q) ?_
    rintro ⟨r, hr, hin⟩
    have e : q = r.1 + BitVec.ofNat 64 (q - r.1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    rw [show reg mB .rdi = pB from rfl, regions_B] at hr
    exact (hreg.1 r (List.mem_of_mem_tail hr)).2.1 _ hin
  refine ⟨hpre.1, hrule, by rw [mB_dmem]; exact builderAt_B,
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
example : ∃ m, ProverAsm.Contract.Commit.Merkle.CompletePre (wrt 64) sC 4 stOne npB upB [uB] none 0 0 1 m := by
  obtain ⟨E⟩ := ProverAsm.Witness.WarmProve.end_exists
  exact ⟨mB, completePre_B⟩

/-! ## Three more heap blocks: the builder's buffers -/

/-- An allocation's writes: the bump word and the block's header. -/
def allocEnts (h n : Nat) : List Ent := [(bumpW, 8, w (bumpNext h n)), (BitVec.ofNat 64 (h + 8), 8, w n)]

/-- **One more allocation** of `n` bytes at the bump value `h`, its words written over `d`. -/
theorem alloc_step {σ : RtState} {d : DataMem} {h n : Nat} (hi : HeapInv σ d h) (hla : LiveApart σ d)
    (hg : GotSlots σ d) (h0 : 0 < n) (hn : h + n ≤ 0x1fffffe0) (hh : 0x10000010 ≤ h)
    (e1 : (bumpNext h n).toUInt64.toNat = bumpNext h n) (e2 : n.toUInt64.toNat = n) :
    AllocOk σ { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, dmem := d } (storeAll d (allocEnts h n)) (BitVec.ofNat 64 (h + 16)) n ∧
      HeapInv (grant σ (BitVec.ofNat 64 (h + 16)) n) (storeAll d (allocEnts h n)) (bumpNext h n) := by
  have hb : bumpW.toNat = 0x10000000 := rfl
  have hH : (BitVec.ofNat 64 (h + 8)).toNat = h + 8 := by rw [BitVec.toNat_ofNat]; omega
  have hlen : ∀ e ∈ allocEnts h n, e.2.2.length = e.2.1 := by
    simp only [allocEnts, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl) <;> exact NativeRustc.length_wordBytes _
  have hlay : LayOk ((allocEnts h n).map fun e ↦ (e.1, e.2.1)) := by
    show (∀ r ∈ [(bumpW, 8), (BitVec.ofNat 64 (h + 8), 8)], r.1.toNat + r.2 ≤ 2 ^ 64) ∧
      List.Pairwise _ [(bumpW, 8), (BitVec.ofNat 64 (h + 8), 8)]
    refine ⟨?_, List.pairwise_pair.mpr ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl) <;> dsimp only <;> omega
    · dsimp only
      omega
  have hs := holdsAt_storeAll _ d hlen hlay
  have w0 := ProverAsm.Witness.TranscriptTier.wordAt8 (hs _ List.mem_cons_self)
  have w1 := ProverAsm.Witness.TranscriptTier.wordAt8 (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
  dsimp only [allocEnts] at w0 w1
  rw [e1] at w0
  rw [e2] at w1
  refine HeapInv.alloc (m := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, dmem := d }) hi hla hg h0 hn w0 w1 (fun p h1 h2 => storeAll_off fun e he => ?_)
    (storeAll_kept _ _ fun e he => ?_)
  · refine ⟨hlen e he, ?_⟩
    simp only [allocEnts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> dsimp only <;> omega
  · rw [hlen e he]
    simp only [allocEnts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact (by decide : (8 : Nat) ≤ 2 ^ 64)

/-- The three blocks: the nodes' 32 bytes, the counters' box of 16, one level's counters of 8. -/
abbrev q1 : BitVec 64 := BitVec.ofNat 64 (0x10000510 + 16)
abbrev q2 : BitVec 64 := BitVec.ofNat 64 (bumpNext 0x10000510 32 + 16)
abbrev q3 : BitVec 64 := BitVec.ofNat 64 (bumpNext (bumpNext 0x10000510 32) 16 + 16)

/-- The runtime after the three allocations. -/
def σ3 : RtState := grant (grant (grant sT q1 32) q2 16) q3 8

/-- The runtime's bytes after them: the heap's, but not the blocks'. -/
theorem own3 {p : BitVec 64} (h : σ3.own p) : (0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000) ∧
    ¬ (0x10000520 ≤ p.toNat ∧ p.toNat < 0x10000540) ∧ ¬ (0x10000550 ≤ p.toNat ∧ p.toNat < 0x10000560) ∧
      ¬ (0x10000570 ≤ p.toNat ∧ p.toNat < 0x10000578) := by
  obtain ⟨⟨⟨h0, n1, -⟩, n2, -⟩, n3, -⟩ := h
  exact ⟨(own_at h0).1, fun h' => n1 (rgN' (A := 0x10000520) (n := 32) h' (by decide)),
    fun h' => n2 (rgN' (A := 0x10000550) (n := 16) h' (by decide)),
    fun h' => n3 (rgN' (A := 0x10000570) (n := 8) h' (by decide))⟩

theorem data_nil : Data ([] : List Ent) :=
  ⟨fun _ h => absurd h List.not_mem_nil, ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩,
    fun _ h => absurd h List.not_mem_nil⟩

section
variable [End]

/-- The memory after the three allocations, the call's data none. -/
def baseMem : DataMem :=
  storeAll (storeAll (storeAll (dT slotOf (startOf cellsAt) []) (allocEnts 0x10000510 32))
    (allocEnts (bumpNext 0x10000510 32) 16)) (allocEnts (bumpNext (bumpNext 0x10000510 32) 16) 8)

/-- **The runtime is at `σ3`** after the three allocations. -/
theorem base_heap : HeapInv σ3 baseMem (bumpNext (bumpNext (bumpNext 0x10000510 32) 16) 8) ∧
    LiveApart σ3 baseMem ∧ GotSlots σ3 baseMem ∧ Kept (dT slotOf (startOf cellsAt) []) baseMem := by
  obtain ⟨-, hA0, hG0⟩ := rtAt factsS data_nil
  have hI0 : HeapInv sT (dT slotOf (startOf cellsAt) []) 0x10000510 :=
    (alloc_ok factsS).2.frame fun p hp => dT_heap data_nil fun ha => by
      have := (own_at hp).1
      unfold Area at ha
      omega
  obtain ⟨A1, I1⟩ := alloc_step hI0 hA0 hG0 (n := 32) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨A2, I2⟩ := alloc_step I1 A1.apart A1.got (n := 16) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨A3, I3⟩ := alloc_step I2 A2.apart A2.got (n := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨I3, A3.apart, A3.got, fun p hp => A3.kept p (A2.kept p (A1.kept p hp))⟩

/-- **`RtPre` with the three blocks**, for a call whose data `L` is in `Area` or in the blocks. -/
theorem rtPre_heap {L : List Ent} (hlen : ∀ e ∈ L, e.2.2.length = e.2.1)
    (hplace : ∀ e ∈ L, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨
      (0x10000520 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000540) ∨
      (0x10000550 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000560) ∨
      (0x10000570 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000578))
    {m : MachineData} (hm : m.dmem = storeAll baseMem L) {S lo R : Nat} (hs : StackAt m S lo R) :
    ProverAsm.Runtime.RtPre (wrt 64) S σ3 m := by
  obtain ⟨I3, A3, G3, K⟩ := base_heap
  have hK : Kept baseMem (storeAll baseMem L) := storeAll_kept _ _ fun e he => by
    rw [hlen e he]
    rcases hplace e he with h | h | h | h <;> omega
  have some0 : ∀ {q : BitVec 64}, q.toNat < 0x40001000 → ((storeAll baseMem L).get? q).isSome := fun hq =>
    hK _ (K _ (dT_some data_nil hq))
  have low : ∀ {q : BitVec 64}, q.toNat < 0x10000000 → (storeAll baseMem L).get? q = baseMem.get? q := fun hq =>
    storeAll_off fun e he => ⟨hlen e he, by rcases hplace e he with h | h | h | h <;> omega,
      by rcases hplace e he with h | h | h | h <;> omega⟩
  have h1 := hs.room
  have h2 := hs.top
  refine ⟨⟨by rw [hs.rsp, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]; omega,
      by rw [hs.rsp, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]; omega, fun i hi => ?_⟩,
    ⟨_, I3.frame fun p hp => hm ▸ storeAll_off fun e he => ⟨hlen e he, by
      have := own3 hp
      rcases hplace e he with h | h | h | h <;> omega⟩⟩,
    ⟨A3.1, A3.2.1, fun b hb => ⟨fun i hi => hm ▸ hK _ ((A3.2.2 b hb).1 i hi), (A3.2.2 b hb).2⟩⟩,
    fun p hp ho => free_own factsS (.inl (hs.area hp)) ho.1.1.1,
    ⟨fun l hl => ⟨(G3.1 l hl).1.of_agree fun i hi => ?_, (G3.1 l hl).2⟩, G3.2.1, G3.2.2⟩,
    fun l hl i hi hq => ?_⟩
  · rw [hm]
    have := (hs.area (ProverAsm.Runtime.inRange_add hi))
    unfold Area at this
    exact some0 (by omega)
  · obtain ⟨e, h3, h4⟩ := factsS.slot l (List.mem_append_right _ hl)
    rw [hm, e]
    exact low (by rw [ProverAsm.Witness.EntryLoaded.nat_add (by omega)]; omega)
  · obtain ⟨e, h3, h4⟩ := factsS.slot l (List.mem_append_right _ hl)
    have h5 := hs.area hq
    unfold Area at h5
    rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)] at h5
    omega

end

/-! ## A pre-state of `finish` -/

/-- A builder of one leaf, nothing absorbed yet. -/
def stF : Builder := ⟨1, 0, ⟨8, 8, 0⟩, 4, fun _ _ => none, fun _ _ => 0⟩

/-- The builder's place, and the result's. -/
abbrev pF : BitVec 64 := 0x20010000#64
abbrev rF : BitVec 64 := 0x20030000#64

/-- The builder's bytes, and its counters in the blocks. -/
def esF : List Ent := [
  (pF, 8, w 0), (off pF 8, 8, w 8), (off pF 16, 200, stateBytes (zeroPrefix keccakF1600 0)),
  (off pF 224, 8, w 1), (off (off pF 224) 8, 8, w q1.toNat), (off (off pF 224) 16, 8, w 1),
  (off pF 248, 8, w q1.toNat), (off pF 256, 8, w 1), (off pF 264, 8, w 0), (off pF 272, 8, w q2.toNat),
  (off pF 280, 8, w 1), (off pF 304, 8, w 3), (off pF 312, 8, w 1), (off pF 320, 8, w 0),
  (off q2 (16 * 0), 8, w q3.toNat), (off q2 (16 * 0 + 8), 8, w 1), (off q3 (8 * 0), 8, w 0)]

theorem esF_len : ∀ e ∈ esF, e.2.2.length = e.2.1 := by unfold esF; decide +kernel

theorem esF_lay : LayOk (esF.map fun e ↦ (e.1, e.2.1)) := by unfold esF; decide +kernel

theorem esF_place : ∀ e ∈ esF, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨
    (0x10000520 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000540) ∨
    (0x10000550 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000560) ∨
    (0x10000570 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000578) := by
  unfold esF; decide +kernel

theorem regions_F : (rF, cutTreeBytes) :: builderRegions pF q1 q2 [q3] none stF =
    [(rF, 40), (pF, 328), (q1, 32), (q2, 16), (q3, 8)] := by decide

/-- **The builder is in memory, its buffers the three blocks**, in each memory that holds its bytes. -/
theorem builderAt_of {d : DataMem} (hold : ∀ i (h : i < 17), HoldsAt d (esF[i]'h).1 (esF[i]'h).2.2)
    (hmap : Mapped d q1 32) : BuilderAt d pF 4 stF q1 q2 [q3] none := by
  have u := fun (i : Nat) (h : i < 17) {n : Nat} (hb : (esF[i]'h).2.2 = w n) (hn : n < 2 ^ 64) =>
    usizeAt_of (n := n) (hb ▸ hold i h) hn
  refine ⟨rfl, ⟨0, rfl, by decide⟩, by decide, ⟨u 1 (by decide) rfl (by decide), ?_⟩,
    ⟨1, u 3 (by decide) rfl (by decide), u 4 (by decide) rfl (by decide), u 5 (by decide) rfl (by decide),
      by decide, by decide, by decide, by decide⟩,
    u 6 (by decide) rfl (by decide), u 7 (by decide) rfl (by decide), u 8 (by decide) rfl (by decide),
    u 12 (by decide) rfl (by decide), u 13 (by decide) rfl (by decide), by unfold NoWrap; decide, hmap,
    fun j i v _ _ _ hv => by simp [stF] at hv,
    u 9 (by decide) rfl (by decide), u 10 (by decide) rfl (by decide), by decide, ?_, ?_⟩
  · show (if (8 : Nat) = 8 then _ else _)
    split
    · exact ⟨u 0 (by decide) rfl (by decide), hold 2 (by decide)⟩
    · next h => exact absurd rfl h
  · intro j hj
    obtain rfl : j = 0 := by simpa using hj
    have hc : unitCount stF 0 = 1 := by decide
    refine ⟨u 14 (by decide) rfl (BitVec.isLt _), hc ▸ u 15 (by decide) rfl (by decide), fun v hv => ?_⟩
    obtain rfl : v = 0 := by omega
    exact u 16 (by decide) rfl (by decide)
  · exact ProverAsm.Witness.TranscriptTier.wordAt_of_holdsAt (n := 4) (hold 11 (by decide)) (by decide)

section
variable [End]

/-- The entry of `finish` on that builder, the result at `rF`. -/
def mF : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20030000, rsi := 0x20010000 }
  dmem := storeAll baseMem esF
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mF_dmem : mF.dmem = storeAll baseMem esF := by unfold mF; rfl

theorem stack_F : StackAt mF 128 0x200F0008 0x20100008 where
  rsp := rfl
  room := by decide
  low := by decide
  top := by decide

theorem hold_F (i : Nat) (h : i < 17) : HoldsAt (storeAll baseMem esF) (esF[i]'h).1 (esF[i]'h).2.2 :=
  holdsAt_storeAll esF baseMem esF_len esF_lay _ (List.getElem_mem h)

theorem rtPre_F : ProverAsm.Runtime.RtPre (wrt 64) 128 σ3 mF := rtPre_heap esF_len esF_place mF_dmem stack_F

/-- Every byte below `0x40001000` is data memory. -/
theorem some_F {q : BitVec 64} (hq : q.toNat < 0x40001000) : ((storeAll baseMem esF).get? q).isSome :=
  storeAll_kept _ _ (fun e he => by
    rw [esF_len e he]
    rcases esF_place e he with h | h | h | h <;> omega) _ (base_heap.2.2.2 _ (dT_some data_nil hq))

theorem mapped_F {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (storeAll baseMem esF) (BitVec.ofNat 64 A) n :=
  fun i hi => some_F (by rw [ProverAsm.Witness.EntryLoaded.nat_add (by omega)]; omega)

/-- **The builder is in memory, its buffers the three blocks.** -/
theorem builderAt_F : BuilderAt (storeAll baseMem esF) pF 4 stF q1 q2 [q3] none := by
  have hlive := rtPre_F.2.2.1.2.2 (q1, 32) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [mF_dmem] at hlive
  exact builderAt_of hold_F hlive.1

/-- **`finish`'s precondition holds** on the joint host: a builder of one leaf, its buffers live heap blocks. -/
theorem finishPre_F : ProverAsm.Contract.Commit.Merkle.FinishPre (wrt 64) 128 4 σ3 stF q1 q2 [q3] none mF := by
  have hs := stack_F
  have hpre := rtPre_F
  have hrs : ∀ r ∈ [(rF, 40), (pF, 328), (q1, 32), (q2, 16), (q3, 8)], NoWrap r.1 r.2 ∧
      (r.1.toNat + r.2 ≤ 0x200F0008 ∨ 0x20100008 + 8 ≤ r.1.toNat) ∧
      (0x20000000 ≤ r.1.toNat ∨ (0x10000520 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10000540) ∨
        (0x10000550 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10000560) ∨
        (0x10000570 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10000578)) := by
    unfold NoWrap; decide +kernel
  refine ⟨hpre, ⟨show (0x20100008#64).toNat % 16 = 8 by decide, rfl⟩, by rw [mF_dmem]; exact builderAt_F,
    by rw [mF_dmem]; exact mapped_F (A := 0x20010000) (n := 328) (by decide),
    by rw [mF_dmem]; exact mapped_F (A := 0x20030000) (n := 40) (by decide), ?_, ?_,
    ⟨fun _ => false, by decide, fun _ => rfl, fun _ _ => rfl⟩⟩
  · rw [show reg mF .rdi = rF from rfl, show reg mF .rsi = pF from rfl, regions_F]
    refine ⟨fun r hr => ⟨hs.off (hrs r hr).1 (hrs r hr).2.1, fun i hi ho => ?_, got_free factsS fun q hq => ?_⟩,
      by unfold Apart; decide +kernel⟩
    · have h1 := own3 (p := r.1 + BitVec.ofNat 64 i) ho
      have h2 := (NativeRustcX64.Sym.inRange_iff (hrs r hr).1).mp (ProverAsm.Runtime.inRange_add hi)
      rcases (hrs r hr).2.2 with h | h | h | h <;> omega
    · have h2 := (NativeRustcX64.Sym.inRange_iff (hrs r hr).1).mp hq
      rcases (hrs r hr).2.2 with h | h | h | h <;> omega
  · rw [show reg mF .rsi = pF from rfl,
      show (builderRegions pF q1 q2 [q3] none stF).tail = [(q1, 32), (q2, 16), (q3, 8)] by decide]
    intro r hr _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self

end

/-- **C5.05 (finish)'s precondition can hold on the joint host**: a state meets `FinishPre`, the builder's buffers
three live heap blocks. -/
example : ∃ m, ProverAsm.Contract.Commit.Merkle.FinishPre (wrt 64) 128 4 σ3 stF q1 q2 [q3] none m := by
  obtain ⟨E⟩ := ProverAsm.Witness.WarmProve.end_exists
  exact ⟨mF, finishPre_F⟩

/-! ## A pre-state of `absorb` -/

/-- The rows: one word, one leaf of 8 bytes. -/
abbrev xA : BitVec 64 := 0x20040000#64

/-- The builder's bytes and the row's. -/
def esA : List Ent := esF ++ [(xA, 8, (zs 1).flatMap K.toBytes)]

theorem esA_len : ∀ e ∈ esA, e.2.2.length = e.2.1 := by unfold esA esF; decide +kernel

theorem esA_lay : LayOk (esA.map fun e ↦ (e.1, e.2.1)) := by unfold esA esF; decide +kernel

theorem esA_place : ∀ e ∈ esA, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨
    (0x10000520 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000540) ∨
    (0x10000550 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000560) ∨
    (0x10000570 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x10000578) := by
  unfold esA esF; decide +kernel

theorem regions_A : (xA, 8 * (zs 1).length) :: builderRegions pF q1 q2 [q3] none stF =
    [(xA, 8), (pF, 328), (q1, 32), (q2, 16), (q3, 8)] := by decide

/-- `absorb`'s stack. -/
abbrev sA : Nat := ProverAsm.Commit.X64.Absorb.absorbStack 64

/-- An allocation's words are at the heap, above every address below it. -/
theorem allocEnts_low {h n : Nat} {q : BitVec 64} (hh : 0x10000000 ≤ h) (hn : h + 16 < 2 ^ 64)
    (hq : q.toNat < 0x10000000) : ∀ e ∈ allocEnts h n, e.2.2.length = e.2.1 ∧ e.1.toNat + e.2.1 ≤ 2 ^ 64 ∧
      (q.toNat < e.1.toNat ∨ e.1.toNat + e.2.1 ≤ q.toNat) := by
  have hb : bumpW.toNat = 0x10000000 := rfl
  have hH : (BitVec.ofNat 64 (h + 8)).toNat = h + 8 := by rw [BitVec.toNat_ofNat]; omega
  simp only [allocEnts, List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl) <;> refine ⟨NativeRustc.length_wordBytes _, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The parts of the image that `absorb` reads: its tables and the closure's vtable slot. -/
def partsA : List (Label × Nat × Nat) :=
  tabParts ProverAsm.Contract.Commit.Merkle.absorbTables ++
    [(ProverAsm.Statement.Commit.X64.claimOnceVtableLabel, ProverAsm.Statement.Commit.X64.vtableCallMut, 8)]

theorem partsA_quiet : (∀ l ∈ partsA.map (·.1), (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ roLabels) ∧
    (partsA.map (·.1)).Nodup := by
  unfold partsA tabParts; decide +kernel

theorem partsA_ok : ∀ p ∈ partsA, Quiet p.1 ∧ p.2.1 + p.2.2 ≤ 0x4000 := fun p hp => by
  have hq := partsA_quiet.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have hs : t.2.length ≤ 0x4000 := ProverAsm.Witness.ImageWindows.prove_fits.tables t
      (ProverAsm.Contract.Prove.EntryImage.absorb_mem ht)
    exact ⟨⟨table_label (ProverAsm.Contract.Prove.EntryImage.absorb_mem ht), hq⟩, by dsimp only; omega⟩
  · obtain rfl := List.mem_singleton.mp hp
    exact ⟨⟨slot_label ProverAsm.Contract.Prove.EntryImage.claim_mem, hq⟩,
      ProverAsm.Witness.ImageWindows.prove_fits.slots _ ProverAsm.Contract.Prove.EntryImage.claim_mem⟩

theorem partsA_eq : ProverAsm.Statement.tableRegions ProverAsm.Contract.Commit.Merkle.absorbTables ++
    [ProverAsm.Statement.Commit.X64.claimOnceSlot] = partsA.map partOf := by
  unfold partsA
  rw [List.map_append, ← tab_parts]
  rfl

section
variable [End]

/-- The entry of `absorb(0, rows)` on that builder, the rows one word at `xA`. -/
def mA : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20010000, rsi := 0, rdx := 0x20040000, rcx := 1 }
  dmem := storeAll baseMem esA
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mA_dmem : mA.dmem = storeAll baseMem esA := by unfold mA; rfl

theorem stack_A : StackAt mA sA 0x200F0008 0x20100008 where
  rsp := rfl
  room := by decide
  low := by decide
  top := by decide

theorem hold_A (i : Nat) (h : i < 18) : HoldsAt (storeAll baseMem esA) (esA[i]'h).1 (esA[i]'h).2.2 :=
  holdsAt_storeAll esA baseMem esA_len esA_lay _ (List.getElem_mem h)

theorem rtPre_A : ProverAsm.Runtime.RtPre (wrt 64) sA σ3 mA := rtPre_heap esA_len esA_place mA_dmem stack_A

theorem some_A {q : BitVec 64} (hq : q.toNat < 0x40001000) : ((storeAll baseMem esA).get? q).isSome :=
  storeAll_kept _ _ (fun e he => by
    rw [esA_len e he]
    rcases esA_place e he with h | h | h | h <;> omega) _ (base_heap.2.2.2 _ (dT_some data_nil hq))

/-- Below the heap the memory is the joint call state's. -/
theorem low_A {q : BitVec 64} (hq : q.toNat < 0x10000000) :
    (storeAll baseMem esA).get? q = (dT slotOf (startOf cellsAt) []).get? q := by
  rw [storeAll_off fun e he => ⟨esA_len e he, by rcases esA_place e he with h | h | h | h <;> omega,
    by rcases esA_place e he with h | h | h | h <;> omega⟩]
  unfold baseMem
  rw [storeAll_off (allocEnts_low (by decide) (by decide) hq), storeAll_off (allocEnts_low (by decide) (by decide) hq),
    storeAll_off (allocEnts_low (by decide) (by decide) hq)]

theorem builderAt_A : BuilderAt (storeAll baseMem esA) pF 4 stF q1 q2 [q3] none := by
  have hlive := rtPre_A.2.2.1.2.2 (q1, 32) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [mA_dmem] at hlive
  exact builderAt_of (fun i h => holdsAt_storeAll esA baseMem esA_len esA_lay _
    (List.mem_append_left _ (List.getElem_mem h))) hlive.1

/-- **`absorb(0, rows)`'s precondition holds** on the joint host: one row of one word, a builder of one leaf, its
buffers live heap blocks, its tables and the closure's vtable slot those of the image. -/
theorem absorbPre_A : ProverAsm.Contract.Commit.Merkle.AbsorbPre (wrt 64) sA 4 σ3 stF q1 q2 [q3] none
    (fun _ => false) 0 (zs 1) mA := by
  have hs := stack_A
  have hpre := rtPre_A
  have hrs : ∀ r ∈ [(xA, 8), (pF, 328), (q1, 32), (q2, 16), (q3, 8)], NoWrap r.1 r.2 ∧
      (r.1.toNat + r.2 ≤ 0x200F0008 ∨ 0x20100008 + 8 ≤ r.1.toNat) ∧
      (0x20000000 ≤ r.1.toNat ∨ (0x10000520 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10000540) ∨
        (0x10000550 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10000560) ∨
        (0x10000570 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x10000578)) := by
    unfold NoWrap; decide +kernel
  have herr : "__errno_location" ∈ ProverAsm.Witness.EntryProve.slotLabels :=
    List.mem_append_left _ (List.mem_append_left _ ProverAsm.Contract.Prove.EntryImage.errno_mem)
  obtain ⟨eg, g1, g2⟩ := factsS.slot _ herr
  -- the tables, from the joint call state
  have htab : ProverAsm.Statement.TablesAt mA sA ProverAsm.Contract.Commit.Merkle.absorbTables := by
    intro t ht
    have htt := ProverAsm.Contract.Prove.EntryImage.absorb_mem ht
    obtain ⟨A, e, h1⟩ := ProverAsm.Witness.EntryProve.region_at factsS
      (List.mem_append_left _ (ProverAsm.Contract.Prove.EntryImage.table_fixed htt))
    have e : (Kraken.label! t.1).toBitVec = BitVec.ofNat 64 A := e
    have h1 : A + t.2.length ≤ 0x5000000 := h1
    have ho := hs.low_off (a := (Kraken.label! t.1).toBitVec) (n := t.2.length)
      (by rw [e, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]; exact h1)
    obtain ⟨hb, hal⟩ := (file_at factsS data_nil).table t htt
    refine ⟨⟨fun i hi => ?_, hal⟩, fun i hi => ?_, ho.1, ho.2⟩
    · rw [mA_dmem, low_A (by rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)]; omega)]
      exact hb i hi
    · rw [mA_dmem]
      exact some_A (by rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)]; omega)
  -- the closure's vtable slot
  have hv := vtables_at factsS data_nil (vs := [(ProverAsm.Statement.Commit.X64.claimOnceVtableLabel,
    ProverAsm.Statement.Commit.X64.claimOnceClosureLabel)]) (o := ProverAsm.Statement.Commit.X64.vtableCallMut)
    (fun v hv => by
      rw [List.mem_singleton] at hv
      subst hv
      exact ProverAsm.Contract.Prove.EntryImage.claim_mem) List.mem_cons_self
  obtain ⟨ev, -, hv8⟩ := part_at factsS (slot_label ProverAsm.Contract.Prove.EntryImage.claim_mem)
    (o := ProverAsm.Statement.Commit.X64.vtableCallMut) (n := 8)
    (ProverAsm.Witness.ImageWindows.prove_fits.slots _ ProverAsm.Contract.Prove.EntryImage.claim_mem)
  have hvt : ProverAsm.Statement.Commit.X64.ClaimOnceVtableAt mA.dmem := ⟨hv.1.of_agree fun i hi => by
    rw [mA_dmem]
    refine low_A ?_
    rw [BitVec.toNat_add, ev, BitVec.toNat_ofNat]
    omega, hv.2⟩
  -- the regions of the image
  have hP : CallRegs (partsA.map partOf) 0x200F0008 0x20100008 :=
    parts_regs factsS (fun p hp => (partsA_ok p hp).1) (fun p hp => (partsA_ok p hp).2) partsA_quiet.2 (by decide)
  have hR2 := hP.regions factsS hs
  refine ⟨hpre, rfl, show (0x20100008#64).toNat % 16 = 8 by decide, by rw [mA_dmem]; exact builderAt_A,
    by rw [mA_dmem, show reg mA .rdi = BitVec.ofNat 64 0x20010000 from rfl]
       exact fun i hi => have hi : i < 328 := hi
         some_A (by rw [ProverAsm.Witness.EntryLoaded.nat_add (by omega)]; omega),
    ⟨by decide, fun _ => rfl, fun _ _ => rfl⟩, by unfold ProverAsm.Contract.Commit.Merkle.LeafOk; decide, ?_, rfl,
    by decide, rfl, ⟨by rw [show reg mA .rdx = xA from rfl]; unfold NoWrap; decide,
      by rw [mA_dmem]; exact hold_A 17 (by decide)⟩, by decide, htab, hvt,
    ?_, ⟨⟨fun i hi => by rw [mA_dmem]; exact some_A (by rw [eg, ProverAsm.Witness.EntryLoaded.nat_add (by omega)]; omega),
      by unfold NoWrap; rw [eg, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]; omega, fun i hi hq => by
        have h5 := hs.area hq
        unfold Area at h5
        rw [eg, ProverAsm.Witness.EntryLoaded.nat_add (by omega)] at h5
        omega⟩, ?_⟩, fun i hi ho => ?_⟩
  · rw [show reg mA .rdi = pF from rfl,
      show (builderRegions pF q1 q2 [q3] none stF).tail = [(q1, 32), (q2, 16), (q3, 8)] by decide]
    intro r hr _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  · rw [show reg mA .rdx = xA from rfl, show reg mA .rdi = pF from rfl, regions_A, List.append_assoc, partsA_eq]
    refine ⟨fun r hr => (List.mem_append.mp hr).elim (fun hr => ⟨hs.off (hrs r hr).1 (hrs r hr).2.1,
      fun i hi ho => ?_, got_free factsS fun q hq => ?_⟩) (fun hr => ⟨(hR2.1 r hr).1,
        fun i hi ho => (hR2.1 r hr).2.1 i hi ho.1.1.1, (hR2.1 r hr).2.2⟩),
      List.pairwise_append.mpr ⟨by unfold Apart; decide +kernel, hR2.2, fun a ha b hb => ?_⟩⟩
    · have h1 := own3 (p := r.1 + BitVec.ofNat 64 i) ho
      have h2 := (NativeRustcX64.Sym.inRange_iff (hrs r hr).1).mp (ProverAsm.Runtime.inRange_add hi)
      rcases (hrs r hr).2.2 with h | h | h | h <;> omega
    · have h2 := (NativeRustcX64.Sym.inRange_iff (hrs r hr).1).mp hq
      rcases (hrs r hr).2.2 with h | h | h | h <;> omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      obtain ⟨e, -, h⟩ := part_at factsS (partsA_ok p hp).1.1 (partsA_ok p hp).2
      have h3 := (hrs a ha).2.2
      refine .inr ?_
      dsimp only
      rw [e]
      rcases h3 with h3 | h3 | h3 | h3 <;> omega
  · unfold Apart
    rw [show reg mA .rdi = pF from rfl, eg, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]
    have : (off pF 304).toNat = 0x20010130 := by decide
    omega
  · have h1 := (own3 (p := gotAddr "__errno_location" + BitVec.ofNat 64 i) ho).1
    rw [eg, ProverAsm.Witness.EntryLoaded.nat_add (by omega)] at h1
    omega

end

/-- **C5.03's precondition can hold on the joint host**: a state meets `AbsorbPre`, the builder's buffers three live
heap blocks, its tables and the vtable slot of `OnceLock::initialize`'s closure the image's. -/
example : ∃ m, ProverAsm.Contract.Commit.Merkle.AbsorbPre (wrt 64) sA 4 σ3 stF q1 q2 [q3] none (fun _ => false) 0
    (zs 1) m := by
  obtain ⟨E⟩ := ProverAsm.Witness.WarmProve.end_exists
  exact ⟨mA, absorbPre_A⟩

end

end ProverX64V3Clmul.Runtime.Witness.Joint
