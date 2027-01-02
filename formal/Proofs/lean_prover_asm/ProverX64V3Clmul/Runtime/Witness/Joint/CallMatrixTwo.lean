import ProverX64V3Clmul.Runtime.Witness.Joint.CallMatrix
import ProverAsm.Heavy

/-!
# C2.08 on the joint host: `new` and `LeafHasher::hash` beside a ready pool of two threads

`CallMatrix.lean` has a state for each part of `C208CallMatrix` that takes one; its states for `new` and for `LeafHasher::hash` have no pool. Here both are in one memory, the one of `complete_sites` (`dLv`), where the pool of two threads is ready (`PoolReady`, the second worker
included) and `TOPOLOGY` has two threads.

- `new_two`: `C208ConstructorFrame`, for a builder of 16 leaves in rows of 8 words.
- `leaf_two`: `C208LeafHasherFrames`, for the hasher of the builder that is in this memory, two rows of 8 bytes.

With `complete_sites` and `drain_two` (`DrainGrind.lean`), each part of the row that speaks of a state has one with two threads.

**The host is the two-thread model host**, where one library is code (`LibcWitness/Two*`): the second thread and the ready pool are in the runtime's state. Nothing here uses where the library's code stands. It is not shown that a run comes to these states.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand ProverAsm.Witness.PlaceCells
open ProverAsm.Witness ProverAsm.Statement ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.TwoState ProverAsm.Witness.Place.All
open ProverAsm.Statement.Commit.X64 (Regions PoolReady)
open ProverAsm.Runtime.LibcWitness.Two (End)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

set_option maxRecDepth 100000

section
variable [End]

/-- The pool of two threads is ready in the memory, and the topology has two threads. -/
theorem pool_two : PoolReady sT 2 Two.pE Two.wE WarmProve.cellW (WarmProve.scW (startOf cellsAt)) dLv ∧ TopologyAt 2 dLv :=
  have h := pool_readyT factsS threadsS data_L
  ⟨h, h.1.1⟩

/-- A table of the image and a region of the call's data are regions of the call. -/
theorem region_table {m : MachineData} {S lo R A n : Nat} (hs : StackAt m S lo R) (hm : m.dmem = dLv) (h1 : 0x20000000 ≤ A) (h2 : A + n ≤ 0x28000000) (h3 : A + n ≤ lo) (hn : 0 < n)
    {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) (hpos : 0 < t.2.length) : Regions sT m S [(BitVec.ofNat 64 A, n), ((Kraken.label! t.1).toBitVec, t.2.length)] := by
  have hA : (BitVec.ofNat 64 A).toNat = A := ofNat_toNat (by omega)
  have hr : CallRegs [(BitVec.ofNat 64 A, n)] lo R := area_regs (fun r hr ↦ by
    obtain rfl := List.mem_singleton.1 hr
    exact ⟨by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩) (List.pairwise_singleton _ _)
  have hb := (hs.tables factsS data_L hm (ts := [t]) (fun _ h ↦ List.mem_singleton.1 h ▸ ht) t (List.mem_singleton_self _)).2
  refine ⟨fun r h ↦ ?_, List.pairwise_pair.2 (apartTable (by omega) (by omega) hn ht hpos)⟩
  rcases List.mem_cons.1 h with rfl | h
  · exact (hr.regions factsS hs).1 _ (List.mem_singleton_self _)
  · obtain rfl := List.mem_singleton.1 h
    refine ⟨⟨hb.2.1, hb.2.2⟩, fun i hi ho ↦ ?_, (ColdFill.linkC factsS).link.got _ (List.mem_append_left _ (table_fixed ht))⟩
    have := (own_at (show sT.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) from ho)).1
    have := tableByte ht (ProverAsm.Runtime.inRange_add hi)
    omega

/-! ## `new` -/

/-- The entry of `new(16, 8, 8, 64)`: 16 leaves, rows of 8 words, all of them data, in leaves of 64 words. -/
def mNewT : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 16, rdx := 8, rcx := 8, r8 := 64 }
  dmem := dLv
  fsBase := 0

theorem stack_new : StackAt mNewT 0x1000 0x200FF008 0x20100008 where
  rsp := rfl
  room := by decide
  low := by decide
  top := by decide

theorem newT_pre : ProverAsm.Contract.Commit.Merkle.NewPre (wrt 64) 0x1000 sT 16 8 8 64 mNewT := by
  have rl : Keccak.rcBytes.length = 192 := by decide +kernel
  have hm : mNewT.dmem = dT slotOf (startOf cellsAt) esL := rfl
  refine ⟨stack_new.rtPre factsS data_L hm, rfl, (by decide : (0x20100008#64).toNat % 16 = 8), (show Mapped dLv (BitVec.ofNat 64 0x20001000) 328 from dT_mapped data_L (by decide)),
    stack_new.tables factsS data_L hm fun t ht ↦ keccakFTables_sub ht, ?_, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩
  unfold Keccak.keccakFTables tableRegions
  exact region_table stack_new hm (A := 0x20001000) (n := 328) (by decide) (by decide) (by decide) (by decide) rc_mem (by rw [rl]; decide)

/-! ## `LeafHasher::hash` -/

/-- A call of `LeafHasher::hash` with the builder's hasher, on two rows of 8 bytes, which are in the builder's leaves; the digests go to `0x20002000`. -/
def mLeafT : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20010000, rsi := 0x20020000, rdx := 16, rcx := 0x20002000, r8 := 2 }
  dmem := dLv
  fsBase := 0

theorem stack_leaf : StackAt mLeafT (Keccak.leafHashStack 64) 0x200F0008 0x20100008 where
  rsp := rfl
  room := by decide
  low := by decide
  top := by decide

theorem hasher_two : Keccak.LeafHasherAt dLv (BitVec.ofNat 64 0x20010000) false 8 0 :=
  ⟨ProverAsm.Witness.TranscriptTier.wordAt_of_holdsAt (n := 4) (hold_L 0 (by decide)) (by decide), ProverAsm.Bus.X64.wordAt_of_usizeAt (u_L 1 (by decide) rfl (by decide)), fun h ↦ absurd h (by decide)⟩

theorem leafT_pre : Keccak.LeafHashPre (wrt 64) 64 mLeafT := by
  have hs := stack_leaf
  have hm : mLeafT.dmem = dT slotOf (startOf cellsAt) esL := rfl
  have hpre := hs.rtPre factsS data_L hm
  have hreg : CallRegs [(0x20002000#64, 64)] 0x200F0008 0x20100008 := area_regs (by decide) (List.pairwise_singleton _ _)
  have buf : ∀ A n : Nat, 0x20000000 ≤ A → A + n ≤ 0x200F0008 → BufAt mLeafT (Keccak.leafHashStack 64) (BitVec.ofNat 64 A) n := fun A n h1 h2 ↦ by
    have hA : (BitVec.ofNat 64 A).toNat = A := ofNat_toNat (by omega)
    have h := hs.off (a := BitVec.ofNat 64 A) (n := n) (by unfold NoWrap; omega) (.inl (by omega))
    exact ⟨dT_mapped data_L (by omega), h.1, h.2⟩
  have hg := (ProverAsm.Bus.X64.gotAt_of_regions (syms := ["memcpy", "memset"]) hpre (hreg.regions factsS hs) (by decide)).1
  rw [show ([(0x20002000#64, 64)] : List (BitVec 64 × Nat)).filter (fun r => 0 < r.2) = [(0x20002000#64, 64)] from rfl] at hg
  refine ⟨DataRule.of_inv (CallRule.of (show (0x20100008#64).toNat % 16 = 8 by decide) rfl) hpre.2.1 fun q hq ↦ hq.elim (hpre.2.2.2.1 q) fun hq ho ↦ ?_, hpre.1,
    hs.tables factsS data_L hm fun t ht ↦ hashManyTables_sub ht, ⟨false, 8, 0, hasher_two, fun h ↦ absurd h (by decide), (by decide : (16#64).toNat = (2#64).toNat * 8)⟩, (by decide : (16#64).toNat < 2 ^ 63), (by decide : 32 * (2#64).toNat < 2 ^ 63),
    buf 0x20010000 224 (by decide) (by decide), buf 0x20020000 16 (by decide) (by decide), buf 0x20002000 64 (by decide) (by decide), Or.inl (by decide : (0x20002000#64).toNat + 32 * (2#64).toNat ≤ (0x20010000#64).toNat), Or.inl (by decide : (0x20002000#64).toNat + 32 * (2#64).toNat ≤ (0x20020000#64).toNat),
    apartTables (A := 0x20002000) (n := 64) (by decide) (by decide) (by decide) hashManyTables_sub hashManyTables_pos, ⟨fun l hl ↦ hg.1 l ?_, ?_⟩⟩
  · have := (own_at ho).1
    have := rgN (A := 0x20002000) (n := 64) hq (by decide)
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    exact hl.symm
  · have hp := (List.pairwise_pair (R := fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)).1 hg.2
    exact (List.pairwise_pair (R := fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)).2 (apart_comm hp)

end

/-! ## The parts of the row -/

/-- **All premises of `C208ConstructorFrame` hold together with two threads**, and so the run from there comes to the call of `keccak_f`, or to a stop. -/
theorem new_two : ∃ (_ : End) (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k ∧ ProverAsm.Contract.Commit.Merkle.NewPre (wrt 64) 0x1000 sT 16 8 8 64 m ∧
    608 + ProverAsm.Commit.X64.Merkle.Sc 64 ≤ 0x1000 ∧ MallocSpec (wrt 64) 64 ∧ CallocSpec (wrt 64) 64 ∧ 136 ≤ 8 * (64 - 8) ∧
    PoolReady sT 2 Two.pE Two.wE WarmProve.cellW (WarmProve.scW (startOf cellsAt)) m.dmem ∧ TopologyAt 2 m.dmem ∧
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Kraken.label! Keccak.keccakFSym ∨ AtStop s) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨E⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderNew
  obtain ⟨⟨-, -, -, -, -, -, hmal, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨E, k, mNewT, hk, newT_pre, by decide, hmal, hcal, by decide, pool_two.1, pool_two.2,
    (Deployment.C2.Target.C208ConstructorFrame_holds k (wrt 64) 0x1000 64 _ 16 8 8 64 mNewT hk newT_pre (by decide) hmal hcal (by decide) (by decide) (by decide) (by decide)).mono
      fun _ h ↦ h.imp (·.1) fun h ↦ h.elim (·.atStop) And.left⟩

/-- **All premises of `C208LeafHasherFrames` hold together with two threads**, and so the run from there comes to the call of `hash_many_from_state_uninit`. -/
theorem leaf_two : ∃ (_ : End) (k : Nat) (m : MachineData), Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k ∧ Keccak.LeafHashPre (wrt 64) 64 m ∧ Keccak.LeafHasherAt m.dmem (reg m .rdi) false 8 0 ∧
    0 < (reg m .r8).toNat ∧ MemsetSpec (wrt 64) 64 ∧ MemcpySpec (wrt 64) 64 ∧
    PoolReady sT 2 Two.pE Two.wE WarmProve.cellW (WarmProve.scW (startOf cellsAt)) m.dmem ∧ TopologyAt 2 m.dmem ∧
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Kraken.label! Keccak.hashManySym) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨E⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨⟨-, -, hmc, -, hms, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨E, k, mLeafT, hk, leafT_pre, hasher_two, (by decide : 0 < (2#64).toNat), hms, hmc, pool_two.1, pool_two.2,
    (Deployment.C2.Target.C208LeafHasherFrames_holds k (wrt 64) 64 false 8 0 mLeafT hk leafT_pre hasher_two (by decide : 0 < (2#64).toNat) hms hmc).mono fun _ h ↦ h.1⟩

#guard_axioms new_two
#guard_axioms leaf_two

end ProverX64V3Clmul.Runtime.Witness.Joint
