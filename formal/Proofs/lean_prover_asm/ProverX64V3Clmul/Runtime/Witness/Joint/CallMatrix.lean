import ProverX64V3Clmul.Runtime.Witness.Joint.JointC2
import ProverX64V3Clmul.Runtime.Witness.Joint.PreC2C3
import ProverX64V3Clmul.Runtime.Witness.Joint.CompleteCuts
import ProverAsm.Commit.X64.CallMatrixTarget

/-!
# C2.08 on the joint host

On `hostS` (`Joint/Host.lean`), with the runtime `wrt 64`, the code is placed and the library's contracts hold that the parts of `C208CallMatrix` take.

The row's parts speak of runs from five places: the entries of `new` and `LeafHasher::hash`, the heads of `complete`'s two loops, and two places in `drain`. So no one state meets them all. Each part has its own state here, which meets all its premises:

- `new_site`: `C208ConstructorFrame`; `leaf_site`: `C208LeafHasherFrames`, with rows that are hashed in place; `complete_sites`: `C208CompleteFrames`, both loops, in a process with a pool of two threads.
- `C208GrindFnCall`, with two threads, is in `DrainGrind.lean`, on a host that has the pinned `drain`.
- The other parts take no state.

**What they do not show**: that a run comes to these states. No state is shown of a `LeafHasher` that gathers rows first (`staged`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand ProverAsm.Witness.PlaceCells
open ProverAsm.Witness ProverAsm.Statement ProverAsm.Contract.Prove.EntryImage

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C2.08 on the joint host**: the callees of `C208ConfinedFrames` are placed on this host together, so their confined contracts hold; the two callers are placed, and the allocator, `memset` and
`memcpy` meet their contracts at 64 bytes. -/
example : (∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k) ∧ (∃ k, Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k) ∧
    MallocSpec (wrt 64) 64 ∧ CallocSpec (wrt 64) 64 ∧ MemsetSpec (wrt 64) 64 ∧ MemcpySpec (wrt 64) 64 ∧
    ProverAsm.Statement.Keccak.KeccakFSpec ∧ ProverAsm.Keccak.X64.HashManySpecIn 64 ∧ ProverAsm.Commit.X64.LeafHash.LeafHashSpecIn 64 ∧
    ProverAsm.Witness.X64.Linear.LinearSpecIn := by
  obtain ⟨ks, h1⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨kh, h2⟩ := placedS_Keccak_LanesHashManyFromStateUninit
  obtain ⟨kl, h3⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨kp, h4⟩ := placed_witnessXor
  obtain ⟨⟨-, -, hmc, -, hms, -, hmal, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨placedS_Commit_MerkleBuilderNew, placedS_Commit_MerkleBuilderComplete, hmal, hcal, hms, hmc,
    Deployment.C2.Target.C208ConfinedFrames_holds ks kh kl kp 64 h1 h2 h3 h4⟩

/-- The entry of `new(1, 1, 1, 18)`: 17 words of zeros before the data, so a block of them. -/
def mNew : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20001000, rsi := 1, rdx := 1, rcx := 1, r8 := 18 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atNew : AtP mNew := ⟨rfl, rfl⟩

/-- **`new`'s precondition.** -/
theorem new_pre : ProverAsm.Contract.Commit.Merkle.NewPre (wrt 64) 0x1000 ColdFill.σC 1 1 1 18 mNew := by
  have h := atNew
  have hS : 0x1000 ≤ 0x1000000 := by decide
  have hb := regionsOne h (S := 0x1000) (A := 0x20001000) (n := 328) hS (by decide) (by decide)
  have rl : Keccak.rcBytes.length = 192 := by decide +kernel
  have rp : 0 < Keccak.rcBytes.length := by rw [rl]; decide
  refine ⟨h.rtPre hS, rfl, by rw [h.rsp]; decide, (h.buf (S := 0x1000) (A := 0x20001000) (n := 328) hS (by decide) (by decide)).1, ?_, ⟨fun r hr ↦ ?_, ?_⟩, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩
  · exact h.tables hS keccakFTables_sub (by unfold Keccak.keccakFTables; exact List.forall_mem_singleton.2 rp)
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact hb.1 _ (List.mem_singleton_self _)
    · unfold Keccak.keccakFTables tableRegions at hr
      rw [List.map_singleton] at hr
      obtain rfl := List.mem_singleton.1 hr
      refine ⟨⟨tableNoWrap rc_mem, ?_⟩, fun i hi ↦ not_own_table rc_mem (ProverAsm.Runtime.inRange_add hi), (ColdFill.linkC factsS).link.got _ (List.mem_append_left _ (table_fixed rc_mem))⟩
      rw [h.rsp, sub_eq (by decide)]
      exact apart_comm (apartTableHi (by decide) (by decide) (by decide) rc_mem rp)
  · unfold Keccak.keccakFTables tableRegions
    refine List.pairwise_pair.2 ?_
    exact apartTable (A := 0x20001000) (n := 328) (by decide) (by decide) (by decide) rc_mem rp

/-- **All premises of `C208ConstructorFrame` hold together**, and so the run from there comes to the call of `keccak_f`, or to a stop. -/
theorem new_site : ∃ k m, Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k ∧ ProverAsm.Contract.Commit.Merkle.NewPre (wrt 64) 0x1000 ColdFill.σC 1 1 1 18 m ∧
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Kraken.label! Keccak.keccakFSym ∨ AtStop s) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderNew
  obtain ⟨⟨-, -, -, -, -, -, hmal, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨k, mNew, hk, new_pre, (Deployment.C2.Target.C208ConstructorFrame_holds k (wrt 64) 0x1000 64 _ 1 1 1 18 mNew hk new_pre (by decide) hmal hcal (by decide) (by decide) (by decide) (by decide)).mono
    fun _ h ↦ h.imp (·.1) fun h ↦ h.elim (·.atStop) And.left⟩

/-- **All premises of `C208LeafHasherFrames` hold together**, for a hasher of rows in place, and so the run from there comes to the call of `hash_many_from_state_uninit`. -/
theorem leaf_site : ∃ k m, Placed ProverX64V3Clmul.Commit.LeafHasherHash.code k ∧ Keccak.LeafHashPre (wrt 64) 64 m ∧ Keccak.LeafHasherAt m.dmem (reg m .rdi) false 0 0 ∧ 0 < (reg m .r8).toNat ∧
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Kraken.label! Keccak.hashManySym) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨k, hk⟩ := placedS_Commit_LeafHasherHash
  obtain ⟨⟨-, -, hmc, -, hms, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  exact ⟨k, mLeafHash, hk, leafHash_pre, hasherAt, by decide, (Deployment.C2.Target.C208LeafHasherFrames_holds k (wrt 64) 64 false 0 0 mLeafHash hk leafHash_pre hasherAt (by decide) hms hmc).mono fun _ h ↦ h.1⟩

/-- **All premises of `C208CompleteFrames` hold together** at the head of each loop, with a pool of two threads, and so both loops come to their call of `hash_many_from_state_uninit`. -/
theorem complete_sites : ∃ (k : Nat) (c c' : ProverAsm.Commit.X64.Complete.Call) (g g' : Nat → BitVec 64) (s s' : MachineState), Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k ∧
    (ProverAsm.Commit.X64.Complete.PreC c ∧ NativeRustcX64.Sym.Cfg.At2 k c.m0 ProverAsm.Commit.X64.Complete.fsz c.Out c.Hx ProverAsm.Commit.X64.Complete.c10 c.P10 g s ∧ TopologyAt 2 s.data.dmem) ∧
    (ProverAsm.Commit.X64.Complete.PreC c' ∧ NativeRustcX64.Sym.Cfg.At2 k c'.m0 ProverAsm.Commit.X64.Complete.fsz c'.Out c'.Hx ProverAsm.Commit.X64.Complete.c5 c'.P5 g' s' ∧ TopologyAt 2 s'.data.dmem) ∧
    Eventually (step1 Host.exe) (fun a ↦ a.pc = Kraken.label! Keccak.hashManySym) s ∧ Eventually (step1 Host.exe) (fun a ↦ a.pc = Kraken.label! Keccak.hashManySym) s' := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderComplete
  obtain ⟨p1, a1⟩ := cut10 k
  obtain ⟨p2, a2⟩ := cut5 k
  have ht : TopologyAt 2 dLv := (TwoState.pool_readyT factsS threadsS data_L).1.1
  exact ⟨k, cLv 8, cLv 16, _, _, s10 k, s5 k, hk, ⟨p1, a1, ht⟩, ⟨p2, a2, ht⟩, ((Deployment.C2.Target.C208CompleteFrames_holds k _ _ _ hk p1).1 a1).mono fun _ h ↦ h.1,
    ((Deployment.C2.Target.C208CompleteFrames_holds k _ _ _ hk p2).2 a2).mono fun _ h ↦ h.1⟩

#guard_axioms new_site
#guard_axioms leaf_site
#guard_axioms complete_sites

end ProverX64V3Clmul.Runtime.Witness.Joint
