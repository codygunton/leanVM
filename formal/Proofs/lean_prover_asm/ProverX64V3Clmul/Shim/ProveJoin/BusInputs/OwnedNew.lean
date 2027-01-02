import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.OwnedOld
import ProverAsm.Model.Merkle.Ood.Commit
import ProverAsm.Heavy

/-!
# The blocks that the commitment and the transcript own at 3748 (x86-64)

Each block of the commitment's `ProverData`, of the claim's point and of the proof has a byte, is the call's (`HeldMine`) and is named once.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped OffLines dataBlocks codewordBlock BlocksApart)
open ProverAsm.Commit.X64.Ood (proofBlockOf claimBlockOf OodMore zOf valOf)
open ProverAsm.Commit.X64.Ood.Entry (openBlocks OpenKeeps)
open ProverAsm.Statement.Whir (DataBufs ProverDataAt)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

theorem cap_pos {d : DataMem} {p b : BitVec 64} {n : Nat} (h : VecAt d p b n) (hn : 0 < n) : 0 < wordOf d p 8 := by
  obtain ⟨c, h1, -, -, h2, -⟩ := h
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2]
  omega

private theorem off_add' (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Each block of a `ProverData` has a byte.** -/
theorem dataBlocks_pos {d : DataMem} {p : BitVec 64} {b : DataBufs} {N ρ : Nat} {msg : List K} (h : ProverDataAt d p b N ρ msg) (hN : 6 < N) (hm : 0 < msg.length / 2 ^ (N - 6)) : ∀ r ∈ dataBlocks b d p, 0 < r.2 := by
  obtain ⟨⟨-, -, -, _, _, -, -, -, -, hc⟩, ⟨⟨h1, -⟩, h2, -⟩, ⟨h3, -⟩, -⟩ := h
  have hcut : ProverAsm.Statement.Commit.cutOf (N - 6 + ρ) ≤ N - 6 + ρ := by unfold ProverAsm.Statement.Commit.cutOf; split <;> omega
  have hrw : 0 < rowWordsOf (msg.length / 2 ^ (N - 6)) := by unfold rowWordsOf; omega
  have p1 := cap_pos h1 (ProverAsm.Commit.X64.Keep.evals_pos (by omega))
  have p2 := cap_pos h2 (by omega)
  rw [off_add'] at p2
  have p3 := cap_pos h3 (by
    refine List.length_pos_of_ne_nil fun he ↦ ?_
    have := List.flatMap_eq_nil_iff.1 he 0 (List.mem_range.2 (by omega))
    rw [List.map_eq_nil_iff, List.range_eq_nil] at this
    exact absurd this (Nat.two_pow_pos _).ne')
  intro r hr
  unfold dataBlocks at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact Nat.mul_pos (by decide) p1
  rcases List.mem_cons.1 hr with rfl | hr
  · exact Nat.mul_pos (by decide) p2
  rcases List.mem_cons.1 hr with rfl | hr
  · exact Nat.mul_pos (by decide) p3
  unfold codewordBlock at hr
  split at hr
  · cases hr
  rename_i h2
  obtain rfl := List.mem_singleton.1 hr
  refine Nat.mul_pos (by decide) ?_
  rcases hc with ⟨-, w, hw, -⟩ | ⟨-, w, xs, ⟨hw, -⟩, hx, -⟩ | ⟨hw, -⟩
  · exact cap_pos hw (by rw [List.length_ofFn]; exact Nat.mul_pos (Nat.two_pow_pos _) hrw)
  · exact cap_pos hw hx
  · exact absurd (ProverAsm.Bus.X64.wordAt_of_usizeAt hw).2 h2

/-- **The proof's block** is the one that the `ProverState` owns. -/
theorem proof_block {σe : RtState} {sponge : Sponge} {proof : List UInt8} {stack : List K} {m m3 d : MachineData} (h : OodMore σe sponge proof stack m d) (hr : rspOf m = rspOf m3) :
    ∃ pv p, ProverAsm.Statement.TranscriptTier.ProverStateAt σe d.dmem (frameAt m3 960) (ProverAsm.Statement.Transcript.observed (zOf sponge m).2 (valOf sponge stack m))
      (proof ++ (valOf sponge stack m).toBytes) [] ⟨pv, ⟨0, p⟩, []⟩ ∧ (⟨pv, ⟨0, p⟩, []⟩ : ProverAsm.Statement.TranscriptTier.PsHeap).blocks = [proofBlockOf m3 d.dmem] ∧ 0 < (proofBlockOf m3 d.dmem).2 ∧ proofBlockOf m3 d.dmem ∈ σe.live := by
  obtain ⟨pv, p, hp⟩ := h.ps
  have e : proveOodLoc.ps m = frameAt m3 960 := by show frameAt m 960 = _; unfold frameAt; rw [hr]
  rw [e] at hp
  have hp0 := hp
  obtain ⟨-, ⟨⟨h1, h2, -, h3⟩, hl, -⟩, -⟩ := hp
  have a1 : wordOf d.dmem (off (frameAt m3 960) 240) 8 = pv.cap.toNat := h1.2
  have a2 : wordOf d.dmem (off (frameAt m3 960) 248) 8 = pv.ptr.toNat := by
    have := h2.2
    rwa [show frameAt m3 960 + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff + 8#64 = off (frameAt m3 960) 248 from off_add' _ 240 8] at this
  have e1 : proofBlockOf m3 d.dmem = (pv.ptr, pv.cap.toNat) := by
    unfold proofBlockOf
    rw [a1, a2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h0 : 0 < pv.cap.toNat := by
    have : (valOf sponge stack m).toBytes.length = 24 := by simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    replace h3 : _ ≤ pv.cap.toNat := h3
    rw [List.length_append] at h3
    omega
  have hn : pv.cap ≠ 0 := fun h ↦ by rw [h] at h0; exact absurd h0 (by decide)
  have e2 : pv.block 1 = [(pv.ptr, pv.cap.toNat)] := by
    unfold ProverAsm.Statement.TranscriptTier.VecHdr.block
    rw [ite_eq_right hn, Nat.one_mul]
  refine ⟨pv, p, hp0, ?_, e1 ▸ h0, ?_⟩
  · rw [e1]
    unfold ProverAsm.Statement.TranscriptTier.PsHeap.blocks
    rw [e2]
    rfl
  · rw [e1]
    exact (hl _ (e2 ▸ List.mem_singleton_self _)).1

namespace AtPacket
variable [CallShape] [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {S : Nat} {σ σ1 σ' σe σ3 : RtState} {T T' : Nat} {pool wp pool' wp' cell tb q : BitVec 64} {off : Nat} {sc sc' : Scratches} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {mx d m1 m2 m3 m' : MachineData} {a : BuildArgs}
  {W : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {lines : Nat → BitVec 64 × Nat} {b : DataBufs}
  (Z : AtPacket cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx d σ1 m1 σ' T' pool' wp' sc' a W Q iv pi m2 σe lines m')
include Z

local notation "news" => openBlocks b m3 m'.dmem ++ [proofBlockOf m3 m'.dmem]

/-- **The new blocks are the call's**, each is named once, and the run from 2656 was given their bytes. -/
theorem new_held (hpos : ∀ r ∈ news, 0 < r.2) (ha : BlocksApart (openBlocks b m3 m'.dmem)) (hk : OpenKeeps rt (S + 8) σ3 T' pool' wp' cell sc' m3 m'.dmem (openBlocks b m3 m'.dmem) [proofBlockOf m3 m'.dmem] σe lines m')
    (hl : proofBlockOf m3 m'.dmem ∈ σe.live) (ho : OffLines T' lines (proofBlockOf m3 m'.dmem)) (hg : ∀ r ∈ news, 0 < r.2 → ∀ q, InRange r.1 r.2 q → Given σ' T' sc' (traceBlocks m2.dmem (frameAt m2 536)) m2 q) :
    (∀ r ∈ news, HeldMine σ (sc.blocks T) (buildFreed a m1) mx σe T' pool' wp' (withLines sc' lines) m' r) ∧ (news).Nodup := by
  have hb := fun r hr ↦ (hk.blocks r hr (hpos r (List.mem_append_left _ hr))).1
  refine ⟨fun r hr ↦ ?_, List.nodup_append'.2 ⟨?_, List.nodup_singleton _, fun r hr h ↦ (hb r hr).2.2 h⟩⟩
  · rcases List.mem_append.1 hr with h | h
    · exact Z.mine_new (hb r h).1 (hb r h).2.1 (hg r hr (hpos r hr))
    · obtain rfl := List.mem_singleton.1 h
      exact Z.mine_new hl ho (hg _ hr (hpos _ hr))
  · refine ha.imp_of_mem fun {r c} hr hc h he ↦ ?_
    subst he
    have h0 := hpos r (List.mem_append_left _ hr)
    have := h h0 h0
    unfold Apart at this
    omega

end AtPacket

#guard_axioms dataBlocks_pos
#guard_axioms proof_block
#guard_axioms AtPacket.new_held

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
