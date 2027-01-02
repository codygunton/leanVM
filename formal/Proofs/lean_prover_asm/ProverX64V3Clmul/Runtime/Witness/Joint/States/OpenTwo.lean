import ProverX64V3Clmul.Runtime.Witness.Joint.States.LayerTwo
import ProverX64V3Clmul.KeccakGkr.Rows.Open
import ProverAsm.Runtime.LibcWitness.HoleLib
import ProverAsm.Heavy

/-!
# C9.16 and C9.17: a call of `open::open` with two threads

`open_entry_two`: `OpenEntry` at a state with a pool of two threads, for one step, each column of its size, each claim with the lengths that the text asks for, each instance point, and the sums and weights at it that `AtInstance::new`
makes of any first claim and any weights of the input words. `open_rows_two`: on one host this state meets, together with the placed code, the library's contracts and the stack, each premise of the rows C9.16 (`OpenStepRounds`) and
C9.17 (`SlotSumcheck`), which are the same.

The host is the model host with one library as code, and the second thread is in the runtime's state (`Good.lean`). The pool is ready. Nothing uses where the library's code is. The state is built: no run is shown to reach it.
-/

namespace ProverAsm.Witness.OpenTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakValues ProverAsm.Witness.BusCallsTwo
open ProverX64V3Clmul.Runtime.Witness.Joint (Put blocksAt nexts)
open ProverX64V3Clmul.KeccakGkr.Prove (OpenKPre OpenImage OpenMoved claimBlocks ClaimAt)
open ProverX64V3Clmul.KeccakGkr.Rows
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap VecHdr psSize)
open ProverAsm.Model.KeccakGkr (AtInstance)
open ProverAsm.Model.KeccakGkr.Stage (packLog InstanceAt instanceAt_new)

/-! ## The places -/

/-- The sizes of the heap blocks: the proof, the claim's point and weights, the equality table, the sums at the instance point, the two tables of weights. -/
def sizes : List Nat := [64, 144, 38400, 12288, 24576, 98304, 98304]

abbrev fA : BitVec 64 := 0x10000520
abbrev qA : BitVec 64 := 0x10000570
abbrev wA : BitVec 64 := 0x10000610
abbrev tA : BitVec 64 := 0x10009C20
abbrev uA : BitVec 64 := 0x1000CC30
abbrev vA : BitVec 64 := 0x10012C40
abbrev zA : BitVec 64 := 0x1002AC50

def blocksA : List (BitVec 64 × Nat) := [(fA, 64), (qA, 144), (wA, 38400), (tA, 12288), (uA, 24576), (vA, 98304), (zA, 98304)]

theorem blocks_at : blocksAt 0x10000510 sizes = blocksA := by decide

abbrev aA : BitVec 64 := 0x21000010
abbrev oA : BitVec 64 := 0x21001000
abbrev sA : BitVec 64 := 0x21002000
abbrev cA : BitVec 64 := 0x21004000
abbrev eA : BitVec 64 := 0x21005000
abbrev iA : BitVec 64 := 0x21006000
abbrev bA : BitVec 64 := 0x22000000

/-- The words: the call's three arguments on the stack, the transcript and its proof, the claim with its two buffers, the equality table, the sums and the weights, the column. -/
def words (cl : KeccakClaim) (eq : Array E) (ai : AtInstance) (col : Array K) : List Put :=
  [lput aA [cA.toNat, eA.toNat, iA.toNat], lput sA (List.replicate 30 0 ++ [64, fA.toNat, 24, 0, 8, 0]), wput fA 3 (fun _ ↦ 0), lput cA [6, qA.toNat, 6, 1600, wA.toNat, 1600],
    wput (cA + 48#64) (3 * 1) (limbs [cl.value]), wput (cA + 72#64) (3 * 16) (limbs cl.mu), wput qA (3 * 6) (limbs cl.point), wput wA (3 * 1600) (limbs cl.weights), lput eA [512, tA.toNat, 512],
    wput tA (3 * 512) (limbs eq.toList), lput iA [512, uA.toNat, 512, 4096, vA.toNat, 4096, 4096, zA.toNat, 4096], wput uA (3 * (2 * 512)) (limbs ai.sums.toList), wput vA (3 * 4096) (limbs ai.committedWeights.toList),
    wput zA (3 * 4096) (limbs ai.blockWeights.toList), wput bA 32768 fun k ↦ (col.getD k 0).lane.toNat]

/-- Their places. -/
def places : List (BitVec 64 × Nat) :=
  [(aA, 24), (sA, 288), (fA, 24), (cA, 48), (cA + 48#64, 24), (cA + 72#64, 384), (qA, 144), (wA, 38400), (eA, 24), (tA, 12288), (iA, 72), (uA, 24576), (vA, 98304), (zA, 98304), (bA, 262144)]

theorem words_places (cl : KeccakClaim) (eq : Array E) (ai : AtInstance) (col : Array K) : (words cl eq ai col).map (fun e ↦ (e.1, e.2.1)) = places := rfl

/-- The heap of the transcript: the proof's block. -/
def heapA : PsHeap := ⟨⟨64, fA⟩, ⟨0, 8⟩, []⟩

/-- The regions of the call, the transcript and its block first. -/
def regionsA : List (BitVec 64 × Nat) :=
  [(sA, 288), (fA, 64), (oA, 48), (cA, 456), (eA, 24), (iA, 72), (qA, 144), (wA, 38400), (tA, 12288), (uA, 24576), (vA, 98304), (zA, 98304)]

theorem regions_apart : regionsA.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  unfold Apart
  decide

/-- The state at the entry. -/
def mA (d : DataMem) : MachineData where
  regs := { rsp := 0x21000008, rdi := .ofBitVec oA, rsi := .ofBitVec sA, rdx := 9, rcx := 12, r8 := .ofBitVec bA, r9 := 32768 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The moved arguments: the equality table and the instance's sums and weights, with their blocks. -/
def movedA (eq : Array E) (ai : AtInstance) : OpenMoved := ⟨eq, ai, (tA, 512), (uA, 512), (vA, 4096), (zA, 4096)⟩

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat}

omit [Host] [End] in
/-- The sums and weights at the instance, for a column and a claim. -/
theorem instance_new {P : Nat} (hP : 5 ≤ P) {col : Array K} {cl first : KeccakClaim} {eq bw : Array E} (hbw : bw.size = 4096) :
    InstanceAt ⟨fun n ↦ col.getD n 0, P, cl, eq, fun o z ↦ (ProverAsm.Model.KeccakGkr.slotWeights (ProverAsm.Model.KeccakGkr.shapeOf P) first 1 ((ProverAsm.Model.KeccakGkr.shapeOf P).segments - 1)).getD (64 * o + z) 0,
      fun o z ↦ bw.getD (64 * o + z) 0⟩ (AtInstance.new (ProverAsm.Model.KeccakGkr.shapeOf P) col first bw) :=
  instanceAt_new hP rfl hbw (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl

/-- **The entry of `open::open` with two threads**, for one step and any sums and weights `ai` at the instance. -/
theorem open_entry_of (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) {col : Array K} (hcol : col.size = 32768) {cl : KeccakClaim} (hp : cl.point.length = 6) (hw : cl.weights.length = 1600)
    (hmu : cl.mu.length = 16) {inst : List E} (hi : inst.length = 9) {ai : AtInstance} {cwf bwf : Nat → Nat → E} (hin : ∀ P, P = 5 → InstanceAt ⟨fun n ↦ col.getD n 0, P, cl, eqTable inst, cwf, bwf⟩ ai) :
    ∃ (a : OpenCall) (m : MachineData), a.X.T = 2 ∧ a.steps = 1 ∧ a.col = col ∧ a.claim = cl ∧ a.inst = inst ∧ a.moved.ai = ai ∧ OpenEntry (wrt B) S tbP cellW (C scratchDtpoffLabel) a m ∧
      (∀ p, a.Rd p → (m.dmem.get? p).isSome) ∧ NoneOf InHole m.dmem := by
  have hpk : packLog 1 = 5 := packLog_small (by decide)
  have hs1 : ai.sums.size = 1024 := (hin 5 rfl).size.trans (show 2 ^ (5 + 4) * 2 = 1024 by decide)
  obtain ⟨hs2, hs3⟩ := (hin 5 rfl).sizes
  have hs4 : (eqTable inst).size = 512 := by rw [ProverAsm.Model.KeccakGkr.size_eqTable inst, hi]; rfl
  generalize he : eqTable inst = eq at *
  obtain ⟨σ, d, s⟩ := (good_start hF hT).step hF hT sizes (words cl eq ai col) (by decide) (by decide) (fun e he ↦ by
      have hm : (e.1, e.2.1) ∈ places := by
        rw [← words_places cl eq ai col]
        exact List.mem_map_of_mem (f := fun e : Put ↦ (e.1, e.2.1)) he
      have hr : ∀ r ∈ places, Room (blocksAt 0x10000510 sizes) r := by
        rw [blocks_at]
        unfold Room
        decide
      exact hr _ hm)
    (by
      have h : places.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by unfold Apart; decide
      rw [← words_places cl eq ai col, List.pairwise_map] at h
      exact h)
  have g := s.good
  have W : Words d (words cl eq ai col) := s.words
  have hst : StackIn (mA d) S 0x21000008 := ⟨rfl, by omega, by decide⟩
  have live : ∀ b ∈ blocksA, b ∈ σ.live := fun b hb ↦ (s.live b).2 (.inl (by rw [blocks_at]; exact hb))
  have mem : ∀ {r : BitVec 64 × Nat}, 0x20000000 ≤ r.1.toNat → r.1.toNat + r.2 ≤ 0x28000000 → Calm' C σ d r := fun h h' ↦ calm_mem hF hT g ⟨h, h'⟩
  have calm : ∀ r ∈ regionsA, Calm' C σ d r := fun r hr ↦ by
    have h : ∀ r ∈ regionsA, r ∈ blocksA ∨ (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) := by decide
    exact (h r hr).elim (fun h ↦ s.calm r (by rw [blocks_at]; exact h)) fun h ↦ mem h.1 h.2
  have off : ∀ r ∈ regionsA, r.1.toNat + r.2 ≤ 0x21000008 - S ∨ 0x21000008 + 8 ≤ r.1.toNat := fun r hr ↦ by
    have h : ∀ r ∈ regionsA, r.1.toNat + r.2 ≤ 0x20F00000 ∨ 0x21000008 + 8 ≤ r.1.toNat := by decide
    have := h r hr
    omega
  have mapped : ∀ r ∈ regionsA, Mapped d r.1 r.2 := fun r hr i hi ↦ g.some' _ (by have := ((calm r hr).2 _ (ProverAsm.Runtime.inRange_add hi)).2.2; omega)
  have hps : ProverStateAt σ d sA spongeZ (List.replicate 24 0) [] heapA := LayerTwo.transcript_put W (by simp [words]) (by simp [words]) (live _ (by simp [blocksA])) (mapped (fA, 64) (by simp [regionsA]))
    (by unfold NoWrap; decide) (by unfold ProverAsm.Statement.TranscriptTier.Disjoint NoWrap Apart; decide)
  have hsets : (sA, psSize) :: heapA.blocks ++ ((oA, 48) :: (cA, 456) :: (eA, 24) :: (iA, 72) :: claimBlocks (qA, 6) (wA, 1600) ++ (movedA eq ai).taken) = regionsA := by
    show (sA, psSize) :: heapA.blocks ++ ((oA, 48) :: (cA, 456) :: (eA, 24) :: (iA, 72) :: claimBlocks (qA, 6) (wA, 1600) ++ (movedA #[] ⟨#[], #[], #[]⟩).taken) = regionsA
    decide
  have hc : ∀ r ∈ (sA, psSize) :: heapA.blocks ++ ((oA, 48) :: (cA, 456) :: (eA, 24) :: (iA, 72) :: claimBlocks (qA, 6) (wA, 1600) ++ (movedA eq ai).taken), Calm' C σ d r := by rw [hsets]; exact calm
  have inr : ∀ r ∈ ((oA, 48) :: (cA, 456) :: (eA, 24) :: (iA, 72) :: claimBlocks (qA, 6) (wA, 1600) ++ (movedA eq ai).taken : List (BitVec 64 × Nat)), r ∈ regionsA := fun r hr ↦
    hsets ▸ List.mem_append_right _ hr
  have rdn : ∀ p, InRange bA 262144 p → 0x22000000 ≤ p.toNat ∧ p.toNat < 0x28000000 := fun p hp ↦ by
    have := in_nat (r := (bA, 262144)) hp (by decide)
    have : bA.toNat = 0x22000000 := rfl
    dsimp only at *
    omega
  have rdc : ∀ p, InRange bA 262144 p → ¬ σ.own p ∧ ¬ (XG C).Shared (scW C).lines d p := fun p hp ↦
    have := (mem (r := (bA, 262144)) (by decide) (by decide)).2 p hp
    ⟨this.1, this.2.1⟩
  have rdo : ∀ r ∈ regionsA, ∀ p, InRange bA 262144 p → ¬ InRange r.1 r.2 p := fun r hr p hp h ↦ by
    have h0 : ∀ r ∈ regionsA, r.1.toNat + r.2 ≤ 0x22000000 := by decide
    have := in_nat h (calm r hr).1
    have := h0 r hr
    have := rdn p hp
    omega
  have hclaim : ClaimAt (fun _ ↦ True) d cA (qA, 6) (wA, 1600) cl := by
    have H : ∀ k < 6, ∀ {v : Nat}, ([6, qA.toNat, 6, 1600, wA.toNat, 1600] : List Nat)[k]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (cA + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
      lput_word W (l := [6, qA.toNat, 6, 1600, wA.toNat, 1600]) (by simp [words]) k hk hv h64
    have v0 : HdrAt d cA 6 qA.toNat cl.point.length := ⟨H 0 (by decide) rfl (by decide), H 1 (by decide) rfl (by decide), by rw [hp]; exact H 2 (by decide) rfl (by decide)⟩
    have v1 : HdrAt d (at' cA 24) 1600 wA.toNat cl.weights.length := ⟨H 3 (by decide) rfl (by decide), H 4 (by decide) rfl (by decide), by rw [hw]; exact H 5 (by decide) rfl (by decide)⟩
    refine ⟨vecE_put W v0 (by simp [words]) (by omega) (covers_all (by decide)) (by decide) (by decide) (covers_all (by decide)), v0.cap, v0.ptr,
      vecE_put W v1 (by simp [words]) (by omega) (covers_all (by decide)) (by decide) (by decide) (covers_all (by decide)), v1.cap, v1.ptr, ?_, hmu,
      slice_put (a := cA + 72#64) (n := 16) W (by simp [words]) (by omega) (covers_all (by decide)) (by decide) (by decide)⟩
    exact f192_put (xs := [cl.value]) (a := cA + 48#64) (n := 1) (i := 0) W (by simp [words]) (covers_all (by decide)) (by decide)
  have A : ∀ k < 3, ∀ {v : Nat}, ([cA.toNat, eA.toNat, iA.toNat] : List Nat)[k]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (aA + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
    lput_word W (l := [cA.toNat, eA.toNat, iA.toNat]) (by simp [words]) k hk hv h64
  have Q : ∀ k < 3, ∀ {v : Nat}, ([512, tA.toNat, 512] : List Nat)[k]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (eA + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
    lput_word W (l := [512, tA.toNat, 512]) (by simp [words]) k hk hv h64
  have I : ∀ k < 9, ∀ {v : Nat}, ([512, uA.toNat, 512, 4096, vA.toNat, 4096, 4096, zA.toNat, 4096] : List Nat)[k]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (iA + BitVec.ofNat 64 (8 * k)) 8 v :=
    fun k hk v hv h64 ↦ lput_word W (l := [512, uA.toNat, 512, 4096, vA.toNat, 4096, 4096, zA.toNat, 4096]) (by simp [words]) k hk hv h64
  have q0 : HdrAt d eA 512 tA.toNat eq.toList.length := ⟨Q 0 (by decide) rfl (by decide), Q 1 (by decide) rfl (by decide), by rw [Array.length_toList, hs4]; exact Q 2 (by decide) rfl (by decide)⟩
  have i0 : HdrAt d iA 512 uA.toNat (ai.sums.toList.length / 2) := ⟨I 0 (by decide) rfl (by decide), I 1 (by decide) rfl (by decide), by rw [Array.length_toList, hs1]; exact I 2 (by decide) rfl (by decide)⟩
  have i1 : HdrAt d (at' iA 24) 4096 vA.toNat ai.committedWeights.toList.length :=
    ⟨I 3 (by decide) rfl (by decide), I 4 (by decide) rfl (by decide), by rw [Array.length_toList, hs2]; exact I 5 (by decide) rfl (by decide)⟩
  have i2 : HdrAt d (at' iA 48) 4096 zA.toNat ai.blockWeights.toList.length :=
    ⟨I 6 (by decide) rfl (by decide), I 7 (by decide) rfl (by decide), by rw [Array.length_toList, hs3]; exact I 8 (by decide) rfl (by decide)⟩
  have hap : ((sA, psSize) :: heapA.blocks ++ ((oA, 48) :: (cA, 456) :: (eA, 24) :: (iA, 72) :: claimBlocks (qA, 6) (wA, 1600) ++ (movedA eq ai).taken)).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by rw [hsets]; exact regions_apart
  have pre : OpenKPre (wrt B) S σ (XG C) (scW C).lines (InRange bA 262144) ⟨9, 12⟩ col cl (qA, 6) (wA, 1600) (movedA eq ai) cA eA iA spongeZ (List.replicate 24 0) [] heapA (mA d) := by
    refine ⟨Good.tcall hF hT g hst (by decide) rfl hps (fun r hr ↦ ⟨hc r hr, off r (hsets ▸ hr)⟩) hap, A 0 (by decide) rfl (by decide), A 1 (by decide) rfl (by decide),
      A 2 (by decide) rfl (by decide), rfl, rfl, hcol.symm, ?_, fun p hp ↦ ⟨(rdc p hp).1, fun h ↦ ?_, fun ⟨r, hr, h⟩ ↦ rdo r (inr r hr) p hp h,
      rdo (sA, 288) (by simp [regionsA]) p hp, fun ⟨r, hr, h⟩ ↦ rdo r (hsets ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hr)) p hp h, (rdc p hp).2, got_byte hF (by have := rdn p hp; omega)⟩,
      mapped (oA, 48) (by simp [regionsA]), hclaim, ?_, q0.cap, q0.ptr, ?_, i0.cap, i0.ptr, ?_, i1.cap, i1.ptr, ?_, i2.cap, i2.ptr, ?_, ?_⟩
    · exact column_put (a := bA) W (by rw [hcol]; simp [words]) (by rw [hcol]; exact ⟨by decide, fun _ h ↦ h⟩) (by decide) (by decide)
    · have := hst.at h
      have := rdn p hp
      omega
    · exact vecE_put (xs := eq.toList) W q0 (by simp [words]) (by rw [Array.length_toList, hs4]) (covers_all (by decide)) (by decide) (by decide) (covers_all (by decide))
    · exact pairs_put (xs := ai.sums.toList) W i0 (by simp [words]) (by rw [Array.length_toList, hs1]) (by rw [Array.length_toList, hs1]) (covers_all (by decide)) (by decide) (by decide) (covers_all (by decide))
    · exact vecE_put (xs := ai.committedWeights.toList) W i1 (by simp [words]) (by rw [Array.length_toList, hs2]) (covers_all (by decide)) (by decide) (by decide) (covers_all (by decide))
    · exact vecE_put (xs := ai.blockWeights.toList) W i2 (by simp [words]) (by rw [Array.length_toList, hs3]) (covers_all (by decide)) (by decide) (by decide) (covers_all (by decide))
    · show ∀ b ∈ [(tA, 512), (uA, 512), (vA, 4096), (zA, 4096)], 0 < b.2
      decide
    · have hb : ∀ b ∈ claimBlocks (qA, 6) (wA, 1600) ++ (movedA #[] ⟨#[], #[], #[]⟩).taken, b ∈ blocksA := by decide
      exact fun b h ↦ live b (hb b h)
  have hd : ∀ q : BitVec 64, q.toNat < 0x5000000 → d.get? q = (dT G C esM).get? q := fun q hq ↦ s.same' q (fun ho ↦ by have := own_at ho; omega) fun ha ↦ by unfold Area at ha; omega
  let a : OpenCall := ⟨1, col, σ, XG C, (scW C).lines, InRange bA 262144, cl, inst, cwf, bwf, (qA, 6), (wA, 1600), movedA eq ai, cA, eA, iA, spongeZ, List.replicate 24 0, [], heapA⟩
  refine ⟨a, mA d, rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, Good.imageOff hF g hst hc, (loaded hF).link, fun l hl ↦ ?_, LayerTwo.threads_off hF hT, ?_, ?_, hw, hmu, ?_, he.symm, ?_, ?_, g.there.ready, ?_, ⟨tb_eq.symm, rfl, rfl⟩, show (0x21000008#64).toNat + 32 ≤ 2 ^ 64 by decide, fun p hp ↦ ?_⟩,
    fun p hp ↦ g.some' p (by have := rdn p hp; omega), fun q hq ↦ g.none' q (Nat.le_trans (by decide) hq.1)⟩
  · show OpenKPre _ _ _ _ _ _ ⟨packLog 1 + 4, 12⟩ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hpk]
    exact pre
  · have hw := (index_at hF data_mle hl).2.2
    have e := part_at hF (tls_label hl) (o := 8) (n := 8) (by decide)
    refine hw.of_agree fun i hi ↦ hd _ ?_
    have h2 : (addrOf l + 8#64).toNat = ProverAsm.Witness.ImageWindows.idxAddr ProverAsm.Witness.ImageWindows.proveLabels l + 8 := e.1
    have := e.2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h2]
    omega
  · show col.size = 64 * 2 ^ (packLog 1 + 4)
    rw [hpk, hcol]
    rfl
  · show cl.point.length = packLog 1 + 1
    rw [hp, hpk]
  · show inst.length = packLog 1 + 4
    rw [hi, hpk]
  · show InstanceAt ⟨fun n ↦ col.getD n 0, packLog 1, cl, eqTable inst, cwf, bwf⟩ ai
    rw [he]
    exact hin _ hpk
  · show (List.replicate 24 (0 : UInt8)).length < _
    rw [List.length_replicate]
    decide
  · exact (ProverX64V3Clmul.Mle.FillTab.mleDisp_it ..).trans (by rw [show (scW C).tbs 0 = tbE 0 from rfl, tb_eq])
  · have hp : InRange aA 24 p := hp
    have hr : ∀ r ∈ regionsA, ¬ InRange r.1 r.2 p := fun r hr h ↦ by
      have h0 : ∀ r ∈ regionsA, r.1.toNat + r.2 ≤ aA.toNat ∨ aA.toNat + 24 ≤ r.1.toNat := by decide
      have h1 := in_nat (r := (aA, 24)) hp (by decide)
      have h2 := in_nat h (calm r hr).1
      have h3 := h0 r hr
      dsimp only at h1
      omega
    have ho := (mem (r := (aA, 24)) (by decide) (by decide)).2 p hp
    have hlow : 0x20000000 ≤ p.toNat ∧ p.toNat < 0x28000000 := by
      have h1 := in_nat (r := (aA, 24)) hp (by decide)
      have h2 : 0x20000000 ≤ aA.toNat ∧ aA.toNat + 24 ≤ 0x28000000 := by decide
      dsimp only at h1
      omega
    exact ⟨ho.1, fun ⟨r, hr', h⟩ ↦ hr r (inr r hr') h, hr (sA, 288) (by simp [regionsA]), fun ⟨r, hr', h⟩ ↦ hr r (hsets ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hr')) h, ho.2.1,
      got_byte hF (by omega), fun ⟨r, hr', h⟩ ↦ by have := (fixed_off hF hr' h).1; omega⟩

/-- **The entry of `open::open` with two threads**, with the sums and weights that the specification makes of a column, a first claim and the block's weights. -/
theorem open_entry_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) {col : Array K} (hcol : col.size = 32768) {cl : KeccakClaim} (hp : cl.point.length = 6) (hw : cl.weights.length = 1600)
    (hmu : cl.mu.length = 16) {inst : List E} (hi : inst.length = 9) (first : KeccakClaim) {bw : Array E} (hbw : bw.size = 4096) :
    ∃ (a : OpenCall) (m : MachineData), a.X.T = 2 ∧ a.steps = 1 ∧ a.col = col ∧ a.claim = cl ∧ a.inst = inst ∧ a.moved.ai = AtInstance.new (ProverAsm.Model.KeccakGkr.shapeOf 5) col first bw ∧
      OpenEntry (wrt B) S tbP cellW (C scratchDtpoffLabel) a m ∧ (∀ p, a.Rd p → (m.dmem.get? p).isSome) ∧ NoneOf InHole m.dmem :=
  open_entry_of hF hT hS hcol hp hw hmu hi fun P hP ↦ by
    subst hP
    exact instance_new (Nat.le_refl 5) hbw

end

/-- **The premises of C9.16 and C9.17 hold together, with two threads**: on one host the placed code of all the prover's functions, the library's contracts (`BusCalls`) and the code of `open::open`; and, for the column that the build writes
for one Keccak state, each claim of the right lengths and each instance point, a call with enough stack whose pool is ready with two threads. There is a round over the step, the first. -/
theorem open_rows_two : ∃ (_ : Host) (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat), ProverAsm.Contract.Bus.Rows.BusCalls rt S0 Sw tb cell off ∧ Placed openCode k ∧ openStack S0 ≤ S ∧ rt.budget = S0 ∧
    ∀ state : KeccakState, ∀ cl : KeccakClaim, cl.point.length = 6 → cl.weights.length = 1600 → cl.mu.length = 16 → ∀ inst : List E, inst.length = 9 →
      ∃ (a : OpenCall) (m : MachineData), a.X.T = 2 ∧ a.steps = 1 ∧ ProverAsm.Model.KeccakGkr.Witness.WrittenBy 5 #[state] a.col ∧ a.claim = cl ∧ a.inst = inst ∧ 0 < a.rounds ∧ OpenEntry rt S tb cell off a m := by
  obtain ⟨H, hF, hT, hB, hP, -⟩ := host_two
  let _ := H
  obtain ⟨_⟩ := end_exists
  obtain ⟨k, hk⟩ := hP.open'
  refine ⟨H, _, _, _, _, _, _, k, openStack 2400, hB, hk, Nat.le_refl _, rfl, fun state cl hp hw hmu inst hi ↦ ?_⟩
  obtain ⟨col, hs, hcol⟩ := column_exists 5 #[state]
  obtain ⟨a, m, h1, h2, h3, h4, h5, -, h, -⟩ := open_entry_two (S := openStack 2400) (B := 2400) hF hT (by decide) hs hp hw hmu hi cl (bw := Array.replicate 4096 1) Array.size_replicate
  exact ⟨a, m, h1, h2, by rw [h3]; exact hcol, h4, h5, Nat.succ_pos _, h⟩

#guard_axioms open_entry_two
#guard_axioms open_rows_two

end ProverAsm.Witness.OpenTwo
