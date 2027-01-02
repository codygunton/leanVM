import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakValues
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCallsTwo
import ProverX64V3Clmul.KeccakGkr.Rows.Layer
import ProverAsm.Heavy

/-!
# C9.13 and C9.14: a call of `prove_layer` with two threads

`layer_entry_two`: `LayerEntry` at a state with a pool of two threads, for each layer, each claim with the lengths that the text asks for, any inputs of 1 to 512 steps, and the column and the witness that the
specification makes of them. `layer_rows_two`: on one host this state meets, together with the placed code, the library's contracts and the stack, each premise of the rows C9.13 (`JoinedLayerSkip`) and C9.14
(`LayerTablesAndPass`), which are the same.

The host is the model host with one library as code, and the second thread is in the runtime's state (`Good.lean`). The pool is ready. Nothing uses where the library's code is. The sponge is the empty one and the
proof so far is one zero scalar, in a live block. The state is built: no run is shown to reach it.
-/

namespace ProverAsm.Witness.LayerTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakValues
open ProverX64V3Clmul.Runtime.Witness.Joint (Put blocksAt nexts)
open ProverX64V3Clmul.KeccakGkr.Prove (ProveLayerPre LayerImage scratchBlocks claimBlocks vecBlock ClaimAt ScratchAt)
open ProverX64V3Clmul.KeccakGkr.Rows
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap VecHdr psSize)
open ProverAsm.Model.KeccakGkr.Stage (stageWitness packLog)

/-! ## The places -/

/-- The sizes of the heap blocks: the scratch's table and padding rows, the proof, the claim's point and weights. -/
def sizes : List Nat := [230400, 76800, 64, 144, 38400]

abbrev tA : BitVec 64 := 0x10000520
abbrev pA : BitVec 64 := 0x10038930
abbrev fA : BitVec 64 := 0x1004B540
abbrev qA : BitVec 64 := 0x1004B590
abbrev wA : BitVec 64 := 0x1004B630

theorem blocks_at : blocksAt 0x10000510 sizes = [(tA, 230400), (pA, 76800), (fA, 64), (qA, 144), (wA, 38400)] := by decide

abbrev oA : BitVec 64 := 0x21001000
abbrev sA : BitVec 64 := 0x21002000
abbrev rA : BitVec 64 := 0x21003000
abbrev cA : BitVec 64 := 0x21004000
abbrev xA : BitVec 64 := 0x21005000
abbrev eA : BitVec 64 := 0x21006000
abbrev bA : BitVec 64 := 0x22000000

/-- The words: the transcript and its proof, the scratch's header and its padding rows (zero), the claim with its two buffers, the witness. -/
def words (cl : KeccakClaim) (f : ProverAsm.Model.KeccakGkr.Witness.Buf) : List Put :=
  [lput sA (List.replicate 30 0 ++ [64, fA.toNat, 24, 0, 8, 0]), wput fA 3 (fun _ ↦ 0), lput rA [28800, tA.toNat, 28800, 9600, pA.toNat, 9600],
    lput cA [6, qA.toNat, 6, 1600, wA.toNat, 1600], wput (cA + 48#64) (3 * 1) (limbs [cl.value]), wput (cA + 72#64) (3 * 16) (limbs cl.mu), wput qA (3 * 6) (limbs cl.point),
    wput wA (3 * 1600) (limbs cl.weights), lput xA [1, eA.toNat, 1, 2 ^ 64 - 1, 0, 0, 0, 0, 9, 12, 1], lput eA [320000, bA.toNat, 320000, 0, 1], wput bA 320000 fun k ↦ (f k).toNat,
    wput pA 9600 fun _ ↦ 0]

/-- Their places. -/
def places : List (BitVec 64 × Nat) :=
  [(sA, 288), (fA, 24), (rA, 48), (cA, 48), (cA + 48#64, 24), (cA + 72#64, 384), (qA, 144), (wA, 38400), (xA, 88), (eA, 40), (bA, 2560000), (pA, 76800)]

theorem words_places (cl : KeccakClaim) (f : ProverAsm.Model.KeccakGkr.Witness.Buf) : (words cl f).map (fun e ↦ (e.1, e.2.1)) = places := rfl

/-- The bytes of the witness. -/
def witB (q : BitVec 64) : Prop := InRange xA 88 q ∨ InRange eA 40 q ∨ InRange bA 2560000 q

/-- The heap of the transcript: the proof's block. -/
def heapA : PsHeap := ⟨⟨64, fA⟩, ⟨0, 8⟩, []⟩

theorem heap_blocks : heapA.blocks = [(fA, 64)] := by decide

/-- The regions of the call, the transcript and its block first. -/
def regionsA : List (BitVec 64 × Nat) := [(sA, 288), (fA, 64), (oA, 456), (rA, 48), (cA, 456), (tA, 230400), (pA, 76800), (qA, 144), (wA, 38400)]

theorem regions_apart : regionsA.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  unfold Apart
  decide

/-- The state at the entry, for the layer `n`. -/
def mA (d : DataMem) (n : Nat) : MachineData where
  regs := { rsp := 0x21000008, rdi := .ofBitVec oA, rsi := .ofBitVec sA, rdx := .ofBitVec xA, rcx := .ofBitVec rA, r8 := .ofBitVec (BitVec.ofNat 64 n), r9 := .ofBitVec cA }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

section
variable [Host]

/-- The call's arguments: the steps and the committed column, the claim, the runtime's state. -/
def argsA (C : Label → Nat) (steps : Nat) (col : Array K) (cl : KeccakClaim) (σ : RtState) : LayerArgs :=
  ⟨steps, col, fun _ ↦ 0, σ, XG C, (scW C).lines, witB, cl, (qA, 6), (wA, 1600), (tA, 28800), (pA, 9600), spongeZ, List.replicate 24 0, [], heapA⟩

omit [Host] in
/-- The transcript with one zero scalar in its proof, in a live block. -/
theorem transcript_put {σ : RtState} {d : DataMem} {es : List Put} (hw : Words d es) {s f : BitVec 64} (h1 : lput s (List.replicate 30 0 ++ [64, f.toNat, 24, 0, 8, 0]) ∈ es) (h2 : wput f 3 (fun _ ↦ 0) ∈ es)
    (hl : (f, 64) ∈ σ.live) (hm : Mapped d f 64) (hn : NoWrap f 64) (hd : ProverAsm.Statement.TranscriptTier.Disjoint [(s, 288), (f, 64)]) :
    ProverStateAt σ d s spongeZ (List.replicate 24 0) [] ⟨⟨64, f⟩, ⟨0, 8⟩, []⟩ := by
  have hlen : (List.replicate 30 0 ++ [64, f.toNat, 24, 0, 8, 0] : List Nat).length = 36 := rfl
  have W : ∀ k, 30 ≤ k → k < 36 → ∀ {v : Nat}, ([64, f.toNat, 24, 0, 8, 0] : List Nat)[k - 30]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (s + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk hk' v hv h64 ↦
    lput_word hw h1 k (by rw [hlen]; exact hk') (by rw [List.getElem?_append_right (by simpa using hk), List.length_replicate]; exact hv) h64
  have a : ∀ x y : Nat, s + BitVec.ofNat 64 x + BitVec.ofNat 64 y = s + BitVec.ofNat 64 (x + y) := fun x y ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨List.replicate 240 0, state_zero, fun i hi ↦ ?_⟩, ⟨⟨W 30 (by decide) (by decide) rfl (show 64 < 2 ^ 64 by decide), ?_, ?_, show 24 ≤ 64 by decide⟩, fun b hb ↦ ?_, fun i hi ↦ ?_⟩,
    ⟨W 33 (by decide) (by decide) rfl (show 0 < 2 ^ 64 by decide), ?_, ?_, Nat.le_refl 0⟩, fun b hb ↦ absurd hb List.not_mem_nil, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), hd⟩
  · rw [List.length_replicate] at hi
    have h := hw _ h1 i (show i < 8 * 36 by omega)
    refine h.trans ?_
    rw [List.getElem_replicate]
    show some (UInt8.ofNat ((List.replicate 30 0 ++ [64, f.toNat, 24, 0, 8, 0] : List Nat).getD (i / 8) 0 / 256 ^ (i % 8))) = _
    have : (List.replicate 30 0 ++ [64, f.toNat, 24, 0, 8, 0] : List Nat).getD (i / 8) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate]
      split <;> rfl
    rw [this, Nat.zero_div]
    rfl
  · exact (a 240 8).symm ▸ W 31 (by decide) (by decide) rfl f.isLt
  · exact (a 240 16).symm ▸ W 32 (by decide) (by decide) rfl (by decide)
  · obtain rfl : b = (f, 64) := by simpa [VecHdr.block] using hb
    exact ⟨hl, hm, hn⟩
  · rw [List.length_replicate] at hi
    refine (hw _ h2 i (show i < 8 * 3 by omega)).trans ?_
    rw [List.getElem_replicate]
    show some (UInt8.ofNat (0 / _)) = _
    rw [Nat.zero_div]
    rfl
  · exact (a 264 8).symm ▸ W 34 (by decide) (by decide) rfl (show 8 < 2 ^ 64 by decide)
  · exact (a 264 16).symm ▸ W 35 (by decide) (by decide) rfl (by decide)

variable [End] {G C : Label → Nat} {S B : Nat}

omit [End] in
/-- No word of a thread is one that the program only reads. -/
theorem threads_off (hF : HostFacts G C) (hT : ThreadFacts C) : ∀ i < (XG C).T, ∀ q, TlsByte ⟨(XG C).tbs, C scratchDtpoffLabel, (scW C).lines⟩ i q → ¬ProverAsm.Contract.Prove.EntryImage.FixedByte q := fun i hi q h' ⟨r, hr, hq⟩ ↦ by
  have h3 := (fixed_off hF hr hq).1
  have hi : i < 2 := hi
  have key : ∀ x ∈ warmLocals, InRange (tbE i + addrOf x.1) x.2 q → False := fun x hx h ↦ by
    have := local_block hT hi hx h
    omega
  rcases h' with h | h | ⟨-, x, hx, h⟩
  · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
    rw [cell_eq hT] at h
    exact key _ scratch_mem h
  · exact key _ worker_mem h
  · exact key x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) h

/-- **The entry of `prove_layer` with two threads**, its state named: the call `argsA` at `mA`. The state is good after the blocks `sizes`, the scratch's padding rows are zero, and below the heap the memory is the one that the steps start from. -/
theorem layer_entry_at (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) {inputs : Array KeccakState} (h1 : 1 ≤ inputs.size) (h2 : inputs.size ≤ 512) {col : Array K}
    (hcol : ProverAsm.Model.KeccakGkr.Witness.WrittenBy 5 inputs col) {n : Nat} (hn : n < keccakDepth) {cl : KeccakClaim} (hp : cl.point.length = 6) (hw : cl.weights.length = 1600) (hmu : cl.mu.length = 16) :
    ∃ (σ : RtState) (d : DataMem), LayerEntry (wrt B) S tbP cellW (C scratchDtpoffLabel) (argsA C inputs.size col cl σ) n (mA d n) ∧ Good C σ d (nexts 0x10000510 sizes) ∧
      (∀ k < 9600, ProverAsm.Runtime.WordAt d (pA + BitVec.ofNat 64 (8 * k)) 8 0) ∧ ∀ q : BitVec 64, q.toNat < 0x5000000 → d.get? q = (dT G C esM).get? q := by
  obtain ⟨f, hf⟩ := witness_small h1 h2 col fun _ ↦ 0
  obtain ⟨σ, d, s⟩ := (good_start hF hT).step hF hT sizes (words cl f) (by decide) (by decide) (fun e he ↦ by
      have hm : (e.1, e.2.1) ∈ places := by
        rw [← words_places cl f]
        exact List.mem_map_of_mem (f := fun e : Put ↦ (e.1, e.2.1)) he
      have hr : ∀ r ∈ places, Room (blocksAt 0x10000510 sizes) r := by
        rw [blocks_at]
        unfold Room
        decide
      exact hr _ hm)
    (by
      have h : places.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by unfold Apart; decide
      rw [← words_places cl f, List.pairwise_map] at h
      exact h)
  have g := s.good
  have W : Words d (words cl f) := s.words
  have hst : StackIn (mA d n) S 0x21000008 := ⟨rfl, by omega, by decide⟩
  have live : ∀ b ∈ [(tA, 230400), (pA, 76800), (fA, 64), (qA, 144), (wA, 38400)], b ∈ σ.live := fun b hb ↦ (s.live b).2 (.inl (by rw [blocks_at]; exact hb))
  have mem : ∀ {r : BitVec 64 × Nat}, 0x20000000 ≤ r.1.toNat → r.1.toNat + r.2 ≤ 0x28000000 → Calm' C σ d r := fun h h' ↦ calm_mem hF hT g ⟨h, h'⟩
  have blk : ∀ b ∈ [(tA, 230400), (pA, 76800), (fA, 64), (qA, 144), (wA, 38400)], Calm' C σ d b := fun b hb ↦ s.calm b (by rw [blocks_at]; exact hb)
  have calm : ∀ r ∈ regionsA, Calm' C σ d r := by
    intro r hr
    simp only [regionsA, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem (by decide) (by decide)
    · exact blk _ (by simp)
    · exact mem (by decide) (by decide)
    · exact mem (by decide) (by decide)
    · exact mem (by decide) (by decide)
    · exact blk _ (by simp)
    · exact blk _ (by simp)
    · exact blk _ (by simp)
    · exact blk _ (by simp)
  have off : ∀ r ∈ regionsA, r.1.toNat + r.2 ≤ 0x21000008 - S ∨ 0x21000008 + 8 ≤ r.1.toNat := fun r hr ↦ by
    have h : ∀ r ∈ regionsA, r.1.toNat + r.2 ≤ 0x20F00000 ∨ 0x21000008 + 8 ≤ r.1.toNat := by decide
    have := h r hr
    omega
  have mapped : ∀ r ∈ regionsA, Mapped d r.1 r.2 := fun r hr i hi ↦ g.some' _ (by have := ((calm r hr).2 _ (ProverAsm.Runtime.inRange_add hi)).2.2; omega)
  -- The transcript.
  have hps : ProverStateAt σ d sA spongeZ (List.replicate 24 0) [] heapA := transcript_put W (by simp [words]) (by simp [words]) (live _ (by simp)) (mapped (fA, 64) (by simp [regionsA])) (by unfold NoWrap; decide)
    (by unfold ProverAsm.Statement.TranscriptTier.Disjoint NoWrap Apart; decide)
  let a : LayerArgs := argsA C inputs.size col cl σ
  have hwit : a.witness = ⟨⟨9, 12⟩, [⟨0, 1, f⟩], 1, none⟩ := hf
  have hsets : (sA, psSize) :: heapA.blocks ++ ((oA, 456) :: (rA, 48) :: (cA, 456) :: scratchBlocks (tA, 28800) (pA, 9600) ++ claimBlocks (qA, 6) (wA, 1600)) = regionsA := by rw [heap_blocks]; decide
  have rd : ∀ p, witB p → ∃ r : BitVec 64 × Nat, (0x21005000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∧ InRange r.1 r.2 p := by
    rintro p (h | h | h)
    · exact ⟨(xA, 88), by decide, h⟩
    · exact ⟨(eA, 40), by decide, h⟩
    · exact ⟨(bA, 2560000), by decide, h⟩
  have rdn : ∀ p, witB p → 0x21005000 ≤ p.toNat ∧ p.toNat < 0x28000000 := fun p hp ↦ by
    obtain ⟨r, hr, h⟩ := rd p hp
    have := in_nat h hr.2
    omega
  have rdc : ∀ p, witB p → ¬ σ.own p ∧ ¬ (XG C).Shared (scW C).lines d p := fun p hp ↦ by
    obtain ⟨r, hr, h⟩ := rd p hp
    have := (mem (r := r) (by omega) hr.2).2 p h
    exact ⟨this.1, this.2.1⟩
  have rdo : ∀ r ∈ regionsA, ∀ p, witB p → ¬ InRange r.1 r.2 p := fun r hr p hp h ↦ by
    have h0 : ∀ r ∈ regionsA, r.1.toNat + r.2 ≤ 0x21005000 := by decide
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
  have hscr : ScratchAt d rA (tA, 28800) (pA, 9600) := by
    have H : ∀ k < 6, ∀ {v : Nat}, ([28800, tA.toNat, 28800, 9600, pA.toNat, 9600] : List Nat)[k]? = some v → v < 2 ^ 64 → ProverAsm.Runtime.WordAt d (rA + BitVec.ofNat 64 (8 * k)) 8 v := fun k hk v hv h64 ↦
      lput_word W (l := [28800, tA.toNat, 28800, 9600, pA.toNat, 9600]) (by simp [words]) k hk hv h64
    exact ⟨H 0 (by decide) rfl (by decide), H 1 (by decide) rfl (by decide), H 2 (by decide) rfl (by decide), H 3 (by decide) rfl (by decide), H 4 (by decide) rfl (by decide), H 5 (by decide) rfl (by decide),
      by decide, by decide⟩
  have hn' : n < 12 := hn
  have h8 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hpk : packLog inputs.size = 5 := packLog_small h2
  have hc : ∀ r ∈ (sA, psSize) :: heapA.blocks ++ ((oA, 456) :: (rA, 48) :: (cA, 456) :: scratchBlocks (tA, 28800) (pA, 9600) ++ claimBlocks (qA, 6) (wA, 1600)), Calm' C σ d r := by rw [hsets]; exact calm
  have inr : ∀ r ∈ ((oA, 456) :: (rA, 48) :: (cA, 456) :: scratchBlocks (tA, 28800) (pA, 9600) ++ claimBlocks (qA, 6) (wA, 1600) : List (BitVec 64 × Nat)), r ∈ regionsA := fun r hr ↦
    hsets ▸ List.mem_append_right _ hr
  have hap : ((sA, psSize) :: heapA.blocks ++ ((oA, 456) :: (rA, 48) :: (cA, 456) :: scratchBlocks (tA, 28800) (pA, 9600) ++ claimBlocks (qA, 6) (wA, 1600))).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by rw [hsets]; exact regions_apart
  have hwa : ProverX64V3Clmul.KeccakGkr.Prove.WitnessMAt witB d xA ⟨⟨9, 12⟩, [⟨0, 1, f⟩], 1, none⟩ := witness_put W (by simp [words]) (by simp [words]) (by simp [words]) ⟨by decide, fun _ h ↦ .inl h⟩ ⟨by decide, fun _ h ↦ .inr (.inl h)⟩ ⟨by decide, fun _ h ↦ .inr (.inr h)⟩ (by decide) (by decide)
  have pre : ProveLayerPre (wrt B) S σ (XG C) (scW C).lines witB a.witness cl (qA, 6) (wA, 1600) (tA, 28800) (pA, 9600) spongeZ (List.replicate 24 0) [] heapA (mA d n) := by
    refine ⟨Good.tcall hF hT g hst (by decide) rfl hps (fun r hr ↦ ⟨hc r hr, off r (hsets ▸ hr)⟩) hap, ?_, fun p hp ↦ ⟨(rdc p hp).1, fun h ↦ ?_, fun ⟨r, hr, h⟩ ↦ rdo r (inr r hr) p hp h,
      rdo (sA, 288) (by simp [regionsA]) p hp, fun ⟨r, hr, h⟩ ↦ rdo r (hsets ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hr)) p hp h, (rdc p hp).2, got_byte hF (by have := rdn p hp; omega)⟩, ?_,
      mapped (oA, 456) (by simp [regionsA]), hscr, hclaim, ?_⟩
    · rw [hwit]
      exact hwa
    · have := hst.at h
      have := rdn p hp
      omega
    · rw [hwit]
      show (BitVec.ofNat 64 n).toNat < 12
      rw [h8]
      exact hn'
    · have hb : scratchBlocks (tA, 28800) (pA, 9600) ++ claimBlocks (qA, 6) (wA, 1600) = [(tA, 230400), (pA, 76800), (qA, 144), (wA, 38400)] := by decide
      rw [hb]
      intro b hb
      refine live b ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      tauto
  have hd : ∀ q : BitVec 64, q.toNat < 0x5000000 → d.get? q = (dT G C esM).get? q := fun q hq ↦ s.same' q (fun ho ↦ by have := own_at ho; omega) fun ha ↦ by unfold Area at ha; omega
  refine ⟨σ, d, ⟨pre, Good.imageOff hF g hst hc, (loaded hF).link, fun l hl ↦ ?_, threads_off hF hT, ⟨rfl, hn⟩, ⟨inputs, rfl, by show ProverAsm.Model.KeccakGkr.Witness.WrittenBy (packLog inputs.size) _ _; rw [hpk]; exact hcol⟩, ?_, hw,
    ⟨fun p hp ↦ g.some' p (by have := rdn p hp; omega), by show NoWrap xA 88; unfold NoWrap; decide, fun i hi ↦ .inl (ProverAsm.Runtime.inRange_add hi)⟩, by show (List.replicate 24 (0 : UInt8)).length < _; rw [List.length_replicate]; decide, rfl, ?_,
    g.there.ready, ?_, ⟨tb_eq.symm, rfl, rfl⟩, (loaded hF).loader.scratch, hF.cxa, (by decide : oA.toNat % 8 = 0)⟩, g, fun k hk ↦ put_word (f := fun _ ↦ 0) W (by simp [words]) hk (by decide) rfl, hd⟩
  · have hw := (index_at hF data_mle hl).2.2
    have e := part_at hF (tls_label hl) (o := 8) (n := 8) (by decide)
    refine hw.of_agree fun i hi ↦ hd _ ?_
    have h2 : (addrOf l + 8#64).toNat = ProverAsm.Witness.ImageWindows.idxAddr ProverAsm.Witness.ImageWindows.proveLabels l + 8 := e.1
    have := e.2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h2]
    omega
  · show cl.point.length = packLog inputs.size + 1
    rw [hp, hpk]
  · show 28800 = 7200 * 2 ^ (packLog inputs.size - 3) ∧ 9600 = 9600 ∧ tA.toNat % 8 = 0
    rw [hpk]
    decide
  · exact (ProverX64V3Clmul.Mle.FillTab.mleDisp_it ..).trans (by rw [show (scW C).tbs 0 = tbE 0 from rfl, tb_eq])

/-- **The entry of `prove_layer` with two threads**, for each layer `n` and each claim `cl` of the right lengths; the state is good, and below the heap it is the one that the steps start from. -/
theorem layer_entry_good (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) {inputs : Array KeccakState} (h1 : 1 ≤ inputs.size) (h2 : inputs.size ≤ 512) {col : Array K}
    (hcol : ProverAsm.Model.KeccakGkr.Witness.WrittenBy 5 inputs col) {n : Nat} (hn : n < keccakDepth) {cl : KeccakClaim} (hp : cl.point.length = 6) (hw : cl.weights.length = 1600) (hmu : cl.mu.length = 16) :
    ∃ (a : LayerArgs) (m : MachineData), a.X.T = 2 ∧ a.steps = inputs.size ∧ a.col = col ∧ a.claim = cl ∧ LayerEntry (wrt B) S tbP cellW (C scratchDtpoffLabel) a n m ∧
      (a.X = XG C ∧ a.lines = (scW C).lines) ∧ (∃ h, Good C a.σ m.dmem h) ∧ ∀ q : BitVec 64, q.toNat < 0x5000000 → m.dmem.get? q = (dT G C esM).get? q := by
  obtain ⟨σ, d, h, g, -, hq⟩ := layer_entry_at (B := B) hF hT hS h1 h2 hcol hn hp hw hmu
  exact ⟨_, _, rfl, rfl, rfl, rfl, h, ⟨rfl, rfl⟩, ⟨_, g⟩, hq⟩

/-- **The entry of `prove_layer` with two threads**, for each layer `n` and each claim `cl` of the right lengths. -/
theorem layer_entry_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0x100000) {inputs : Array KeccakState} (h1 : 1 ≤ inputs.size) (h2 : inputs.size ≤ 512) {col : Array K}
    (hcol : ProverAsm.Model.KeccakGkr.Witness.WrittenBy 5 inputs col) {n : Nat} (hn : n < keccakDepth) {cl : KeccakClaim} (hp : cl.point.length = 6) (hw : cl.weights.length = 1600) (hmu : cl.mu.length = 16) :
    ∃ (a : LayerArgs) (m : MachineData), a.X.T = 2 ∧ a.steps = inputs.size ∧ a.col = col ∧ a.claim = cl ∧ LayerEntry (wrt B) S tbP cellW (C scratchDtpoffLabel) a n m := by
  obtain ⟨a, m, e1, e2, e3, e4, h, -⟩ := layer_entry_good hF hT hS h1 h2 hcol hn hp hw hmu
  exact ⟨a, m, e1, e2, e3, e4, h⟩

end

/-! ## On the host -/

open ProverAsm.Witness.BusCallsTwo

/-- **The premises of C9.13 and C9.14 hold together, with two threads**: on one host the placed code of all the prover's functions, the library's contracts (`BusCalls`) and the code of `prove_layer`; and, for each layer and each claim of
the right lengths, a call with enough stack whose pool is ready with two threads. For C9.14 there is a round over the table, the fifth, below the length of the claim's point. -/
theorem layer_rows_two : ∃ (_ : Host) (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat), ProverAsm.Contract.Bus.Rows.BusCalls rt S0 Sw tb cell off ∧ Placed layerCode k ∧ layerStack S0 ≤ S ∧ rt.budget = S0 ∧
    ∀ n < keccakDepth, ∀ cl : KeccakClaim, cl.point.length = 6 → cl.weights.length = 1600 → cl.mu.length = 16 →
      ∃ (a : LayerArgs) (m : MachineData), a.X.T = 2 ∧ a.steps = 1 ∧ a.claim = cl ∧ 4 < a.claim.point.length ∧ LayerEntry rt S tb cell off a n m := by
  obtain ⟨H, hF, hT, hB, hP, -⟩ := host_two
  let _ := H
  obtain ⟨_⟩ := end_exists
  obtain ⟨k, hk⟩ := hP.layer
  obtain ⟨col, -, hcol⟩ := column_exists 5 #[(default : KeccakState)]
  refine ⟨H, _, _, _, _, _, _, k, layerStack 2400, hB, hk, Nat.le_refl _, rfl, fun n hn cl hp hw hmu ↦ ?_⟩
  obtain ⟨a, m, h1, h2, -, h3, h⟩ := layer_entry_two (S := layerStack 2400) (B := 2400) hF hT (by decide) (inputs := #[default]) (Nat.le_refl 1) (by decide) hcol hn hp hw hmu
  exact ⟨a, m, h1, h2, h3, by rw [h3, hp]; decide, h⟩

/-- There is such a claim. -/
theorem claim_exists : ∃ cl : KeccakClaim, cl.point.length = 6 ∧ cl.weights.length = 1600 ∧ cl.mu.length = 16 :=
  ⟨⟨0, List.replicate 16 1, List.replicate 6 1, List.replicate 1600 1⟩, List.length_replicate, List.length_replicate, List.length_replicate⟩

#guard_axioms layer_entry_two
#guard_axioms layer_rows_two
#guard_axioms claim_exists

end ProverAsm.Witness.LayerTwo
