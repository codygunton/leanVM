import ProverX64V3Clmul.Runtime.Witness.Joint.States.CommitValues
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusBytes
import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenData
import ProverX64V3Clmul.Runtime.Witness.Joint.Grown
import ProverX64V3Clmul.Runtime.Witness.Joint.WarmState
import ProverAsm.Model.Orch.Model
import ProverAsm.Heavy

/-!
# The bytes of `prove_execution`'s state at the end of the commitment

For the values of `CommitValues.lean`: the heap blocks (`ownC`) that the model library hands out after those of an earlier call, and the bytes `esC` of the call's frame, of the caller's `Program` and of the blocks.
The frame's words are numbers (`fw`); the other bytes are functions of the values, and no proof evaluates them. `argsC`: they are arguments of a state of `Grown.lean`.
-/

namespace ProverAsm.Witness.CommitTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput
open ProverAsm.Witness.BusEntry (hdr length_hdr)
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LayoutBuild (length_ws)
open ProverAsm.Witness.LayoutHeap (Blk toB layoutH layoutW layoutN layout_chain layoutW_length Chain)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

set_option maxRecDepth 100000

/-! ## The heap blocks -/

/-- The bump value after the earlier call. -/
abbrev hp0 : Nat := 0x10100750

/-- The `Layout`'s blocks. -/
def layB : List Blk := layoutH hp0 L1

abbrev aQ : BitVec 64 := 0x1010e2e0
abbrev aEv : BitVec 64 := 0x101722f0
abbrev aTb : BitVec 64 := 0x10172510
abbrev aNodes : BitVec 64 := 0x10182d20
abbrev aCw : BitVec 64 := 0x101a2d10
abbrev aZ : BitVec 64 := 0x10282d20
abbrev aProof : BitVec 64 := 0x10282eb0
abbrev aV0 : BitVec 64 := 0x10282fc0
abbrev aV1 : BitVec 64 := 0x10283330
/-- The buffer of virtual column `i`: the 36 output columns, then the 27 input columns. -/
def colP (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x102835d0 + 0x40010 * i)

/-- The blocks of the stack and the commitment, and the proof's. -/
def takenB : List (BitVec 64 × Nat) := [(aQ, 409600), (aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 917504), (aZ, 384), (aProof, 248)]

/-- The blocks of the two `Vec`s of virtual columns, in the order of their drop. -/
def colsB : List (BitVec 64 × Nat) := (List.range 36).map (fun i ↦ (colP i, 0x40000)) ++ (aV0, 864) :: ((List.range 27).map (fun i ↦ (colP (36 + i), 0x40000)) ++ [(aV1, 648)])

/-- The sizes, in the order of the allocations. -/
def sizesC : List Nat := layB.map (·.2.1) ++ (takenB.map (·.2) ++ 864 :: 648 :: List.replicate 63 0x40000)

/-- **The held blocks.** -/
def ownC : List (BitVec 64 × Nat) := layB.map toB ++ (takenB ++ (aV0, 864) :: (aV1, 648) :: (List.range 63).map fun i ↦ (colP i, 0x40000))

theorem chain_at : blocksAt hp0 (layB.map (·.2.1)) = layB.map toB ∧ nexts hp0 (layB.map (·.2.1)) = layoutN hp0 L1 ∧ ∀ n ∈ layB.map (·.2.1), 0 < n := WarmState.blocksAt_chain (layout_chain L1 hp0)

/-- The bump value after the `Layout`'s blocks. -/
theorem layN : layoutN hp0 L1 = 0x1010e2d0 := by decide +kernel

theorem blocksAt_append : ∀ (l l' : List Nat) (h : Nat), blocksAt h (l ++ l') = blocksAt h l ++ blocksAt (nexts h l) l' ∧ nexts h (l ++ l') = nexts (nexts h l) l'
  | [], _, _ => ⟨rfl, rfl⟩
  | n :: l, l', h => by
    obtain ⟨h1, h2⟩ := blocksAt_append l l' (ProverAsm.Runtime.LibcWitness.bumpNext h n)
    exact ⟨congrArg ((BitVec.ofNat 64 (h + 16), n) :: ·) h1, h2⟩

/-- The blocks after the `Layout`'s. -/
theorem rest_eq : blocksAt 0x1010e2d0 (takenB.map (·.2) ++ 864 :: 648 :: List.replicate 63 0x40000) = takenB ++ (aV0, 864) :: (aV1, 648) :: (List.range 63).map (fun i ↦ (colP i, 0x40000)) ∧
    nexts 0x1010e2d0 (takenB.map (·.2) ++ 864 :: 648 :: List.replicate 63 0x40000) ≤ 0x12000000 ∧ ∀ n ∈ takenB.map (·.2) ++ 864 :: 648 :: List.replicate 63 0x40000, 0 < n := by decide +kernel

theorem own_eq : blocksAt hp0 sizesC = ownC := by
  unfold sizesC ownC
  rw [(blocksAt_append _ _ _).1, chain_at.1, chain_at.2.1, layN, rest_eq.1]

/-- Where the `Layout`'s blocks are. -/
theorem layB_at {b : Blk} (hb : b ∈ layB) : 0x10100760 ≤ b.1 ∧ b.1 + b.2.1 ≤ 0x1010e2d0 ∧ b.2.1 = 8 * b.2.2.length := by
  have := (layout_chain L1 hp0).at b hb
  rw [layN] at this
  omega

/-! ## The bytes -/

/-- Word `o` of the frame. -/
def fA (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x3FE490 + o)

/-- Limb `k` of the public input. -/
abbrev piW (k : Nat) : Nat := (ProverAsm.Statement.publicInputWords sInput.input).getD k 0

/-- The shape of the Keccak table. -/
abbrev shK : ProverAsm.Model.Orch.Shape := ProverAsm.Model.Orch.shape 0

/-- **The frame's words** that are numbers and that no code changes up to the opening: the program, the public input, the bound of a size, the openings' `Vec`, the result, the stack's `Vec`, those of the virtual columns, the shape,
the commitment, the saved registers. -/
def fw : List (Nat × Nat) := [
  (224, 0x100000), (128, piW 3), (912, piW 0), (1336, piW 1), (904, piW 4), (920, 2 ^ 63 - 8),
  (1224, 0), (1232, 8), (1240, 0), (1816, 0x102000),
  (1824, 51200), (1832, aQ.toNat), (1840, 51200), (1848, 36), (1856, aV0.toNat), (1864, 36), (1872, 27), (1880, aV1.toNat), (1888, 27),
  (2112, shK.nLog), (2120, shK.depth), (2128, 0),
  (2192, 0), (2200, 11), (2208, 56), (2216, 1), (2224, 1), (2232, 11), (2240, 114688), (2248, aCw.toNat), (2256, 114688),
  (2264, 66), (2272, aEv.toNat), (2280, 66), (2288, 11), (2296, aTb.toNat), (2304, 11), (2312, 4095), (2320, aNodes.toNat), (2328, 4095), (2336, 0), (2344, 2048), (2352, 56),
  (2360, 16), (2368, aZ.toNat), (2376, 16), (2384, 0), (2416, 16), (2424, 1),
  (2888, 0), (2896, 0), (2904, 0), (2912, 0), (2920, 0), (2928, 0)]

/-- The 240 bytes of a sponge with no challenge waiting. -/
def spB (sp : Sponge) : List UInt8 :=
  ProverAsm.Statement.Transcript.groundBytes none (List.replicate 24 0) ++ ProverAsm.Statement.Transcript.lanesBytes (duplexInput sp) ++ KeccakHash.wordBytes sp.pending.length.toUInt64

/-- Column `c` of the witness. -/
def colL (W : Witness) (c : Nat) : List K := (W.cols.toList.map Array.toList).getD c []

/-- The committed word, and the codeword. -/
@[irreducible] def wordQ (q : List K) : Word := committedWord 16 1 q
@[irreducible] def cwQ (q : List K) : List K := List.ofFn (n := 2 ^ 11 * 56) fun i ↦ codewordAt 11 1 (laneMsg q 50 56 1024) (i.val / 56) (i.val % 56)

/-- The array of a `Vec` of `n` virtual columns, from column `c` in buffer `k` on. -/
def vecsB (W : Witness) (n c k : Nat) : List UInt8 := chunks n fun i ↦ hdr 0x8000 (colP (k + i)) (colL W (c + i)).length

/-- The caller's `Program`, as far as it is read: its stacked bytecode. -/
def progE (W : Witness) : List Ent := [(0x100088#64, 16, [0x101000, 32].flatMap w), (0x101000#64, 256, W.layout.bytecode.flatMap K.toBytes)]

/-- The blocks' bytes. -/
def heapE (W : Witness) (z : List E × E) (ps : ProverState) (q : List K) : List Ent :=
  layB.map (fun b ↦ (BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w)) ++ ([
    (aQ, 409600, q.flatMap K.toBytes), (aEv, 528, (nttEvals 11).flatMap K.toBytes), (aTb, 67584, (nttTables 11).flatMap K.toBytes), (aNodes, 131040, (cutNodes 11 0 (wordQ q)).flatMap KeccakHash.digestBytes),
    (aCw, 917504, (cwQ q).flatMap K.toBytes), (aZ, 384, z.1.flatMap E.toBytes), (aProof, 248, ps.proof), (aV0, 864, vecsB W 36 116 0), (aV1, 648, vecsB W 27 152 36)] ++
    (List.range 63).map fun i ↦ (colP i, 0x40000, pad 0x40000 ((colL W (116 + i)).flatMap K.toBytes)))

/-- **The transcript's words**: the sponge `sp`, and the proof's `Vec` at `p`, of `n` bytes, with the capacity `cap`. -/
def trE (sp : Sponge) (cap : Nat) (p : BitVec 64) (n : Nat) : List Ent := [(fA 960, 240, spB sp), (fA 1200, 8, w cap), (fA 1208, 8, w p.toNat), (fA 1216, 8, w n)]

/-- **The bytes that no code changes up to the opening.** -/
def fixE (W : Witness) (z : List E × E) (ps : ProverState) (q : List K) : List Ent :=
  fw.map (fun p ↦ (fA p.1, 8, w p.2)) ++ ([(fA 1896, 208, (layoutW hp0 L1).flatMap w), (fA 2392, 24, z.2.toBytes)] ++ heapE W z ps q)

/-- **All bytes.** -/
def esC (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) : List Ent := progE W ++ (trE sp 248 aProof 248 ++ fixE W z ps q)

/-- The transcript's places. -/
def trR : List (BitVec 64 × Nat) := [(fA 960, 240), (fA 1200, 8), (fA 1208, 8), (fA 1216, 8)]

/-- Their places. -/
def regsC : List (BitVec 64 × Nat) :=
  [(0x100088#64, 16), (0x101000#64, 256)] ++ (trR ++ (fw.map (fun p ↦ (fA p.1, 8)) ++ ([(fA 1896, 208), (fA 2392, 24)] ++ (layB.map toB ++ (takenB ++ (aV0, 864) :: (aV1, 648) :: (List.range 63).map fun i ↦ (colP i, 0x40000))))))

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K}

theorem regs_eq : (esC W z ps sp q).map (fun e ↦ (e.1, e.2.1)) = regsC := by
  unfold esC fixE trE regsC trR progE heapE
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

/-- The places off the `Layout`'s blocks: those before them, and those after. -/
def regsL : List (BitVec 64 × Nat) := [(0x100088#64, 16), (0x101000#64, 256)] ++ (trR ++ (fw.map (fun p ↦ (fA p.1, 8)) ++ [(fA 1896, 208), (fA 2392, 24)]))
def regsR : List (BitVec 64 × Nat) := takenB ++ (aV0, 864) :: (aV1, 648) :: (List.range 63).map fun i ↦ (colP i, 0x40000)

theorem regs_split : regsC = regsL ++ (layB.map toB ++ regsR) := by unfold regsC regsL regsR; simp only [List.append_assoc]

theorem regsL_ok : LayOk regsL ∧ ∀ r ∈ regsL, 0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x400000 ∧ (r.1.toNat < 0x102000 ∧ r.1.toNat + r.2 ≤ 0x102000 ∨ 0x3FE490 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008) := by decide +kernel

theorem regsR_ok : LayOk regsR ∧ ∀ r ∈ regsR, 0x1010e2d0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x12000000 := by decide +kernel

theorem toB_at {r : BitVec 64 × Nat} (hr : r ∈ layB.map toB) : 0x10100760 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x1010e2d0 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  have := layB_at hb
  show 0x10100760 ≤ (BitVec.ofNat 64 b.1).toNat ∧ (BitVec.ofNat 64 b.1).toNat + b.2.1 ≤ _
  rw [BitVec.toNat_ofNat]
  omega

theorem lay_append {l l' : List (BitVec 64 × Nat)} {m : Nat} (h : LayOk l) (h' : LayOk l') (h1 : ∀ r ∈ l, r.1.toNat + r.2 ≤ m) (h2 : ∀ r ∈ l', m ≤ r.1.toNat) : LayOk (l ++ l') :=
  ⟨fun r hr ↦ (List.mem_append.1 hr).elim (h.1 r) (h'.1 r), List.pairwise_append.2 ⟨h.2, h'.2, fun a ha b hb ↦ Or.inl (Nat.le_trans (h1 a ha) (h2 b hb))⟩⟩

theorem layB_apart : LayOk (layB.map toB) := by
  refine ⟨fun r hr ↦ by have := toB_at hr; omega, ?_⟩
  refine List.pairwise_map.2 ((layout_chain L1 hp0).apart.imp_of_mem fun {a b} ha hb h ↦ ?_)
  have h1 := layB_at ha
  have h2 := layB_at hb
  show (BitVec.ofNat 64 a.1).toNat + a.2.1 ≤ (BitVec.ofNat 64 b.1).toNat ∨ _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem own_lay : LayOk ownC := lay_append (m := 0x1010e2d0) layB_apart regsR_ok.1 (fun _ h ↦ (toB_at h).2) fun r h ↦ (regsR_ok.2 r h).1

theorem own_at {r : BitVec 64 × Nat} (hr : r ∈ ownC) : 0x10100760 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x12000000 := by
  rcases List.mem_append.1 hr with h | h
  · have := toB_at h; omega
  · have := regsR_ok.2 r h; omega

theorem regs_lay : LayOk regsC := by
  rw [regs_split]
  exact lay_append (m := 0x400000) regsL_ok.1 own_lay (fun r h ↦ (regsL_ok.2 r h).2.1) fun r h ↦ Nat.le_trans (by decide) (own_at h).1

theorem regs_place : ∀ r ∈ regsC, (0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x400000) ∨ r ∈ ownC := fun r hr ↦ by
  rw [regs_split] at hr
  exact (List.mem_append.1 hr).imp (fun h ↦ ⟨(regsL_ok.2 r h).1, (regsL_ok.2 r h).2.1⟩) id

theorem sizes_ok : (∀ n ∈ sizesC, 0 < n) ∧ nexts hp0 sizesC ≤ 0x1fffff00 := by
  unfold sizesC
  refine ⟨fun n hn ↦ (List.mem_append.1 hn).elim (chain_at.2.2 n) (rest_eq.2.2 n), ?_⟩
  rw [(blocksAt_append _ _ _).2, chain_at.2.1, layN]
  exact Nat.le_trans rest_eq.2.1 (by decide)

/-! ## The lengths -/

theorem length_es (l : List E) : (l.flatMap E.toBytes).length = 24 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, ProverX64V3Clmul.Shim.ProveJoin.BusInputs.length_E, List.length_cons]; omega

theorem nodes_len (q : List K) : (cutNodes 11 0 (wordQ q)).length = 4095 := by
  simp only [cutNodes, List.length_flatMap, List.length_map, List.length_range]
  decide +kernel

theorem cw_len (q : List K) : (cwQ q).length = 114688 := by
  unfold cwQ
  exact List.length_ofFn

theorem evals_len : (nttEvals 11).length = 66 := by
  rw [ProverAsm.Commit.X64.RunLayers.Oct.length_nttEvals]
  decide +kernel

theorem spB_state (hp : sp.pending.length ≤ rateScalars) (hg : sp.ground = none) : ProverAsm.Statement.Transcript.StateBytes (spB sp) sp :=
  ⟨hp, List.replicate 24 0, List.length_replicate, by rw [hg]; rfl⟩

theorem colL_le (h : Honest W) (c : Nat) : (colL W c).length ≤ 2 ^ 15 := col_getD h.colsL.2 c

theorem es_len (V : Vals W z ps sp q) : ∀ e ∈ esC W z ps sp q, e.2.2.length = e.2.1 := by
  intro e he
  simp only [esC, trE, fixE, progE, heapE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
  rcases he with (rfl | rfl) | (rfl | rfl | rfl | rfl) | ⟨p, -, rfl⟩ | (rfl | rfl) | ⟨b, hb, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, -, rfl⟩
  · exact length_ws _
  · exact (length_ks _).trans (by rw [V.honest.code_length])
  · exact NativeProver.Transcript.length_stateBytes (spB_state V.holds.bound V.ground)
  · exact NativeRustc.length_wordBytes _
  · exact NativeRustc.length_wordBytes _
  · exact NativeRustc.length_wordBytes _
  · exact NativeRustc.length_wordBytes _
  · exact (length_ws _).trans (by rw [layoutW_length])
  · rfl
  · exact (length_ws _).trans ((layout_chain L1 hp0).at b hb).2.2.symm
  · exact (length_ks _).trans (by rw [V.len])
  · exact (length_ks _).trans (by rw [evals_len])
  · exact (length_ks _).trans (by rw [ProverAsm.Contract.Commit.length_nttTables])
  · exact (ProverAsm.Commit.X64.Finish.length_flatMap_digest _).trans (by rw [nodes_len])
  · exact (length_ks _).trans (by rw [cw_len])
  · exact (length_es _).trans (by rw [V.point])
  · exact V.proof
  · exact chunks_len (s := 24) _ fun _ _ ↦ length_hdr _ _ _
  · exact chunks_len (s := 24) _ fun _ _ ↦ length_hdr _ _ _
  · exact pad_len (by rw [length_ks]; have := colL_le V.honest (116 + i); omega)

/-- **The bytes are the arguments of a call** of `Grown.lean`. -/
theorem argsC (V : Vals W z ps sp q) : Grown.Args sizesC (esC W z ps sp q) where
  pos := sizes_ok.1
  room := sizes_ok.2
  len := es_len V
  lay := by rw [regs_eq]; exact regs_lay
  place e he := by
    have hr : (e.1, e.2.1) ∈ regsC := by rw [← regs_eq (W := W) (z := z) (ps := ps) (sp := sp) (q := q)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
    rw [show blocksAt 0x10100750 sizesC = ownC from own_eq]
    exact (regs_place _ hr).imp id fun h ↦ ⟨_, h, rfl, Nat.le_refl _⟩

end

#guard_axioms argsC

end ProverAsm.Witness.CommitTwo
