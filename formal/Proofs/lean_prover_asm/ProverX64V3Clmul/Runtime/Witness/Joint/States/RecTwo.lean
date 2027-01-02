module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.Heap
public import ProverAsm.Commit.X64.Rows.L0Handoff
public import ProverAsm.Witness.WhirPre
import ProverAsm.Model.Whir.StackOpen.Build
import ProverAsm.Model.Whir.StackOpen.Table
import ProverAsm.Model.Whir.StackOpen.Weight
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy
import ProverAsm.Whir.Rec.OpenFirst.Packet

/-!
# A state at the entry of the recursive prover, with two threads

`rec_entry_two`: `RecEntry` holds at a state with a ready pool of two threads, whose blocks the model library gave out (`Heap.lean`), and with it what the proof of the function asks besides: the plan that the commitment
was made with (`L0RowsBacking`), and the sizes of the basis (`RecShape`).

- The stack is one lane of `2 ^ 10` words, for `μ = 16` and the rate `1 / 2`: the smallest that the ladder has. It has three levels, so there is a first level, a later one with a level after it, and a last one.
- The words of the stack, the transcript's 56 bytes, the out-of-domain claim, the point, the map of the ring claim and the target are any (`In`). The basis is the one that `initial_basis` builds for the out-of-domain claim and
  one ring claim with ten coordinates.
- The codeword is kept whole (tag `0`), as `commit_keeping` keeps one of this size.

The state is built, not reached by a run. The claims are any, so nothing says that they are true of the stack.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Model.Whir.StackOpen
open ProverAsm.Witness.Commit (Ent w usizeAt_of sponge spongeBytes spongeBytes_state length_spongeBytes noWrap_of LayOk)
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)
open ProverAsm.Witness.WhirPre (levels ladder_eq nttEvals_len length_flatMap_E length_flatMap_digest length_flatMap_const length_lookup length_nibble)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The values -/

/-- **The call's values.** -/
structure In where
  stack : List K
  z : List E
  v : E
  point : List E
  weights : Array E
  scale : E
  target : E
  proof : List UInt8
  stack_len : stack.length = 1024
  z_len : z.length = 16
  point_len : point.length = 10
  proof_len : proof.length = 56

/-- The layout: `q_keccak` has ten variables and is at the stack's start. -/
def layoutR : Verifier.Layout :=
  { logMemory := 0, logBytecode := 0, bytecode := [], push := [], pull := [], count := [],
    placements := [none, none, none, none, none, some ⟨10, 0⟩], stackLog := 16, stackLanes := 1, tableLogHeights := [] }

variable (x : In)

/-- The claim besides the ring's: the out-of-domain one. -/
def In.rest : List ClaimDesc := [.ood x.z x.v]

def In.ring : RingWeight := ⟨x.weights, x.point⟩

/-- **The basis.** -/
def In.basis : InitialBasis := initialBasis x.stack.toArray 16 10 [⟨0, x.z, x.v⟩] [x.scale] 0 [x.ring]

/-- The low factors of the claim. -/
def In.factors : List Factor := (pointFactors x.z 0 16).take 10

/-- Their table, and the ring's two. -/
@[irreducible] def In.low : Array E := table x.factors
@[irreducible] def In.fold : Array E := table ((pointFactors x.point 0 16).take 10)
@[irreducible] def In.high : Array E := table (((pointFactors x.point 0 16).drop 10).take 0)

/-- The weight table. -/
@[irreducible] def In.weight : Array E := Array.ofFn (n := 2 ^ 16) fun i ↦ x.basis.weight (i.val % 2 ^ 6) (i.val / 2 ^ 6)

/-- The committed word. -/
def In.word : Word := committedWord 16 1 x.stack

/-- The codeword. -/
@[irreducible] def In.codeword : List K := List.ofFn (n := 2 ^ 11 * 8) fun i ↦ codewordAt 11 1 (laneMsg x.stack 1 8 1024) (i.val / 8) (i.val % 8)

/-! ## The blocks -/

abbrev hStack : BitVec 64 := 0x10000520
abbrev hEv : BitVec 64 := 0x10002530
abbrev hTb : BitVec 64 := 0x10002750
abbrev hNodes : BitVec 64 := 0x10012f60
abbrev hCode : BitVec 64 := 0x10032f50
abbrev hA : BitVec 64 := 0x10052f60
abbrev hGamma : BitVec 64 := 0x1009b570
abbrev hRanges : BitVec 64 := 0x1009b5a0
abbrev hPatterns : BitVec 64 := 0x1009b5c0
abbrev hFactors : BitVec 64 := 0x1009b650
abbrev hClaims : BitVec 64 := 0x1009b7a0
abbrev hLow : BitVec 64 := 0x1009b800
abbrev hPacked : BitVec 64 := 0x100a1840
abbrev hActive : BitVec 64 := 0x100a7850
abbrev hRings : BitVec 64 := 0x100a7870
abbrev hLook : BitVec 64 := 0x100a7900
abbrev hNibble : BitVec 64 := 0x10169d10
abbrev hHigh : BitVec 64 := 0x10199d20
abbrev hPoint : BitVec 64 := 0x10199d50
abbrev hRepeats : BitVec 64 := 0x10199e50
abbrev hProof : BitVec 64 := 0x10199e70

/-- The blocks' sizes, in the order of the allocations. The blocks of 40 and of 24 bytes are of none of the call's objects: they put the two packed tables at multiples of 64. -/
def sizes : List Nat := [8192, 528, 67584, 131040, 131072, 296448, 24, 16, 120, 320, 8, 40, 24576, 24, 24576, 1, 120, 795648, 196608, 24, 240, 1, 64]

/-- The stack's blocks and the commitment's. -/
def taken : List (BitVec 64 × Nat) := [(hStack, 8192), (hEv, 528), (hTb, 67584), (hNodes, 131040), (hCode, 131072)]

/-- The basis's. -/
def ofBasis : List (BitVec 64 × Nat) := [(hA, 296448), (hGamma, 24), (hRanges, 16), (hPatterns, 120), (hFactors, 320), (hClaims, 8), (hLow, 24576), (hPacked, 24576), (hActive, 1), (hRings, 120),
  (hLook, 795648), (hNibble, 196608), (hHigh, 24), (hPoint, 240), (hRepeats, 1)]

/-- All blocks. -/
def blocks : List (BitVec 64 × Nat) := blocksAt bump0 sizes

/-! ## The memory -/

abbrev aPs : BitVec 64 := 0x20060000
abbrev aStackVec : BitVec 64 := 0x20070000
abbrev aData : BitVec 64 := 0x20080000
abbrev aConfig : BitVec 64 := 0x20090000
abbrev aRates : BitVec 64 := 0x20091000
abbrev aFolds : BitVec 64 := 0x20092000
abbrev aQueries : BitVec 64 := 0x20093000
abbrev aBasis : BitVec 64 := 0x200B0000
abbrev aTarget : BitVec 64 := 0x200B1000
/-- The stack pointer at the entry. -/
abbrev rspR : BitVec 64 := 0x21300008

/-- The words of a `Vec`: the capacity, the buffer, the length. -/
def vecW (a : BitVec 64) (cap : Nat) (p : BitVec 64) (len : Nat) : List (BitVec 64 × Nat) := [(a, cap), (off a 8, p.toNat), (off a 16, len)]

/-- The words. -/
def wsR : List (BitVec 64 × Nat) :=
  -- The `ProverState` after its sponge.
  vecW (off aPs 240) 64 hProof 56 ++ vecW (off aPs 264) 0 8 0 ++
  vecW aStackVec 1024 hStack 1024 ++
  -- The `ProverData`.
  [(aData, 0), (off aData 8, 11), (off aData 16, 8), (off aData 24, 1), (off aData 32, 1), (off aData 40, 14)] ++ vecW (off aData 48) 16384 hCode 16384 ++ vecW (off aData 72) 66 hEv 66 ++
  vecW (off aData 96) 11 hTb 11 ++ vecW (off aData 120) 4095 hNodes 4095 ++ [(off aData 144, 0), (off aData 152, 2048), (off aData 160, 8)] ++
  -- The `WhirConfig` and its buffers.
  vecW aConfig 3 aRates 3 ++ vecW (off aConfig 24) 3 aFolds 3 ++ [(off aConfig 48, aQueries.toNat), (off aConfig 56, 3),
  (off aRates (8 * 0), 1), (off aRates (8 * 1), 4), (off aRates (8 * 2), 7), (off aFolds (8 * 0), 6), (off aFolds (8 * 1), 4), (off aFolds (8 * 2), 4),
  (off aQueries (8 * 0), 223), (off aQueries (8 * 1), 56), (off aQueries (8 * 2), 30)] ++
  -- The basis.
  vecW aBasis 12352 hA 12352 ++ vecW (off aBasis 24) 1 hGamma 1 ++ vecW (off aBasis 48) 1 hRanges 1 ++ vecW (off aBasis 72) 1 hPatterns 1 ++ vecW (off aBasis 96) 1 hRings 1 ++
  vecW (off aBasis 120) 1 hRepeats 1 ++ [(off aBasis 144, 10), (off aBasis 152, 10), (hRanges, 0), (off hRanges 8, 1), (hClaims, 0)] ++
  -- Its `Pattern`.
  vecW hPatterns 10 hFactors 10 ++ vecW (off hPatterns 24) 1 hClaims 1 ++ vecW (off hPatterns 48) 128 hLow 128 ++ vecW (off hPatterns 72) 128 hPacked 128 ++ vecW (off hPatterns 96) 1 hActive 1 ++
  -- Its `Ring`.
  vecW hRings 128 hLook 128 ++ vecW (off hRings 24) 3072 hNibble 3072 ++ [(off hRings 48, 128)] ++ vecW (off hRings 56) 1 hHigh 1 ++ vecW (off hRings 80) 10 hPoint 10 ++ [(off hRings 104, 0), (off hRings 112, 1)] ++
  -- The argument on the stack.
  [(off rspR 8, aPs.toNat)]

/-- The other objects. -/
def osR : List Ent := [
  (aPs, 240, spongeBytes), (aTarget, 24, x.target.toBytes), (hStack, 8192, x.stack.flatMap K.toBytes), (hEv, 528, (nttEvals 11).flatMap K.toBytes), (hTb, 67584, (nttTables 11).flatMap K.toBytes),
  (hNodes, 131040, (cutNodes 11 (cutOf 11) x.word).flatMap KeccakHash.digestBytes), (hCode, 131072, x.codeword.flatMap K.toBytes), (hA, 296448, x.basis.a.toList.flatMap E.toBytes), (hGamma, 24, [(1 : E)].flatMap E.toBytes),
  (hLow, 24576, planar8 x.low), (hPacked, 24576, pairs8 x.low), (hActive, 1, [1]), (hLook, 795648, (lookupTables x.fold).flatMap E.toBytes), (hNibble, 196608, nibbleTables x.fold),
  (hHigh, 24, x.high.toList.flatMap E.toBytes), (hPoint, 240, x.point.flatMap E.toBytes), (hRepeats, 1, [0]), (hProof, 56, x.proof)]

theorem osR_len : (osR x).length = 18 := rfl

/-- The ten factors. -/
def fsR : List Ent := (List.range 10).flatMap fun i ↦ [(off hFactors (32 * i), 1, [1]), (off (off hFactors (32 * i)) 8, 24, (x.z.getD i 0).toBytes)]

def esR : List Ent := wsR.map (fun p ↦ (p.1, 8, w p.2)) ++ (osR x ++ fsR x)

/-- Their places. -/
def layR : List (BitVec 64 × Nat) := wsR.map (fun p ↦ (p.1, 8)) ++
  ([(aPs, 240), (aTarget, 24), (hStack, 8192), (hEv, 528), (hTb, 67584), (hNodes, 131040), (hCode, 131072), (hA, 296448), (hGamma, 24), (hLow, 24576), (hPacked, 24576), (hActive, 1), (hLook, 795648), (hNibble, 196608),
    (hHigh, 24), (hPoint, 240), (hRepeats, 1), (hProof, 56)] ++ (List.range 10).flatMap fun i ↦ [(off hFactors (32 * i), 1), (off (off hFactors (32 * i)) 8, 24)])

/-- **The arguments.** -/
def ra : RecArgs where
  config := aConfig
  configBufs := ⟨aRates, aFolds, aQueries⟩
  μ := 16
  ρ := 1
  levels := levels
  stackVec := aStackVec
  stackBuf := hStack
  stack := x.stack
  basis := aBasis
  B := x.basis
  target := aTarget
  targetVal := x.target
  data := aData
  dataBufs := ⟨hEv, hTb, hNodes⟩
  ps := aPs
  sponge := sponge
  proof := x.proof
  openings := []
  psBufs := ⟨(hProof, 64), (8, 0), []⟩
  owned := taken ++ ofBasis

/-- The call's regions. -/
def rsR : List (BitVec 64 × Nat) := [(aPs, 288), (aStackVec, 24), (aBasis, 160), (aTarget, 24), (aData, 168), (aConfig, 64), (aRates, 24), (aFolds, 24), (aQueries, 24)] ++ (taken ++ ofBasis) ++ [(hProof, 64)]

/-- **The state at the entry**, in the memory `d`. -/
def mR (d : DataMem) : MachineData where
  regs := { rsp := 0x21300008, rdi := 0x20090000, rsi := 16, rdx := 0x20070000, rcx := 0x200B0000, r8 := 0x200B1000, r9 := 0x20080000 }
  dmem := d

end

public section

/-! ## The sizes -/

theorem sizes_ok : (∀ n ∈ sizes, 0 < n) ∧ nexts bump0 sizes ≤ 0x1fffff00 := by decide +kernel

theorem taken_block : ∀ b ∈ taken ++ ofBasis ++ [(hProof, 64)], b ∈ blocks := by decide +kernel

theorem nodes_len (W : Word) : (cutNodes 11 (cutOf 11) W).length = 4095 := by
  unfold cutNodes
  simp only [List.length_flatMap, List.length_map, List.length_range]
  decide

theorem bytes_len (e : E) : e.toBytes.length = 24 := by
  have := length_flatMap_E [e]
  simpa using this

theorem length_planar (t : Array E) : (planar8 t).length = t.size / 8 * 192 := by
  rw [planar8, length_flatMap_const _ 192 (fun g ↦ ?_), List.length_range]
  rw [length_flatMap_const _ 96 (fun h ↦ ?_), List.length_range]
  rw [length_flatMap_const _ 32 (fun k ↦ ?_), List.length_range]
  rw [length_flatMap_const _ 8 (fun i ↦ by simp [K.toBytes, NativeRustc.length_wordBytes]), List.length_range]

theorem length_pairs (t : Array E) : (pairs8 t).length = t.size / 8 * 192 := by
  rw [pairs8, length_flatMap_const _ 192 (fun g ↦ ?_), List.length_range]
  simp only [List.length_append]
  rw [length_flatMap_const _ 16 (fun i ↦ by simp [K.toBytes, NativeRustc.length_wordBytes]), length_flatMap_const _ 16 (fun i ↦ by simp [K.toBytes, NativeRustc.length_wordBytes]),
    length_flatMap_const _ 16 (fun i ↦ by simp [K.toBytes, NativeRustc.length_wordBytes]), List.length_range]

variable {x : In}

theorem factors_len : x.factors.length = 10 := by
  unfold In.factors
  rw [List.length_take, length_pointFactors]
  rfl

theorem low_size : x.low.size = 1024 := by
  unfold In.low
  rw [size_table, factors_len]
  rfl

theorem fold_size : x.fold.size = 1024 := by
  unfold In.fold
  rw [size_table, List.length_take, length_pointFactors]
  rfl

theorem high_size : x.high.size = 1 := by
  unfold In.high
  rw [size_table]
  rfl

theorem a_size : x.basis.a.size = 12352 := (initialBasis_shape x.stack.toArray 16 10 [⟨0, x.z, x.v⟩] [x.scale] 0 [x.ring] (by decide) rfl).2.2

theorem codeword_len : x.codeword.length = 16384 := by
  unfold In.codeword
  exact List.length_ofFn

/-- One block of the stack equals no block before it. -/
theorem repeats_eq : equalBlocks x.stack.toArray = #[false] := by
  have hs : (equalBlocks x.stack.toArray).size = 1 := by
    unfold equalBlocks lowVarsMax
    rw [Array.size_ofFn, List.size_toArray, x.stack_len]
    rfl
  refine Array.ext (hs.trans rfl) fun i h1 h2 ↦ ?_
  obtain rfl : i = 0 := by
    have : i < 1 := h2
    omega
  simp [equalBlocks]

theorem range_one : rangeOf #[1] 1 0 = (0, 1) := by decide +kernel

theorem active_one : (Array.ofFn (n := 1) fun h ↦ [0].any fun c ↦ (#[(1 : E)]).getD (c * 1 + h.val) 0 != 0) = #[true] := by decide +kernel

attribute [local irreducible] table equalBlocks pointFactors rangeOf in
/-- **The terms of the basis.** -/
theorem terms_eq : x.basis.terms = ⟨10, 10, #[1], [(0, 1)], [⟨x.factors, [0], x.low, #[true]⟩], [⟨x.fold, x.high, x.point, 0, 1⟩], #[false]⟩ := by
  rw [← repeats_eq (x := x)]
  unfold In.low In.fold In.high In.factors
  have h1 : extendTable #[] (((pointFactors x.z 0 16).drop 10).take 0) = #[1] := rfl
  show Terms.mk 10 10 (extendTable #[] (((pointFactors x.z 0 16).drop 10).take 0)) [rangeOf (extendTable #[] (((pointFactors x.z 0 16).drop 10).take 0)) 1 0]
    [⟨(pointFactors x.z 0 16).take 10, [0], table ((pointFactors x.z 0 16).take 10),
      Array.ofFn (n := 1) fun h ↦ [0].any fun c ↦ (extendTable #[] (((pointFactors x.z 0 16).drop 10).take 0)).getD (c * 1 + h.val) 0 != 0⟩]
    [⟨table ((pointFactors x.point 0 16).take 10), table (((pointFactors x.point 0 16).drop 10).take 0), x.point, 0, 1⟩] (equalBlocks x.stack.toArray) = _
  rw [h1, range_one, active_one]

/-! ## The data -/

theorem lay_eq : (esR x).map (fun e ↦ (e.1, e.2.1)) = layR := by
  unfold esR layR
  rw [List.map_append, List.map_append, List.map_map]
  rfl

theorem es_len : ∀ e ∈ esR x, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact NativeRustc.length_wordBytes _
  rcases List.mem_append.mp he with he | he
  · have h : ∀ e ∈ osR x, e.2.2.length = e.2.1 := by
      unfold osR
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, length_spongeBytes, length_flatMap_toBytes, length_flatMap_E, length_flatMap_digest, length_nttTables, nttEvals_len, nodes_len,
        x.stack_len, x.point_len, x.proof_len, codeword_len, length_planar, length_pairs, length_lookup, length_nibble, low_size, fold_size, high_size, a_size, Array.length_toList, bytes_len, List.length_cons, List.length_nil]
      decide
    exact h e he
  · obtain ⟨i, -, he⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rfl
    · exact bytes_len _

theorem lay_ok : LayOk layR := by decide +kernel

theorem lay_place : ∀ r ∈ layR, (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocks, Within r b := by
  unfold Within
  decide +kernel

theorem wsR_lt : ∀ p ∈ wsR, p.2 < 2 ^ 64 := by decide +kernel

theorem regions_eq : (ra x).regions ++ (ra x).owned ++ (ra x).psBufs.blocks = rsR := rfl

theorem regs_place : ∀ r ∈ rsR, ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocks, Within r b) ∧ (r.1.toNat + r.2 ≤ 0x21210008 ∨ 0x21300010 + 8 ≤ r.1.toNat) := by
  unfold Within
  decide +kernel

theorem regs_apart : rsR.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide +kernel

/-! ## The objects in memory -/

section
variable {d : DataMem} (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2)
include hd

/-- A word. -/
theorem uW {a : BitVec 64} {n : Nat} (h : (a, n) ∈ wsR) : UsizeAt d a n :=
  usizeAt_of (hd (a, 8, w n) (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))) (wsR_lt _ h)

theorem wordW {a : BitVec 64} {n : Nat} (h : (a, n) ∈ wsR) : wordOf d a 8 = n := (ProverAsm.Bus.X64.wordAt_of_usizeAt (uW hd h)).2

/-- Object `i`. -/
theorem oW (i : Nat) (h : i < 18) : HoldsAt d ((osR x)[i]'(lt_of_lt_of_eq h (osR_len x).symm)).1 ((osR x)[i]'(lt_of_lt_of_eq h (osR_len x).symm)).2.2 :=
  hd _ (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem _)))

/-- A `Vec`'s words. -/
theorem vecAt {a p : BitVec 64} {cap len : Nat} (h : ∀ q ∈ vecW a cap p len, q ∈ wsR) (hl : len ≤ cap ∧ cap < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0) : VecAt d a p len :=
  ⟨cap, uW hd (h _ (by simp [vecW])), uW hd (h (off a 8, p.toNat) (by simp [vecW])), uW hd (h _ (by simp [vecW])), hl.1, hl.2.1, hl.2.2.1, hl.2.2.2⟩

theorem vecOf {α : Type} {a p : BitVec 64} {cap n size align : Nat} {elem : BitVec 64 → α → Prop} {xs : List α} (h : ∀ q ∈ vecW a cap p n, q ∈ wsR) (hl : xs.length = n)
    (hp : n ≤ cap ∧ cap < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % align = 0 ∧ p.toNat + size * n ≤ 2 ^ 64) (he : ∀ i (h : i < xs.length), elem (off p (size * i)) xs[i]) : VecOfAt d a p size align elem xs := by
  subst hl
  exact ⟨⟨cap, uW hd (h _ (by simp [vecW])), hp.1, hp.2.1⟩, uW hd (h (off a 8, p.toNat) (by simp [vecW])), uW hd (h _ (by simp [vecW])), hp.2.2.1, hp.2.2.2.1, noWrap_of hp.2.2.2.2, he⟩

omit hd in
/-- An element of a held list of `E`s. -/
theorem eAt {a : BitVec 64} {xs : List E} (h : HoldsAt d a (xs.flatMap E.toBytes)) (i : Nat) (hi : i < xs.length) : EAt d (off a (24 * i)) xs[i] := by
  have hs : xs.flatMap E.toBytes = (xs.take i).flatMap E.toBytes ++ xs[i].toBytes ++ (xs.drop (i + 1)).flatMap E.toBytes := by
    conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  rw [hs] at h
  have := ProverAsm.Contract.Layout.bytes_mid h
  rw [length_flatMap_E, List.length_take, Nat.min_eq_left hi.le] at this
  exact this

theorem ps_at : ProverStateAt d aPs sponge x.proof [] ⟨(hProof, 64), (8, 0), []⟩ :=
  ⟨⟨spongeBytes, spongeBytes_state, oW hd 0 (by decide)⟩,
    ⟨uW hd (by decide +kernel), uW hd (by decide +kernel), by rw [x.proof_len]; exact uW hd (by decide +kernel), by rw [x.proof_len]; decide, by decide, by decide, noWrap_of (by rw [x.proof_len]; decide), oW hd 17 (by decide)⟩,
    uW hd (by decide +kernel), uW hd (by decide +kernel), uW hd (by decide +kernel), Nat.le_refl _, by decide, by decide, by decide, noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem stackVec_at : VecKAt d aStackVec hStack x.stack :=
  ⟨by rw [x.stack_len]; exact vecAt hd (cap := 1024) (by decide +kernel) (by decide), noWrap_of (by rw [x.stack_len]; decide), oW hd 2 (by decide)⟩

theorem data_at : ProverDataAt d aData ⟨hEv, hTb, hNodes⟩ 16 1 x.stack := by
  have hc := oW hd 6 (by decide)
  unfold ProverDataAt
  rw [x.stack_len]
  refine ⟨⟨uW hd (by decide +kernel), uW hd (by decide +kernel), uW hd (by decide +kernel), 1, 14, uW hd (by decide +kernel), uW hd (by decide +kernel), Nat.le_refl _, by decide,
      .inl ⟨uW hd (by decide +kernel), hCode, ?_⟩⟩,
    ⟨⟨by rw [nttEvals_len]; exact vecAt hd (cap := 66) (by decide +kernel) (by decide), noWrap_of (by rw [nttEvals_len]; decide), oW hd 3 (by decide)⟩,
      vecAt hd (cap := 11) (by decide +kernel) (by decide), noWrap_of (by rw [length_nttTables]; decide), oW hd 4 (by decide)⟩,
    ⟨by rw [show (cutNodes (16 - 6 + 1) (cutOf (16 - 6 + 1)) (committedWord 16 1 x.stack)).length = 4095 from nodes_len _]
        exact vecAt hd (cap := 4095) (by decide +kernel) (by decide),
      ⟨noWrap_of (by
        rw [show (cutNodes (16 - 6 + 1) (cutOf (16 - 6 + 1)) (committedWord 16 1 x.stack)).length = 4095 from nodes_len _]
        decide), oW hd 5 (by decide)⟩, uW hd (by decide +kernel), uW hd (by decide +kernel)⟩, uW hd (by decide +kernel)⟩
  have hk : VecKAt d (off aData 48) hCode x.codeword :=
    ⟨by rw [codeword_len]; exact vecAt hd (cap := 16384) (by decide +kernel) (by decide), noWrap_of (by rw [codeword_len]; decide), hc⟩
  unfold In.codeword at hk
  exact hk

theorem config_at : WhirConfigAt d aConfig ⟨aRates, aFolds, aQueries⟩ levels := by
  refine ⟨⟨vecAt hd (cap := 3) (by decide +kernel) (by decide), noWrap_of (by decide), fun i h ↦ ?_⟩, ⟨vecAt hd (cap := 3) (by decide +kernel) (by decide), noWrap_of (by decide), fun i h ↦ ?_⟩,
    uW hd (by decide +kernel), uW hd (by decide +kernel), by decide, by decide, noWrap_of (by decide), fun i h ↦ ?_⟩
  all_goals
    have h : i < 3 := h
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals exact uW hd (by decide +kernel +revert)

theorem factor_at (i : Nat) (h : i < x.factors.length) : FactorAt d (off hFactors (32 * i)) x.factors[i] := by
  have hi : i < 10 := factors_len (x := x) ▸ h
  have hz : i < x.z.length := by rw [x.z_len]; omega
  have e : x.factors[i] = .eq x.z[i] := by
    simp [In.factors, pointFactors, List.getElem?_eq_getElem hz]
  have hf : ∀ e ∈ [(off hFactors (32 * i), 1, [1]), (off (off hFactors (32 * i)) 8, 24, (x.z.getD i 0).toBytes)], HoldsAt d e.1 e.2.2 := fun e he ↦
    hd e (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, he⟩)))
  have h2 := hf _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [show x.z.getD i 0 = x.z[i] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz]; rfl] at h2
  have key : ∀ f, f = .eq x.z[i] → FactorAt d (off hFactors (32 * i)) f := fun f h ↦ by
    subst h
    exact ⟨hf _ List.mem_cons_self, h2⟩
  exact key _ e

theorem basis_at : BasisAt d aBasis x.basis := by
  have hlow : x.low.size / 8 = 128 := by rw [low_size]
  have hfold : x.fold.size / 8 = 128 := by rw [fold_size]
  have one : ∀ {α : Type} {a : α} {i : Nat} (h : i < [a].length), i = 0 := fun h ↦ by simpa using h
  refine ⟨⟨hA, vecOf hd (cap := 12352) (n := 12352) (by decide +kernel) (by rw [Array.length_toList, a_size]) (by decide) fun i hi ↦ eAt (oW hd 7 (by decide)) i hi⟩, ?_⟩
  rw [terms_eq]
  refine ⟨⟨hGamma, vecOf hd (cap := 1) (n := 1) (by decide +kernel) rfl (by decide) fun i hi ↦ eAt (xs := [1]) (oW hd 8 (by decide)) i hi⟩,
    ⟨hRanges, vecOf hd (cap := 1) (n := 1) (by decide +kernel) rfl (by decide) fun i hi ↦ ?_⟩, ⟨hPatterns, vecOf hd (cap := 1) (n := 1) (by decide +kernel) rfl (by decide) fun i hi ↦ ?_⟩,
    ⟨hRings, vecOf hd (cap := 1) (n := 1) (by decide +kernel) rfl (by decide) fun i hi ↦ ?_⟩, ⟨hRepeats, vecOf hd (cap := 1) (n := 1) (by decide +kernel) rfl (by decide) fun i hi ↦ ?_⟩,
    uW hd (a := off (off aBasis 24) 120) (n := 10) (by decide +kernel), uW hd (a := off (off aBasis 24) 128) (n := 10) (by decide +kernel)⟩
  · obtain rfl := one hi
    exact ⟨uW hd (a := off hRanges (16 * 0)) (n := 0) (by decide +kernel), uW hd (a := off (off hRanges (16 * 0)) 8) (n := 1) (by decide +kernel)⟩
  · obtain rfl := one hi
    refine ⟨⟨hFactors, vecOf hd (cap := 10) (n := 10) (by decide +kernel) factors_len (by decide) fun i hi ↦ factor_at hd i hi⟩,
      ⟨hClaims, vecOf hd (cap := 1) (n := 1) (by decide +kernel) rfl (by decide) fun i hi ↦ ?_⟩,
      ⟨hLow, vecOf hd (cap := 128) (n := 128) (by decide +kernel) (by rw [List.length_replicate]; exact hlow) (by decide) fun _ _ ↦ trivial, oW hd 9 (by decide)⟩,
      ⟨hPacked, vecOf hd (cap := 128) (n := 128) (by decide +kernel) (by rw [List.length_replicate]; exact hlow) (by decide) fun _ _ ↦ trivial, oW hd 10 (by decide)⟩,
      ⟨hActive, vecOf hd (cap := 1) (n := 1) (by decide +kernel) rfl (by decide) fun i hi ↦ ?_⟩⟩
    · obtain rfl := one hi
      exact uW hd (a := off hClaims (8 * 0)) (n := 0) (by decide +kernel)
    · obtain rfl := one hi
      exact oW hd 11 (by decide)
  · obtain rfl := one hi
    refine ⟨⟨⟨hLook, vecOf hd (cap := 128) (n := 128) (by decide +kernel) (by rw [List.length_replicate]; exact hfold) (by decide) fun _ _ ↦ trivial, oW hd 12 (by decide)⟩,
        ⟨hNibble, vecOf hd (cap := 3072) (n := 3072) (by decide +kernel) (by rw [List.length_replicate]; exact congrArg (24 * ·) hfold) (by decide) fun _ _ ↦ trivial, oW hd 13 (by decide)⟩,
        by
          show UsizeAt d (off (off hRings (120 * 0)) 48) (x.fold.size / 8)
          rw [hfold]
          exact uW hd (by decide +kernel)⟩,
      ⟨hHigh, vecOf hd (cap := 1) (n := 1) (by decide +kernel) (by rw [Array.length_toList]; exact high_size) (by decide) fun i hi ↦ eAt (oW hd 14 (by decide)) i hi⟩,
      ⟨hPoint, vecOf hd (cap := 10) (n := 10) (by decide +kernel) x.point_len (by decide) fun i hi ↦ eAt (oW hd 15 (by decide)) i hi⟩, uW hd (a := off (off hRings (120 * 0)) 104) (n := 0) (by decide +kernel), uW hd (a := off (off hRings (120 * 0)) 112) (n := 1) (by decide +kernel)⟩
  · obtain rfl := one hi
    exact oW hd 16 (by decide)

theorem taken_eq : (ra x).taken (mR d).dmem = taken := by
  have h1 : wordOf d (ra x).stackVec 8 = 1024 := wordW hd (a := aStackVec) (by decide +kernel)
  have h2 : wordOf d (off (ra x).data 72) 8 = 66 := wordW hd (a := off aData 72) (by decide +kernel)
  have h3 : wordOf d (off (ra x).data 96) 8 = 11 := wordW hd (a := off aData 96) (by decide +kernel)
  have h4 : wordOf d (off (ra x).data 120) 8 = 4095 := wordW hd (a := off aData 120) (by decide +kernel)
  have h5 : wordOf d (ra x).data 8 = 0 := wordW hd (a := aData) (by decide +kernel)
  have h6 : wordOf d (off (ra x).data 56) 8 = hCode.toNat := wordW hd (a := off aData 56) (by decide +kernel)
  have h7 : wordOf d (off (ra x).data 48) 8 = 16384 := wordW hd (a := off aData 48) (by decide +kernel)
  show (ra x).taken d = taken
  unfold RecArgs.taken
  rw [h1, h2, h3, h4, h5, h6, h7]
  rfl

/-- **The plan of the commitment**, of two threads. -/
theorem backing_at : Deployment.C4.Target.L0RowsBacking d aData 2 11 1 8 1 := by
  have h1 : planDeepStart 2 11 8 1 = 1 := by decide +kernel
  have h2 : planFit (2 ^ 17) 8 = 14 := by decide +kernel
  unfold Deployment.C4.Target.L0RowsBacking
  rw [h1, h2]
  exact ⟨uW hd (by decide +kernel), uW hd (by decide +kernel), .inl (uW hd (by decide +kernel))⟩

end

/-! ## The model -/

theorem offset_eq : ringOffset 16 layoutR = 0 := by decide +kernel

theorem point_vars : x.point.length = (layoutR.placement qkeccak).variableCount := x.point_len.trans (by decide +kernel)

theorem basis_of : BasisOf x.stack.toArray 16 layoutR x.point x.rest x.basis :=
  ⟨[x.scale], [x.ring], by rw [offset_eq]; rfl, rfl, List.cons_ne_nil _ _, fun w hw ↦ by rw [List.mem_singleton.mp hw]; rfl⟩

theorem represents : x.weight.size = 2 ^ 16 ∧ x.basis.Represents 16 x.weight := by
  unfold In.weight
  refine ⟨Array.size_ofFn, by rw [terms_eq], fun l hl y hy ↦ ?_⟩
  have h : y * 2 ^ 6 + l < 2 ^ 16 := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h]
  show _ = x.basis.weight ((y * 2 ^ 6 + l) % 2 ^ 6) ((y * 2 ^ 6 + l) / 2 ^ 6)
  rw [show (y * 2 ^ 6 + l) % 2 ^ 6 = l by omega, show (y * 2 ^ 6 + l) / 2 ^ 6 = y by omega]

/-- **The sizes of the basis.** -/
theorem shape_of : RecShape (ra x) := by
  refine ⟨?_, layoutR, x.point, x.rest, basis_of, by rw [x.point_len], ?_⟩
  · show TermsShape 16 x.basis.terms
    rw [terms_eq]
    exact ⟨rfl, rfl, Nat.one_pos, fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact ⟨low_size, rfl, fun c hc ↦ by rw [List.mem_singleton.mp hc]; exact Nat.one_pos⟩, rfl, ⟨_, rfl, fold_size, high_size, rfl⟩,
      (by decide : 1 * 1 < 2 ^ 58), (by decide : 1 < 2 ^ 58)⟩
  · show _ ∣ ringOffset 16 layoutR
    rw [offset_eq]
    exact Nat.dvd_zero _

/-! ## The entry -/

theorem recTables_mem : ∀ t ∈ recTables ++ calleeTables, t ∈ proveImageAll.tables := by decide +kernel
theorem jumps_mem : ∀ j ∈ openJumps, j ∈ proveImageAll.jumps := by decide +kernel
theorem index_mem : ∀ l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel], l ∈ proveImageAll.tls := by decide +kernel
theorem once_slot : (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) ∈ proveImageAll.slots := by decide +kernel

section
variable [Kraken.Labels] {G C : Label → Nat} {σ : RtState} {d : DataMem} {S : Nat}

/-- What the jobs read is only read. -/
theorem read_rec (hF : HostFacts G C) : ∀ r ∈ recRo, Read r := fun r hr ↦ by
  unfold recRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact read_jump hF (jumps_mem j hj)
      · exact read_index hF index_mem r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact read_part hF (slot_label once_slot) (slots_calm _ once_slot) (by decide)
      · obtain rfl := List.mem_singleton.mp hr
        exact errno_read hF
  · exact read_vtables hF callee_slots r hr

omit [Kraken.Labels] in
theorem stack_at (hS : S ≤ 0xF0000) : StackAt (mR d) S 0x21210008 0x21300008 := ⟨rfl, by omega, by decide, by decide⟩

variable [End]

theorem rec_pre_two {rt : Runtime} (H : Grown G C σ d blocks) (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) (hF : HostFacts G C) (hT : ThreadFacts C) (hi : rt.Inv σ d) (hS : S ≤ 0xF0000) :
    RecPre rt S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) (mR d) := by
  have hs : StackAt (mR d) S 0x21210008 0x21300008 := stack_at hS
  have hr : HeapRegs σ rsR 0x21210008 0x21300008 := H.regs hF (fun r hr ↦ ⟨(regs_place r hr).1, (regs_place r hr).2.imp_right fun h ↦ by omega⟩) regs_apart
  have hlive : ∀ b ∈ (ra x).owned ++ (ra x).psBufs.blocks, b ∈ σ.live := fun b hb ↦ (H.live b).2 (.inl (taken_block b hb))
  have hread := read_tables hF recTables_mem
  have hmap : Mapped d (0x21300010#64) 8 := fun i hi ↦ H.some _ (Nat.lt_of_lt_of_le (ProverAsm.Runtime.LibcWitness.rgN (A := 0x21300010) (n := 8) (ProverAsm.Runtime.inRange_add hi) (by decide)).2 (by decide))
  unfold RecPre
  rw [regions_eq]
  exact ⟨H.rtPre hF hi rfl hs, H.ready hF hT, show (0x21300008#64).toNat % 16 = 8 by decide, rfl, H.callees hF hT rfl recTables_mem hr hs, rfl, config_at hd, ladder_eq, rfl, rfl, stackVec_at hd,
    show x.stack.length = x.stack.length / 1024 * 1024 by simp [x.stack_len], show 1 ≤ x.stack.length / 1024 by simp [x.stack_len], show x.stack.length / 1024 ≤ 64 by simp [x.stack_len],
    rfl, basis_at hd, rfl, oW hd 1 (by decide), rfl, data_at hd, wordW hd (a := off rspR 8) (n := aPs.toNat) (by decide +kernel), ps_at hd, hmap,
    fun b hb ↦ hlive b (List.mem_append_left _ hb), fun b hb ↦ hlive b (List.mem_append_right _ hb), (H.regionsRo hF hr (ts := []) (fun _ h ↦ absurd h List.not_mem_nil) hs).1,
    scratchPre (σ := σ) hT fun r h ↦ (List.mem_append.mp h).elim (fun h ↦ .inl (hr.calm r h)) fun h ↦ .inr (.inr (hread r h)),
    H.shared hF hT rfl (fun r h ↦ .inl (hr.calm r h)) (fun _ h ↦ absurd h List.not_mem_nil) hs⟩

theorem rec_jobs_two (H : Grown G C σ d blocks) (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0xF0000) : RecJobs S σ 2 pE wE (scW C) (ra x) (mR d) := by
  have hs : StackAt (mR d) S 0x21210008 0x21300008 := stack_at hS
  have hr : HeapRegs σ rsR 0x21210008 0x21300008 := H.regs hF (fun r hr ↦ ⟨(regs_place r hr).1, (regs_place r hr).2.imp_right fun h ↦ by omega⟩) regs_apart
  have hro := read_rec hF
  have honce := H.slot hF once_slot
  have h1 := H.index hF (index_mem scratchTlsIndexLabel (by decide))
  have h2 := H.index hF (index_mem workerIdTlsIndexLabel (by decide))
  have h3 := (H.loader (m := mR d) hF rfl).scratch
  have h4 : ∀ j ∈ openJumps, JumpTab d j.1 j.2.length fun i ↦ j.2.getD i "" := fun j hj ↦ H.jump hF (jumps_mem j hj)
  unfold RecJobs
  rw [regions_eq]
  exact ⟨H.regionsRo hF hr hro hs, H.rodata rfl fun r h ↦ (hro r h).2.1, scratchPre (σ := σ) hT fun r h ↦ .inr (.inr (hro r h)), scratch_off hT hs, h4,
    h1, h2, honce, H.errno hF rfl hs, h3, hF.cxa⟩

/-- The argument on the stack is off all that the call writes. -/
theorem arg_two (H : Grown G C σ d blocks) (hF : HostFacts G C) (hT : ThreadFacts C) : NoWrap (off (rspOf (mR d)) 8) 8 ∧ GotApart (off (rspOf (mR d)) 8) 8 ∧ ∀ q, InRange (off (rspOf (mR d)) 8) 8 q → ¬ σ.own q ∧
    ¬ InRegions ((scW C).regions 2 ++ (ra x).regions ++ (ra x).owned ++ (ra x).psBufs.blocks) q ∧ ¬ (DispatchReads pE wE 2 cellW (mR d).dmem q ∨ WorkerMem σ wE 2 (scW C).tbs (mR d).dmem q) ∧
    q ≠ tbE 0 + addrOf inTaskDtpoffLabel := by
  have at_ : ∀ q, InRange (off (rspOf (mR d)) 8) 8 q → 0x21300010 ≤ q.toNat ∧ q.toNat < 0x21300018 := fun q hq ↦ ProverAsm.Runtime.LibcWitness.rgN (A := 0x21300010) (n := 8) hq (by decide)
  refine ⟨show (0x21300010#64).toNat + 8 ≤ 2 ^ 64 by decide, got_free hF fun q hq ↦ Nat.le_trans (by decide) (at_ q hq).1, fun q hq ↦ ?_⟩
  have h1 := at_ q hq
  have hc := H.calm_area hF (q := q) ⟨by omega, by omega⟩
  refine ⟨hc.2.1, fun ⟨r, hr, hx⟩ ↦ ?_, fun h ↦ hc.1 (H.busy hF hT h), fun h ↦ ?_⟩
  · rw [List.append_assoc, List.append_assoc, ← List.append_assoc (ra x).regions, regions_eq] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hc.1 (scratch_busy hT ⟨r, hr, hx⟩)
    · have h2 := (regs_place r hr).2
      have h3 := ((H.regs hF regs_place regs_apart).place r hr).2.1
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hx
      omega
  · have h2 : 0x30000000 ≤ (tbE 0 + addrOf inTaskDtpoffLabel).toNat := (it_at hT).1
    rw [h] at h1
    omega

omit [Kraken.Labels] [End] in
/-- The plan of the commitment, in the words of `L0RowsBacking`. -/
theorem backing_two (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) :
    Deployment.C4.Target.L0RowsBacking (mR d).dmem (ra x).data 2 ((ra x).μ - 6 + (ra x).ρ) (ra x).ρ (rowWordsOf (ra x).nLanes) (ra x).nLanes := by
  have h : (ra x).nLanes = 1 := by
    show x.stack.length / 1024 = 1
    rw [x.stack_len]
  rw [h]
  exact backing_at hd

/-- **`RecEntry` holds at this state**, with two threads, for each runtime whose invariant holds there. -/
theorem rec_entry_at {rt : Runtime} (H : Grown G C σ d blocks) (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) (hF : HostFacts G C) (hT : ThreadFacts C) (hi : rt.Inv σ d) (hS : S ≤ 0xF0000) :
    RecEntry rt S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) x.weight (mR d) where
  pre := rec_pre_two H hd hF hT hi hS
  jobs := rec_jobs_two H hF hT hS
  weight := represents
  basis := ⟨layoutR, x.point, x.rest, basis_of, point_vars, x.point_len.trans_le (by decide : 10 ≤ 16)⟩
  queries := (by decide : ∀ level ∈ levels, 0 < level.queries)
  taken := fun b hb ↦ List.mem_append_left _ (taken_eq hd ▸ hb)
  arg := arg_two H hF hT
  sub := fun h ↦ absurd ((ProverAsm.Bus.X64.wordAt_of_usizeAt h).2.symm.trans (wordW hd (a := aData) (n := 0) (by decide +kernel))) (by decide)
  few := ⟨(by decide : 0 < 2 ^ 50), by show x.proof.length < _; rw [x.proof_len]; decide, by unfold FewThreads; decide⟩
  takenApart := by rw [taken_eq hd]; decide +kernel
  backing := backing_two hd
  dataMap := ProverAsm.Whir.Rec.OpenFirst.data_mapped (data_at hd) ((wordW hd (a := aData) (n := 0) (by decide +kernel)).trans_ne (by decide))

/-- **The state exists**, for all values of `In`. The library's invariant holds there: `HeapInv` is that of `wrt`. -/
theorem state_two (x : In) (hF : HostFacts G C) :
    ∃ σ d h, Grown G C σ d blocks ∧ ProverAsm.Runtime.LibcWitness.HeapInv σ d h ∧ ∀ e ∈ esR x, HoldsAt d e.1 e.2.2 := by
  obtain ⟨σ, d, H, hi, hd⟩ := grown hF sizes_ok.1 sizes_ok.2 (es := esR x) es_len (by rw [lay_eq]; exact lay_ok) fun e he ↦
    lay_place (e.1, e.2.1) (lay_eq (x := x) ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  exact ⟨σ, d, _, H, hi, hd⟩

end

end

#guard_axioms rec_entry_at
#guard_axioms shape_of
#guard_axioms backing_two
#guard_axioms state_two

end ProverAsm.Witness.RecTwo
