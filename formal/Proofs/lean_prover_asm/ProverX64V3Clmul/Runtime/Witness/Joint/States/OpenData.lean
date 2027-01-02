module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.NearHeap
public import ProverAsm.Witness.WhirPre
public import ProverAsm.Model.Orch.Model
import ProverAsm.Heavy

/-!
# A small opening in the memory with two threads

The values of an opening, as terms of the specification and of the model, and their bytes in the heap's blocks (`csW`) and in the free bytes (`esW`) of `NearHeap.lean`.

- `μ = 16`, `ρ = 1`, two lanes of `2 ^ 10` words, all `1`. The codeword is kept whole.
- The layout `layoutW` has `q_keccak` in the first lane, `2 ^ 10` cells, and each other column in two cells of the second.
- The claims are those that `finish_claims` makes of one claim of the bus, of the six tables' claims at points of one coordinate, and of the public input (`ccsW`, `claims_finish`): 145, all at the coordinate `1`.
- The ring claim is at a point of 10 coordinates, with 64 slices. The out-of-domain claim is at 16 coordinates.
- The transcript has 24 bytes in the proof, in a live block, and no opening.

No premise asks that the claims are true of the stack.
-/

namespace ProverAsm.Witness.TwoState.OpenTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Model.Whir.StackOpen
open ProverAsm.Witness.Commit (Ent w z usizeAt_of sponge spongeBytes spongeBytes_state length_spongeBytes noWrap_of LayOk)
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)
open ProverAsm.Witness.WhirPre (levels ladder_eq nttEvals_len length_flatMap_E length_flatMap_digest length_flatMap_const length_lookup length_nibble)
open ProverAsm.Witness.EntryProve (HostFacts)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The values -/

/-- Two lanes of `2 ^ 10` words. -/
def stackW : List K := List.replicate 2048 1

def zW : List E := List.replicate 16 1
def vW : E := 1
def pointW : List E := List.replicate 10 1
def slicesW : List E := List.replicate 64 1

/-- The proof so far. -/
def proofW : List UInt8 := (1 : E).toBytes

/-- Column `c`'s place: a slot of `q_keccak`, or two cells of the second lane. -/
def placeW (c : Nat) : Verifier.Placement :=
  if c = Verifier.qkeccak then ⟨10, 0⟩
  else match ProverAsm.Model.Orch.keccakColumn c with
    | some (.slot s) => ⟨1, s <<< 1⟩
    | _ => ⟨1, 1024 + 2 * c⟩

def placementsW : List (Option Verifier.Placement) := (List.range 210).map fun c ↦ some (placeW c)

def layoutW : Verifier.Layout :=
  { logMemory := 1, logBytecode := 0, bytecode := [], push := [], pull := [], count := [],
    placements := placementsW, stackLog := 16, stackLanes := 2, tableLogHeights := [] }

/-- The orchestration's types, which no claim reads. -/
def typesW : ProverAsm.Model.Orch.Types := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩

/-- The same layout, as the prover's code has it. -/
def layoutRsW : ProverAsm.Model.Orch.Layout typesW := ⟨[], [], [], placementsW, ⟨16, 2⟩, [], []⟩

/-- The bus's claims, the tables' claims, the challenge and the public input. -/
def busW : List ProverAsm.Model.Orch.ColumnClaim := [⟨Verifier.memory0, [1], 1⟩]
def tablesW : List ProverAsm.Model.Orch.TableClaims := List.replicate 6 ⟨[1], List.replicate 64 1⟩
def rPiW : E := 1
def piW : E × E := (1, 0)

/-- The claims on columns, in the order of `finish_claims`. -/
def ccsW : List ProverAsm.Model.Orch.ColumnClaim :=
  busW ++ ProverAsm.Model.Orch.tableColumnClaimsOf tablesW ++ ProverAsm.Model.Orch.bindPiClaim rPiW piW layoutRsW

/-- A claim on a column, as the specification's prover describes it. -/
def descW (c : ProverAsm.Model.Orch.ColumnClaim) : ClaimDesc := .column layoutW ⟨c.col, c.point, c.value⟩

def restW : List ClaimDesc := ccsW.map descW

/-- The claims that the opening gets: the out-of-domain one is the last. -/
def allW : List ClaimDesc := restW ++ [.ood zW vW]

/-- The committed word. -/
@[irreducible] def wordW : Word := committedWord 16 1 stackW

/-- The codeword. -/
@[irreducible] def cwW : List K :=
  List.ofFn (n := 2 ^ 11 * 8) fun i ↦ codewordAt 11 1 (laneMsg stackW 2 8 1024) (i.val / 8) (i.val % 8)

/-! ## The heap -/

abbrev aStackBuf : BitVec 64 := 0x10000520
abbrev aEv : BitVec 64 := 0x10004530
abbrev aTb : BitVec 64 := 0x10004750
abbrev aNodes : BitVec 64 := 0x10014f60
abbrev aCw : BitVec 64 := 0x10034f50
abbrev aZ : BitVec 64 := 0x10054f60
abbrev aProof : BitVec 64 := 0x100550f0

/-- The sizes of the blocks that `malloc` handed out. -/
def sizesW : List Nat := [16384, 528, 67584, 131040, 131072, 384, 32]

/-- The blocks that the stack and the `ProverData` hold. -/
def ownedW : List (BitVec 64 × Nat) := [(aStackBuf, 16384), (aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 131072)]

def blocksW : List (BitVec 64 × Nat) := ownedW ++ [(aZ, 384), (aProof, 32)]

/-- A `Vec`'s header: capacity, address, length. -/
def vecW (a p : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := [(a, n), (off a 8, p.toNat), (off a 16, n)]

/-- The heap's bytes. -/
def csW : List Ent := [
  (aStackBuf, 16384, stackW.flatMap K.toBytes), (aEv, 528, (nttEvals 11).flatMap K.toBytes), (aTb, 67584, (nttTables 11).flatMap K.toBytes),
  (aNodes, 131040, (cutNodes 11 (cutOf 11) wordW).flatMap KeccakHash.digestBytes), (aCw, 131072, cwW.flatMap K.toBytes), (aZ, 384, zW.flatMap E.toBytes),
  (aProof, 24, proofW)]

def layH : List (BitVec 64 × Nat) := [(aStackBuf, 16384), (aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 131072), (aZ, 384), (aProof, 24)]

/-! ## The free bytes -/

abbrev aPs : BitVec 64 := 0x20060000
abbrev aStackVec : BitVec 64 := 0x20070000
abbrev aData : BitVec 64 := 0x20080000
abbrev aConfig : BitVec 64 := 0x20090000
abbrev aRates : BitVec 64 := 0x20091000
abbrev aFolds : BitVec 64 := 0x20092000
abbrev aQueries : BitVec 64 := 0x20093000
abbrev aRing : BitVec 64 := 0x200A0000
abbrev aRingClaim : BitVec 64 := 0x200A1000
abbrev aSlices : BitVec 64 := 0x200A2000
abbrev aPoint : BitVec 64 := 0x200A3000
abbrev aClaims : BitVec 64 := 0x200A4000
abbrev aPts : BitVec 64 := 0x200C0000
/-- The out-of-domain point's copy, that the opening gets. -/
abbrev aZc : BitVec 64 := 0x200D0000
/-- The stack pointers at the entries of the two functions. -/
abbrev rspP : BitVec 64 := 0x21100008
abbrev rspO : BitVec 64 := 0x21300008

def wsA : List (BitVec 64 × Nat) :=
  -- The `ProverState` after its sponge.
  [(off aPs 240, 32), (off aPs 248, aProof.toNat), (off aPs 256, 24), (off aPs 264, 0), (off aPs 272, 8), (off aPs 280, 0)] ++
  vecW aStackVec aStackBuf 2048 ++
  -- The `Committed`: the codeword, the NTT's tables, the tree, the row's words, the out-of-domain claim but its value, `μ` and `ρ`.
  [(aData, 0), (off aData 8, 11), (off aData 16, 8), (off aData 24, 1), (off aData 32, 1), (off aData 40, 14)] ++ vecW (off aData 48) aCw 16384 ++
  vecW (off aData 72) aEv 66 ++ vecW (off aData 96) aTb 11 ++ vecW (off aData 120) aNodes 4095 ++ [(off aData 144, 0), (off aData 152, 2048), (off aData 160, 8)] ++
  vecW (off aData 168) aZ 16 ++ [(off aData 192, 0), (off aData 224, 16), (off aData 232, 1)] ++
  -- The `WhirConfig`.
  vecW aConfig aRates 3 ++ vecW (off aConfig 24) aFolds 3 ++ [(off aConfig 48, aQueries.toNat), (off aConfig 56, 3),
    (off aRates 0, 1), (off aRates 8, 4), (off aRates 16, 7), (off aFolds 0, 6), (off aFolds 8, 4), (off aFolds 16, 4),
    (off aQueries 0, 223), (off aQueries 8, 56), (off aQueries 16, 30)] ++
  -- The `RingSwitchOpen` and its claim.
  vecW aRing aRingClaim 1 ++ [(off aRing 24, 0)] ++ vecW aRingClaim aPoint 10 ++ vecW (off aRingClaim 24) aSlices 64 ++
  -- The stack's words of the calls.
  [(off rspO 8, 146), (off rspO 16, aRing.toNat)]

/-- The claims as the opening receives them, and their points' addresses. -/
def spW : List StackPoint := allW.map (pointOf 16)
def ptrsW : List (BitVec 64) := (List.range 145).map fun i ↦ BitVec.ofNat 64 (0x200C0000 + 24 * i)
def allPtrs : List (BitVec 64) := ptrsW ++ [aZc]

/-- A `StackClaim`'s 56 bytes. -/
def claimB (pc : BitVec 64 × StackPoint) : List UInt8 :=
  w pc.2.lowPoint.length ++ w pc.1.toNat ++ w pc.2.lowPoint.length ++ w pc.2.offset ++ pc.2.value.toBytes

/-- The first coordinate of a claim's point, which is its only one. -/
def coordB (c : ProverAsm.Model.Orch.ColumnClaim) : List UInt8 := (c.point.getD 0 0).toBytes

def osA : List Ent := [
  (aPs, 240, spongeBytes), (off aData 200, 24, vW.toBytes), (aSlices, 1536, slicesW.flatMap E.toBytes), (aPoint, 240, pointW.flatMap E.toBytes),
  (aClaims, 8176, (List.zip allPtrs spW).flatMap claimB), (aPts, 3480, ccsW.flatMap coordB), (aZc, 384, zW.flatMap E.toBytes)]

def esW : List Ent := wsA.map (fun p ↦ (p.1, 8, w p.2)) ++ osA

def layA : List (BitVec 64 × Nat) := wsA.map (fun p ↦ (p.1, 8)) ++ [
  (aPs, 240), (off aData 200, 24), (aSlices, 1536), (aPoint, 240), (aClaims, 8176), (aPts, 3480), (aZc, 384)]

end

public section

/-! ## The claims -/

theorem ccs_len : ccsW.length = 145 := by decide +kernel

/-- Each claim is on a column with a place of its own, at one coordinate. -/
theorem ccs_ok : ∀ c ∈ ccsW, c.col < 210 ∧ c.col ≠ Verifier.qkeccak ∧ c.point.length = 1 := by decide +kernel

/-- The places, and the offsets that `slot_claims` computes of them. -/
theorem places_ok : ∀ c < 210, c ≠ Verifier.qkeccak → (layoutW.placement c).variableCount = 1 ∧
    blockOff 16 (layoutW.placement c).variableCount (layoutW.placement c).index < 2 ^ 16 ∧
    blockOff 16 (layoutW.placement c).variableCount (layoutW.placement c).index =
      (ProverAsm.Model.Orch.slotClaim layoutRsW ⟨c, [0], 0⟩).offset := by decide +kernel

theorem slot_offset (c : ProverAsm.Model.Orch.ColumnClaim) (h : c.point.length = 1) :
    ProverAsm.Model.Orch.slotClaim layoutRsW c = ⟨(ProverAsm.Model.Orch.slotClaim layoutRsW ⟨c.col, [0], 0⟩).offset, c.point, c.value⟩ := by
  unfold ProverAsm.Model.Orch.slotClaim
  dsimp only
  split
  · rw [h]
    rfl
  · rfl

/-- **The claims are those of `finish_claims`.** -/
theorem claims_finish : restW.map (pointOf 16) =
    (ProverAsm.Model.Orch.finishClaims layoutRsW busW tablesW rPiW piW).map fun c ↦ (⟨c.offset, c.lowPoint, c.value⟩ : StackPoint) := by
  show (ccsW.map descW).map _ = (ccsW.map (ProverAsm.Model.Orch.slotClaim layoutRsW)).map _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun c hc ↦ ?_
  obtain ⟨h1, h2, h3⟩ := ccs_ok c hc
  simp only [Function.comp, slot_offset c h3]
  exact congrArg (fun o ↦ (⟨o, c.point, c.value⟩ : StackPoint)) (places_ok c.col h1 h2).2.2

theorem rest_len : restW.length = 145 := (List.length_map _).trans ccs_len
theorem all_len : allW.length = 146 := by rw [allW, List.length_append, rest_len]; rfl
theorem sp_len : spW.length = 146 := (List.length_map _).trans all_len
theorem ptrs_len : ptrsW.length = 145 := by decide
theorem allPtrs_len : allPtrs.length = 146 := by decide

theorem sliced_all : ∀ c ∈ allW, ProverAsm.Statement.Whir.Sliced 16 c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c, hx, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3⟩ := ccs_ok c hx
    have h4 := (places_ok c.col h1 h2).1
    exact ⟨h3.trans h4.symm, by show (layoutW.placement c.col).variableCount ≤ 16; omega, rfl⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact List.length_replicate

/-! ## The bytes' lengths -/

theorem stackW_len : stackW.length = 2048 := List.length_replicate
theorem zW_len : zW.length = 16 := List.length_replicate
theorem cwW_len : cwW.length = 16384 := by
  unfold cwW
  exact List.length_ofFn

theorem nodesW_len : (cutNodes 11 (cutOf 11) wordW).length = 4095 := by
  simp only [cutNodes, List.length_flatMap, List.length_map, List.length_range]
  decide +kernel

theorem claimB_len (x : BitVec 64 × StackPoint) : (claimB x).length = 56 := by
  simp only [claimB, List.length_append, NativeRustc.length_wordBytes]
  rfl

theorem csW_len : ∀ e ∈ csW, e.2.2.length = e.2.1 := by
  unfold csW
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, length_flatMap_toBytes, length_flatMap_E, length_flatMap_digest,
    length_nttTables, nttEvals_len, nodesW_len, stackW_len, cwW_len, zW_len]
  decide

theorem osA_len : ∀ e ∈ osA, e.2.2.length = e.2.1 := by
  unfold osA
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, length_spongeBytes, length_flatMap_E, zW_len,
    length_flatMap_const claimB 56 claimB_len, length_flatMap_const coordB 24 (fun _ ↦ rfl), List.length_zip, allPtrs_len, sp_len, ccs_len]
  decide

theorem layH_eq : csW.map (fun e ↦ (e.1, e.2.1)) = layH := rfl

theorem layA_eq : esW.map (fun e ↦ (e.1, e.2.1)) = layA := by
  unfold esW layA
  rw [List.map_append, List.map_map]
  rfl

theorem words_len {ws : List (BitVec 64 × Nat)} {os : List Ent} (h : ∀ e ∈ os, e.2.2.length = e.2.1) :
    ∀ e ∈ ws.map (fun p ↦ ((p.1, 8, w p.2) : Ent)) ++ os, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact NativeRustc.length_wordBytes _
  · exact h e he

theorem dataW : Data esW where
  len := words_len osA_len
  lay := by
    rw [layA_eq]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layA, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (layA_eq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

/-! ## The blocks -/

theorem blocks_eq : blocksFrom heapFrom sizesW = blocksW := by decide +kernel

theorem cs_in : ∀ e ∈ csW, ∃ b ∈ blocksFrom heapFrom sizesW, b.1.toNat ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ b.1.toNat + b.2 := fun e he ↦ by
  have h : ∀ r ∈ layH, ∃ b ∈ blocksW, b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2 := by decide +kernel
  rw [blocks_eq]
  exact h (e.1, e.2.1) (layH_eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)

/-- **The memory `d` of the small opening**, the runtime `rt` at `σ`. -/
structure Mem [Kraken.Labels] [End] (G C : Label → Nat) (rt : Runtime) (σ : RtState) (d : DataMem) : Prop where
  near : Near G C esW rt (heapBlocks sizesW) σ d
  heap : ∀ e ∈ csW, HoldsAt d e.1 e.2.2

/-- **There is such a memory**, on each host with the two facts. -/
theorem mem_exists [Kraken.Labels] [End] {G C : Label → Nat} {rt : Runtime} (hF : HostFacts G C)
    (hrt : ∀ σ d h, ProverAsm.Runtime.LibcWitness.HeapInv σ d h → (∀ q, Far q → (d.get? q).isNone) → rt.Inv σ d) :
    Mem G C rt (heapState sizesW) (heapMem G C esW sizesW csW) := by
  have h := near_heap (ns := sizesW) (cs := csW) hF dataW (by decide) (by decide) csW_len (by rw [layH_eq]; decide +kernel) cs_in hrt
  exact ⟨h.1, h.2⟩

end

#guard_axioms claims_finish
#guard_axioms dataW
#guard_axioms mem_exists

end ProverAsm.Witness.TwoState.OpenTwo
