import ProverAsm.Contract.Prove.BuildRows
import ProverAsm.Witness.LayoutEmpty
import ProverAsm.Model.Trace.Entries
import ProverAsm.Model.Segments.RunRecords
import ProverAsm.Model.Execute.GInj
import Mathlib.Tactic.FinCases
import ProverAsm.Contract.Prove.WarmStart
import ProverAsm.Heavy

/-!
# The build's arguments for a small run with a row in each table

The program has eight instructions: an `XOR`, a `MUL`, a `SET`, a `DEREF`, a `JUMP`, a `KECCAK` and two more `XOR`s. The run is its first seven steps, from slot `0` to slot `6`, with the frame at
cell `0`. The memory has `32` cells in one page. The `SET` writes the address `1` to cell `4`, and the `DEREF` reads through it. The `KECCAK` reads cells `5` to `21`; the two cells that it writes hold
the specification's output, as a term of the specification that nothing evaluates.

- `argsN`: the build's arguments, at the heap addresses that `Start.lean` gives them.
- `rows_run`, `counters_run`, `layout_run`, `admitted_run`: **the arguments are this run's** and have its layout `LN`.

**What it does not show**: that the specification's executor accepts the run. The theorems about the arguments do not need it.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove
open ProverAsm.Model.Trace (insAt Emit Matches record record_entries rowsOf_eq RowSet)
open ProverAsm.Model.Witness.Tables (Op)
open ProverAsm.Model.Witness.Columns (RunAgrees Cell Memory)
open ProverAsm.Witness.LayoutHeap (layoutK layoutK_eq LayoutSmall layoutR)

set_option maxRecDepth 100000

/-! ## The program and the memory -/

/-- The `KECCAK`'s flags: it writes the first two cells of the output. -/
def flagsN : KeccakFlags := ⟨{ two := true }, by decide⟩

/-- The instructions, as the prover has them. -/
def opsN : Array Op := #[.xor 0 1 2, .mul 0 1 2, .set 4 1, .deref 4 0 3 .cell, .jump 0 1 2,
  .keccak (quad 5 6 7 8) 9 13 14 22 (pair 18 20) flagsN, .xor 0 1 2, .xor 0 1 2]

/-- The program. -/
def progN : LeanIsaProgram where
  logSize := 3
  logSize_le := by decide
  instructions i := (opsN.getD i.val default).toIns

/-- The word of the `KECCAK`'s input cell `c`, `5` to `17`. -/
def inW (c : Nat) : E := ⟨⟨(c : Nat).toUInt64⟩, ⟨(2 * c + 1 : Nat).toUInt64⟩, 0⟩

/-- The `KECCAK`'s input state: what the specification reads from the seventeen cells. -/
def stateN : KeccakState := (keccakInput flagsN fun c ↦ if c.val < 13 then inW (5 + c.val) else 0).getD (Vector.replicate 25 0)

/-- The memory's words. -/
def wordN (i : Nat) : E :=
  if i = 4 then 1 else if 5 ≤ i ∧ i < 18 then inW i else if i = 22 then cellsOfState (keccakF1600 stateN) false 0 else if i = 23 then cellsOfState (keccakF1600 stateN) false 1 else 0

/-- The memory image. -/
def imgN : MemoryImage 5 := fun i ↦ wordN i.val

/-- The steps. -/
def stepsN : Array Step := (Array.range 7).map fun i ↦ ⟨g ^ i, g ^ 0, i, (opsN.getD i default).toIns⟩

/-- The cells that step `i` reads, in order. -/
def cellsN (i : Nat) : List Nat := [[0, 1, 2], [0, 1, 2], [4], [4, 0, 3], [0, 1, 2],
  [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [0, 1, 2]].getD i []

/-- What each step hands the trace. -/
def emitsN : List Emit := (List.range 7).map fun i ↦ ⟨UInt32.ofNat i, 0, (opsN.getD i default).toIns, cellsN i, if i = 5 then 27 else 0, .replicate 4 0⟩

/-! ## The trace -/

/-- The recorded rows, as the tables read them. -/
def traceN : ProverAsm.Model.Witness.Tables.Trace where
  xor := #[⟨0, 0, 0, 0, 0, 0⟩, ⟨6, 0, 4, 3, 3, 0⟩]
  mul := #[⟨1, 0, 1, 1, 1, 0⟩]
  set := #[⟨2, 0, 0, 0⟩]
  deref := #[⟨3, 0, 1, 2, 0, 0⟩]
  jump := #[⟨4, 0, 3, 2, 2, 0⟩]
  keccak := #[⟨5, 0, Array.replicate 30 0, 0, 27, Array.replicate 4 0⟩]

/-- The reads of each cell. -/
def cntN (i : Nat) : Nat := if i = 0 then 5 else if i = 1 ∨ i = 2 then 4 else if i = 3 then 1 else if i = 4 then 2 else if 5 ≤ i ∧ i < 24 then 1 else 0

/-- Cell `i` of the memory. -/
def cellN (i : Nat) : Cell := ⟨wordN i, cntN i⟩

/-- The page: `32` cells, then cells never written. -/
@[irreducible] def pageN : Array Cell := Array.ofFn (n := 2 ^ 16) fun i ↦ cellN i.val

theorem pageN_size : pageN.size = 2 ^ 16 := by
  unfold pageN
  exact Array.size_ofFn

theorem pageN_get {i : Nat} (hi : i < 2 ^ 16) : pageN.getD i Cell.unwritten = cellN i := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [pageN_size]; exact hi), Option.getD_some]
  unfold pageN
  rw [Array.getElem_ofFn]

/-- The start state of the run's record. -/
def rec0 : ProverAsm.Model.Trace.Rec := ⟨RowSet.new, Array.replicate (2 ^ progN.logSize) 0, Array.replicate (2 ^ 5) 0⟩

/-- **The layout of the run's sizes.** Irreducible, so that no unifier evaluates it. -/
@[irreducible] def LN : ProverAsm.Model.Layout.LayoutRs := layoutK 3 5 #v[2, 1, 1, 1, 1, 1]

theorem ln_eq : ProverAsm.Model.Layout.layoutOf 3 5 #v[2, 1, 1, 1, 1, 1] = LN := by
  unfold LN
  exact layoutK_eq _ _ _

theorem ln_small : LayoutSmall LN = true := by decide +kernel

theorem ln_room : layoutR LN ≤ 100000 := by decide +kernel

theorem ln_mu : LN.shape.mu = 16 := by decide +kernel

/-- The heap addresses of the blocks that the arguments name: the page, the buffer of the pages' addresses, the lanes. -/
structure Places where
  page : BitVec 64
  pages : BitVec 64
  lanes : BitVec 64

/-- **The arguments.** -/
def argsN (P : Places) (inputs : BitVec 64 → Prop) : BuildArgs where
  mem := ⟨#[pageN], 32⟩
  pages _ := P.page
  pagesBuf := P.pages
  pagesCap := 1
  urBuf := 4
  urCap := 0
  trace := traceN
  bytecodeCount := #[1, 1, 1, 1, 1, 1, 1, 0]
  counts := 6
  cycles := 7
  memUsed := 24
  prog := opsN
  blocks := #[stateN]
  blocksBuf := P.lanes
  blocksCap := 1
  layout := LN
  inputs := inputs

/-! ## The run's rows -/

/-- The index of `g^i`. -/
theorem idx_g {i : Nat} (hi : i < 32) : gLogIn (powIndex 5) 5 (g ^ i) = some ⟨i, hi⟩ :=
  ProverAsm.Model.Witness.Tables.gLogIn_powIndex 5 i hi fun t j ht hj h ↦ ProverAsm.Model.Execute.gInj (Set.mem_Iio.2 (Nat.lt_trans ht (by decide))) (Set.mem_Iio.2 (Nat.lt_trans hj (by decide))) h

/-- The word read at `g^i`. -/
theorem read_g {i : Nat} (hi : i < 32) : readIn (powIndex 5) imgN (g ^ i) = some (wordN i) := by
  unfold readIn
  rw [idx_g hi]
  rfl

theorem limbs4 : (limbsIn (powIndex 5) imgN (g ^ 4))[0] = g ^ 0 := by
  unfold limbsIn
  rw [read_g (by decide), pow_zero]
  rfl

/-- The offset of the `KECCAK`'s input cell `c`. -/
def offN (c : Nat) : Nat := 5 + c

theorem offs_keccak (c : Fin 17) : g ^ 0 * keccakInputCellOffset (fun i ↦ g ^ quad 5 6 7 8 i) (g ^ 9) (g ^ 13) (g ^ 14) (fun i ↦ g ^ pair 18 20 i) c = g ^ offN c.val := by
  rw [pow_zero, one_mul]
  fin_cases c <;> simp only [keccakInputCellOffset, offN, quad, pair] <;> simp [← pow_add, ← pow_succ']

/-- The `KECCAK`'s input words. -/
def inN (c : Fin 17) : E := if c.val < 13 then inW (5 + c.val) else 0

theorem cells_keccak : readCells (readIn (powIndex 5) imgN) (g ^ 0) (keccakInputCellOffset (fun i ↦ g ^ quad 5 6 7 8 i) (g ^ 9) (g ^ 13) (g ^ 14) fun i ↦ g ^ pair 18 20 i) = some inN :=
  ProverAsm.Model.Execute.readCells_of fun c ↦ by
    rw [offs_keccak, read_g (by unfold offN; omega)]
    congr 1
    unfold wordN inN offN
    have := c.isLt
    split_ifs <;> first | omega | rfl

theorem addrs_run : ∀ i < 7, addrsIn (powIndex 5) imgN (g ^ 0) (opsN.getD i default).toIns = (cellsN i).map (g ^ ·) := by
  intro i hi
  have e : ∀ a b : Nat, g ^ a * g ^ b = g ^ (a + b) := fun a b ↦ (pow_add g a b).symm
  have hx : addrsIn (powIndex 5) imgN (g ^ 0) (Op.xor 0 1 2).toIns = [0, 1, 2].map (g ^ ·) := by
    simp only [Op.toIns, addrsIn, e, List.map_cons, List.map_nil]
  interval_cases i
  · exact hx
  · show addrsIn (powIndex 5) imgN (g ^ 0) (Op.mul 0 1 2).toIns = [0, 1, 2].map (g ^ ·)
    simp only [Op.toIns, addrsIn, e, List.map_cons, List.map_nil]
  · show addrsIn (powIndex 5) imgN (g ^ 0) (Op.set 4 1).toIns = [4].map (g ^ ·)
    simp only [Op.toIns, addrsIn, e, List.map_cons, List.map_nil]
  · show addrsIn (powIndex 5) imgN (g ^ 0) (Op.deref 4 0 3 .cell).toIns = [4, 0, 3].map (g ^ ·)
    simp only [Op.toIns, addrsIn, e, List.map_cons, List.map_nil, Nat.zero_add, limbs4]
  · show addrsIn (powIndex 5) imgN (g ^ 0) (Op.jump 0 1 2).toIns = [0, 1, 2].map (g ^ ·)
    simp only [Op.toIns, addrsIn, e, List.map_cons, List.map_nil]
  · show (List.finRange 17).map (fun c ↦ g ^ 0 * keccakInputCellOffset (fun i ↦ g ^ quad 5 6 7 8 i) (g ^ 9) (g ^ 13) (g ^ 14) (fun i ↦ g ^ pair 18 20 i) c) ++ (List.range 2).map (fun k ↦ g ^ 0 * (g ^ k * g ^ 22)) =
      ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List Nat).map (g ^ ·)
    simp only [offs_keccak, e]
    rfl
  · exact hx

theorem matches_run : List.Forall₂ (Matches (powIndex 5) imgN progN opsN) stepsN.toList emitsN := by
  have h : ∀ i < 7, Matches (powIndex 5) imgN progN opsN ⟨g ^ i, g ^ 0, i, (opsN.getD i default).toIns⟩
      ⟨UInt32.ofNat i, 0, (opsN.getD i default).toIns, cellsN i, if i = 5 then 27 else 0, .replicate 4 0⟩ := by
    intro i hi
    have hn : (UInt32.ofNat i).toNat = i := (by decide : ∀ i < 7, (UInt32.ofNat i).toNat = i) i hi
    refine ⟨?_, rfl, hn.symm, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show g ^ i = g ^ (UInt32.ofNat i).toNat
      rw [hn]
    · rw [hn]
      unfold insAt
      rw [dite_eq_left (show i < 2 ^ progN.logSize from Nat.lt_trans hi (by decide))]
      rfl
    · show (addrsIn (powIndex 5) imgN (g ^ 0) (opsN.getD i default).toIns).map _ = (cellsN i).map some
      rw [addrs_run i hi, List.map_map]
      refine List.map_congr_left fun c hc ↦ ?_
      have hc : c < 32 := (by decide : ∀ i < 7, ∀ c ∈ cellsN i, c < 32) i hi c hc
      show (gLogIn (powIndex 5) 5 (g ^ c)).map Fin.val = some c
      rw [idx_g hc]
      rfl
    · intro hk
      have h5 : i = 5 := by
        interval_cases i <;> first | rfl | exact absurd hk (by simp [opsN, Op.toIns, LeanIsaInstruction.opcode])
      subst h5
      show _ = keccakFills flagsN ((readCells (readIn (powIndex 5) imgN) (g ^ 0) (keccakInputCellOffset (fun i ↦ g ^ quad 5 6 7 8 i) (g ^ 9) (g ^ 13) (g ^ 14) fun i ↦ g ^ pair 18 20 i)).getD fun _ ↦ 0)
        ((List.range 2).map fun k ↦ (readIn (powIndex 5) imgN (g ^ 0 * (g ^ k * g ^ 22))).getD 0)
      rw [cells_keccak]
      rfl
    · show (UInt32.ofNat i).toNat < 8
      omega
    · show ∀ o ∈ (opsN.getD (UInt32.ofNat i).toNat default).readOffsets, (0 : UInt32).toNat + o < 2 ^ 5
      rw [hn]
      exact (by decide : ∀ i < 7, ∀ o ∈ (opsN.getD i default).readOffsets, (0 : UInt32).toNat + o < 2 ^ 5) i hi
  have e : stepsN.toList = (List.range 7).map fun i ↦ ⟨g ^ i, g ^ 0, i, (opsN.getD i default).toIns⟩ := by
    simp [stepsN]
  rw [e, emitsN, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun i hi ↦ h i (List.mem_range.1 hi)

theorem reads_lt : (emitsN.map (·.cells.length)).sum < 2 ^ 32 := by decide

theorem rows_rec : rowsOf (powIndex 5) imgN progN.logSize stepsN = ⟨(record emitsN rec0).rows.expand (powIndex 5) imgN progN, (record emitsN rec0).memCount.map ProverAsm.Model.Trace.gAt,
    (record emitsN rec0).bytecodeCount.map ProverAsm.Model.Trace.gAt⟩ :=
  (rowsOf_eq (powIndex 5) imgN progN opsN stepsN emitsN matches_run reads_lt (by decide)).1

/-- The run's `KECCAK` row. -/
theorem krow_run : (record emitsN rec0).rows.keccak.toList = [⟨5, 0, .replicate 30 0, 0, 27, .replicate 4 0⟩] := by decide +kernel

theorem trace_rec : traceN = (record emitsN rec0).rows.toTables := by
  have h0 : (record emitsN rec0).rows.xor.toList = [⟨0, 0, 0, 0, 0, 0⟩, ⟨6, 0, 4, 3, 3, 0⟩] := by decide +kernel
  have h1 : (record emitsN rec0).rows.mul.toList = [⟨1, 0, 1, 1, 1, 0⟩] := by decide +kernel
  have h2 : (record emitsN rec0).rows.set.toList = [⟨2, 0, 0, 0⟩] := by decide +kernel
  have h3 : (record emitsN rec0).rows.deref.toList = [⟨3, 0, 1, 2, 0, 0⟩] := by decide +kernel
  have h4 : (record emitsN rec0).rows.jump.toList = [⟨4, 0, 3, 2, 2, 0⟩] := by decide +kernel
  unfold RowSet.toTables
  rw [h0, h1, h2, h3, h4, krow_run]
  have e1 : (Vector.replicate 30 (0 : UInt32)).toArray.map UInt32.toNat = Array.replicate 30 0 := by simp
  have e2 : (Vector.replicate 4 (0 : UInt64)).toArray = Array.replicate 4 0 := by simp
  simp only [List.map_cons, List.map_nil, ProverAsm.Model.Trace.Krow.toTables, e1, e2]
  rfl

theorem mem_rec : (record emitsN rec0).memCount.map UInt32.toNat = (Array.range 32).map cntN := by decide +kernel

theorem bc_rec : (record emitsN rec0).bytecodeCount.map UInt32.toNat = #[1, 1, 1, 1, 1, 1, 1, 0] := by decide +kernel

theorem counts_run : rowCounts progN imgN stepsN = #v[2, 1, 1, 1, 1, 1] := by
  have hl : ∀ i (hi : i < 6), (((record emitsN rec0).rows.expand (powIndex 5) imgN progN).getD i #[]).size = (#v[2, 1, 1, 1, 1, 1] : Vector Nat 6)[i] := by
    have h : ((record emitsN rec0).rows.xor.toList.length, (record emitsN rec0).rows.mul.toList.length, (record emitsN rec0).rows.set.toList.length, (record emitsN rec0).rows.deref.toList.length,
      (record emitsN rec0).rows.jump.toList.length, (record emitsN rec0).rows.keccak.toList.length) = (2, 1, 1, 1, 1, 1) := by decide +kernel
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    intro i hi
    interval_cases i <;> simp [RowSet.expand, *]
  apply Vector.ext
  intro i hi
  rw [rowCounts, Vector.getElem_ofFn, rows_rec]
  exact hl i hi

variable {P : Places} {inputs : BitVec 64 → Prop}

theorem cell_eq {i : Nat} (hi : i < 32) : (argsN P inputs).mem.cell i = cellN i := by
  have h0 : i >>> ProverAsm.Model.Witness.Columns.pageLog = 0 := by
    rw [show ProverAsm.Model.Witness.Columns.pageLog = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega
  have h1 : i &&& (2 ^ ProverAsm.Model.Witness.Columns.pageLog - 1) = i := by
    rw [show ProverAsm.Model.Witness.Columns.pageLog = 16 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  unfold Memory.cell
  rw [h0, show (argsN P inputs).mem.page 0 = some pageN from rfl]
  unfold ProverAsm.Model.Witness.Columns.cellIn
  simp only
  rw [h1, pageN_get (by omega)]

theorem counters_run : RunCounters progN.logSize (argsN P inputs) where
  size := rfl
  below i hi := (by decide : ∀ i (h : i < (#[1, 1, 1, 1, 1, 1, 1, 0] : Array Nat).size), (#[1, 1, 1, 1, 1, 1, 1, 0] : Array Nat)[i] < 6) i hi

theorem layout_run : (argsN P inputs).layout = ProverAsm.Model.Layout.layoutOf progN.logSize 5 (rowCounts progN imgN stepsN) := by
  rw [counts_run, show progN.logSize = 3 from rfl, ln_eq]
  rfl

theorem admitted_run : (argsN P inputs).layout.shape.mu ≤ Whir.maxLogStack := by
  rw [show (argsN P inputs).layout = LN from rfl, ln_mu]
  decide

theorem append_six (X L Y Z W V : Array K) : X ++ L ++ Y ++ Z ++ W ++ V = X ++ L ++ (Y ++ Z ++ W ++ V) := by simp only [Array.append_assoc]

/-- A `KECCAK` row has its input's lanes after 18 cells. -/
theorem row_lanes (pc fp : K) (c : Nat → K) (rbc : K) (om : Fin 4 → K) (ot ob oc oo : K) (ox : Fin 2 → K) (f : KeccakFlags) (fl : K × K × K × K × K) {v : Fin 17 → E}
    (h : readCells (readIn (powIndex 5) imgN) fp (keccakInputCellOffset om ot ob oc ox) = some v) {st : KeccakState} (hs : (keccakInput f v).getD (Vector.replicate 25 0) = st) :
    ∃ A B : Array K, A.size = 18 ∧ ProverAsm.Model.Trace.keccakRow (powIndex 5) imgN pc fp c rbc om ot ob oc oo ox f fl = A ++ Array.ofFn (fun l : Fin 25 ↦ laneK st l) ++ B := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fl
  unfold ProverAsm.Model.Trace.keccakRow
  rw [h]
  simp only [Option.getD_some, hs]
  exact ⟨_, _, by simp, append_six _ _ _ _ _ _⟩

/-- The lanes of the run's `KECCAK` row. -/
theorem lanes_run : stateN = inState ((rowsOf (powIndex 5) imgN progN.logSize stepsN).tabs.getD 5 #[]) 0 := by
  have h : ∃ A B : Array K, A.size = 18 ∧ (rowsOf (powIndex 5) imgN progN.logSize stepsN).tabs.getD 5 #[] = #[A ++ Array.ofFn (fun l : Fin 25 ↦ laneK stateN l) ++ B] := by
    obtain ⟨A, B, hA, hr⟩ := row_lanes (g ^ 5) (g ^ 0) (fun j ↦ ProverAsm.Model.Trace.gAt (ProverAsm.Model.Trace.Row.count (⟨5, 0, .replicate 30 0, 0, 27, .replicate 4 0⟩ : ProverAsm.Model.Trace.Krow) j))
      (ProverAsm.Model.Trace.gAt 0) (fun i ↦ g ^ quad 5 6 7 8 i) (g ^ 9) (g ^ 13) (g ^ 14) (g ^ 22) (fun i ↦ g ^ pair 18 20 i) flagsN
      (ProverAsm.Model.Trace.Krow.fills ⟨5, 0, .replicate 30 0, 0, 27, .replicate 4 0⟩) cells_keccak (st := stateN) rfl
    refine ⟨A, B, hA, ?_⟩
    rw [rows_rec]
    show ((record emitsN rec0).rows.keccak.toList.map (ProverAsm.Model.Trace.expandK (powIndex 5) imgN progN)).toArray = _
    rw [krow_run, ← hr]
    rfl
  obtain ⟨A, B, hA, h⟩ := h
  rw [h]
  apply Vector.ext
  intro l hl
  have hi : LeanVM.Protocol.Verifier.keccakIn = 18 := rfl
  simp only [inState, Vector.getElem_ofFn, cellAt, hi]
  have e : (A ++ Array.ofFn (fun l : Fin 25 ↦ laneK stateN l) ++ B)[18 + l]? = some (laneK stateN l) := by
    rw [Array.getElem?_append_left (by simp [hA]; omega), Array.getElem?_append_right (by omega), hA]
    simp [hl]
  simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.bind_some, e, Option.getD_some]
  simp [laneK, Keccak.lane, Array.getD_eq_getD_getElem?, hl]

theorem gAt_eq {a : Array UInt32} {l : Array Nat} (h : a.map UInt32.toNat = l) (i : Nat) (hi : i < a.size) : (a.map ProverAsm.Model.Trace.gAt).getD i 0 = g ^ l.getD i 0 := by
  subst h
  simp [Array.getD_eq_getD_getElem?, hi, ProverAsm.Model.Trace.gAt]

/-- **The arguments are those of the run.** -/
theorem rows_run : RunRows progN imgN stepsN (argsN P inputs) where
  logSize := by decide
  memGe := by decide
  memLe := by decide
  stepsLe := by rw [stepsN, Array.size_map, Array.size_range]; decide
  size := rfl
  code n hn := by
    unfold insAt
    rw [dite_eq_left hn]
    rfl
  trace := ⟨(record emitsN rec0).rows, trace_rec, (record_entries (powIndex 5) imgN progN opsN stepsN emitsN matches_run reads_lt (by decide)).1⟩
  agrees := {
    memLen := rfl
    memWord i := congrArg (·.word) (cell_eq (P := P) (inputs := inputs) i.isLt)
    memCount i hi := by
      have hi : i < 32 := hi
      rw [show (argsN P inputs).run.mem = (argsN P inputs).mem from rfl, cell_eq hi, rows_rec]
      refine ⟨(by decide : ∀ i < 32, cntN i < 24) i hi, ?_⟩
      have hs : (record emitsN rec0).memCount.size = 32 := by decide +kernel
      refine ((gAt_eq mem_rec i (by omega)).trans ?_).symm
      congr 1
      simp [hi]
      rfl
    bcCount i hi := by
      rw [rows_rec] at hi ⊢
      have hs : (record emitsN rec0).bytecodeCount.size = 8 := by decide +kernel
      have hi : i < 8 := by rw [Array.size_map, hs] at hi; exact hi
      exact ⟨(by decide : ∀ i < 8, (#[1, 1, 1, 1, 1, 1, 1, 0] : Array Nat).getD i 0 < 24) i hi, (gAt_eq bc_rec i (by omega)).symm⟩
    keccakRows := by rw [rows_rec]; rfl
    blocksSize := rfl
    blocks x hx := by
      have hx : x < 1 := hx
      obtain rfl : x = 0 := by omega
      exact lanes_run }

theorem span_run : (argsN P inputs).run.span = 24 := by exact rfl

#guard_axioms rows_run
#guard_axioms layout_run

end ProverX64V3Clmul.Runtime.Witness.BuildRun
