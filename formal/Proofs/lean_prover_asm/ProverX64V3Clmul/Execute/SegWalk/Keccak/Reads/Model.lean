module

public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Model
public import ProverAsm.Model.Execute.CountBound

/-!
# `walk::<Segment>`'s `KECCAK` handler, the reads: the model one read at a time

The reads `keccakReadsS cells s` as the code runs them: read `i` of the cell `cells[i]` from the
machine `st cells s i` after the reads before it (`reads_drop`, from `keccakReadsS_cons`). What the
pieces need of the machines on the way: the own ranges and the rows kept (`st_own`, `st_rows`),
one bump each (`st_nbump`), each cell's count raised once per read of it (`st_count`), so the counts'
room (`fit_st`) from `Side.room` (decision 9's `cellBumps`) and the op's cells (`cellsE`), which
hold a cell at most once per run (`keccakReads_count_le`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open ProverAsm.Model.Execute (cellAt maxCells keccakReadsS cellBumps keccakReadRuns
  keccakReads_count_le keccakCellsOf_ok keccak_le_cellBumps cellAt_ok')
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters

@[expose] public section

/-- **The machine before read `i`**: `s` after the reads of `cells`' first `i` cells. -/
def st (cells : List Nat) (s : SegMem GPow) : Nat → SegMem GPow
  | 0 => s
  | i + 1 => ((st cells s i).read (cells.getD i 0)).2.2

/-- **Read `i`'s word.** -/
def rd (cells : List Nat) (s : SegMem GPow) (i : Nat) : E := ((st cells s i).read (cells.getD i 0)).1

/-- **Read `i`'s count**: its cell's before it. -/
def cntR (cells : List Nat) (s : SegMem GPow) (i : Nat) : Nat :=
  segCnt (st cells s i) (cells.getD i 0)

/-- **The first `i` reads' low limbs.** -/
def pre (cells : List Nat) (s : SegMem GPow) (i : Nat) : List (K × K) :=
  (List.range i).map fun j ↦ ((rd cells s j).c0, (rd cells s j).c1)

end

public section

variable {cells : List Nat} {s : SegMem GPow} {i : Nat}

theorem st_succ (cells : List Nat) (s : SegMem GPow) (i : Nat) :
    st cells s (i + 1) = ((st cells s i).read (cells.getD i 0)).2.2 := rfl

/-- **Read `i`**, `i` below the cells' count: its top limb not zero a `KeccakInput` fault, else
its low limbs and the reads after it. -/
theorem reads_drop (hi : i < cells.length) :
    keccakReadsS (cells.drop i) (st cells s i) =
      if (rd cells s i).c2 ≠ 0 then .error .keccakInput
      else (keccakReadsS (cells.drop (i + 1)) (st cells s (i + 1))).bind fun p ↦
        .ok (((rd cells s i).c0, (rd cells s i).c1) :: p.1, p.2) := by
  rw [List.drop_eq_getElem_cons hi, keccakReadsS_cons]
  have e : cells.getD i 0 = cells[i] := by simp [List.getD_eq_getElem?_getD, hi]
  simp only [rd, st_succ, e]

/-- The first `i + 1` reads' limbs. -/
theorem pre_succ (cells : List Nat) (s : SegMem GPow) (i : Nat) :
    pre cells s (i + 1) = pre cells s i ++ [((rd cells s i).c0, (rd cells s i).c1)] := by
  simp only [pre, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem pre_length (cells : List Nat) (s : SegMem GPow) (i : Nat) : (pre cells s i).length = i := by
  simp [pre]

/-- **The reads after `i` reads with top limbs zero**: the first `i` reads' limbs, then the reads
from read `i` on. -/
theorem reads_prefix (cells : List Nat) (s : SegMem GPow) :
    ∀ i, i ≤ cells.length → (∀ j < i, (rd cells s j).c2 = 0) →
      keccakReadsS cells s = (keccakReadsS (cells.drop i) (st cells s i)).bind fun p ↦
        .ok (pre cells s i ++ p.1, p.2)
  | 0, _, _ => by
    show keccakReadsS cells s = (keccakReadsS cells s).bind fun p ↦ .ok ([] ++ p.1, p.2)
    cases keccakReadsS cells s with
    | error e => rfl
    | ok p => rfl
  | i + 1, hi, htop => by
    rw [reads_prefix cells s i (by omega) (fun j hj ↦ htop j (by omega)), reads_drop (by omega),
      ite_eq_right (not_not.2 (htop i (by omega)))]
    cases keccakReadsS (cells.drop (i + 1)) (st cells s (i + 1)) with
    | error e => rfl
    | ok p =>
      show Except.ok (pre cells s i ++ ((rd cells s i).c0, (rd cells s i).c1) :: p.1, p.2) =
        Except.ok (pre cells s (i + 1) ++ p.1, p.2)
      rw [pre_succ, List.append_assoc, List.singleton_append]

/-- **A read's top limb not zero** after reads with top limbs zero: the reads' fault. -/
theorem reads_error (cells : List Nat) (s : SegMem GPow) {i : Nat} (hi : i < cells.length)
    (htop : ∀ j < i, (rd cells s j).c2 = 0) (hne : (rd cells s i).c2 ≠ 0) :
    keccakReadsS cells s = .error .keccakInput := by
  rw [reads_prefix cells s i (by omega) htop, reads_drop hi, ite_eq_left hne]
  rfl

/-- **Every read's top limb zero**: the limbs, the machine after the last. -/
theorem reads_ok (cells : List Nat) (s : SegMem GPow)
    (htop : ∀ j < cells.length, (rd cells s j).c2 = 0) :
    keccakReadsS cells s = .ok (pre cells s cells.length, st cells s cells.length) := by
  rw [reads_prefix cells s cells.length le_rfl htop, List.drop_length, keccakReadsS_nil]
  show Except.ok (pre cells s cells.length ++ [], _) = _
  rw [List.append_nil]

/-- The machines of the reads after the first. -/
theorem st_cons (a : Nat) (cells : List Nat) (s : SegMem GPow) :
    ∀ i, st (a :: cells) s (i + 1) = st cells (s.read a).2.2 i := by
  intro i
  induction i with
  | zero => simp only [st, List.getD_cons_zero]
  | succ i ih => rw [st_succ, ih, st_succ, List.getD_cons_succ]

/-- **The reads' counts** are `readCountsN`'s. -/
theorem cnts_eq (cells : List Nat) : ∀ s : SegMem GPow,
    readCountsN cells (segCnt s) = (List.range cells.length).map (cntR cells s) := by
  induction cells with
  | nil => intro s; rfl
  | cons a cells ih =>
    intro s
    have e0 : cntR (a :: cells) s 0 = segCnt s a := by
      simp only [cntR, st, List.getD_cons_zero]
    have e : cntR (a :: cells) s ∘ Nat.succ = cntR cells (s.read a).2.2 := funext fun i ↦ by
      simp only [Function.comp_apply, cntR, Nat.succ_eq_add_one, st_cons, List.getD_cons_succ]
    rw [readCountsN, ← Arith.segCnt_read, ih, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, e0, e]

/-- The row's count `j` after the 17 reads. -/
theorem cnts_getD {cells : List Nat} (hl : cells.length = 17) (s : SegMem GPow) (j : Nat) :
    (readCountsN cells (segCnt s)).getD j 0 = if j < 17 then cntR cells s j else 0 := by
  rw [cnts_eq, hl, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < 17
  · rw [List.getElem?_range h, ite_eq_left h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h), ite_eq_right h]; rfl

/-- The reads keep the own ranges. -/
theorem st_own (cells : List Nat) (s : SegMem GPow) : ∀ i, (st cells s i).seg.own = s.seg.own
  | 0 => rfl
  | i + 1 => (Arith.Reads.own_read _ _).trans (st_own cells s i)

/-- The reads keep the ranges. -/
theorem st_ranges (cells : List Nat) (s : SegMem GPow) : ∀ i, SegMem.SameRanges s (st cells s i)
  | 0 => .refl s
  | i + 1 => (st_ranges cells s i).trans (SegMem.read_ranges _ _)

/-- The reads keep the rows. -/
theorem st_rows (cells : List Nat) (s : SegMem GPow) : ∀ i, (st cells s i).seg.rows = s.seg.rows
  | 0 => rfl
  | i + 1 => (Arith.Reads.rows_read _ _).trans (st_rows cells s i)

/-- Each read bumps once. -/
theorem st_nbump (cells : List Nat) (s : SegMem GPow) :
    ∀ i, (st cells s i).seg.nbump = s.seg.nbump + i
  | 0 => rfl
  | i + 1 => by rw [st_succ, Arith.Reads.nbump_read, st_nbump cells s i, Nat.add_assoc]

/-- **Each cell's count** raised once per read of it. -/
theorem st_count (cells : List Nat) (s : SegMem GPow) (k : Nat) :
    ∀ i, i ≤ cells.length →
      ((st cells s i).slot k).1.count = (s.slot k).1.count + (cells.take i).count k
  | 0, _ => by simp [st]
  | i + 1, hi => by
    rw [st_succ, Arith.Reads.slot_count_read, st_count cells s k i (by omega),
      List.take_add_one, List.count_append]
    have e : cells.getD i 0 = cells[i] := by simp [List.getD_eq_getElem?_getD, show i < cells.length by omega]
    rw [e, List.getElem?_eq_getElem (show i < cells.length by omega)]
    by_cases hk : k = cells[i]
    · simp [hk, Nat.add_assoc]
    · simp [hk, Ne.symm hk]

/-- An `at`'s cell lies below `MAX_CELLS`. -/
theorem cellAt_lt {b o c : Nat} (h : cellAt b o = .ok c) : c < maxCells := by
  unfold cellAt ProverAsm.Model.Execute.runAt at h
  split_ifs at h with h1
  cases h
  omega

/-- Every element of a `mapM`'s result satisfies what each of `f`'s results does. -/
theorem mapM_ok_all {α β ε : Type} {f : α → Except ε β} {P : β → Prop}
    (hf : ∀ a b, f a = .ok b → P b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∀ x ∈ l', P x
  | [], l', h, x, hx => by cases h; cases hx
  | a :: as, l', h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    rcases ha : f a with e | b <;> rw [ha] at h
    · cases h
    dsimp only at h
    rcases has : as.mapM f with e | bs <;> rw [has] at h
    · cases h
    cases h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hf a _ ha
    · exact mapM_ok_all hf has x hx

/-- **The op's cells**: 17, each below `MAX_CELLS`, each at most once per run. -/
theorem cells_facts {fp : Nat} {offsets cells : List Nat} (h : cellsE fp offsets = .ok cells) :
    cells.length = 17 ∧ (∀ x ∈ cells, x < maxCells) ∧
      ∀ k, cells.count k ≤ keccakReadRuns.length := by
  have hm := keccakCellsOf_ok (fp := fp) (offsets := offsets) h
  refine ⟨by rw [hm]; simp, mapM_ok_all (fun c b hb ↦ ?_) h,
    fun k ↦ by rw [hm]; exact keccakReads_count_le fp offsets k⟩
  have e := ProverAsm.Model.Execute.cellAt_cellAt fp (ProverAsm.Model.Execute.cellParts offsets c).1
    (ProverAsm.Model.Execute.cellParts offsets c).2
  change (cellAt fp (ProverAsm.Model.Execute.cellParts offsets c).1 >>= fun a ↦
    cellAt a (ProverAsm.Model.Execute.cellParts offsets c).2) = _ at hb
  rw [e] at hb
  exact cellAt_lt hb

/-- **The counts' room before each read and after the last**: each cell's count one below
`2^32`, from `Side.room`. -/
theorem fit_st {fp : Nat} {offsets cells : List Nat} (h : cellsE fp offsets = .ok cells)
    {s : SegMem GPow} (hroom : CountsFit cellBumps s) {i : Nat} (hi : i ≤ 17) :
    CountsFit 1 (st cells s i) := fun k ↦ by
  obtain ⟨hl, -, hc⟩ := cells_facts h
  rw [st_count cells s k i (by omega)]
  have h1 : (cells.take i).count k ≤ cells.count k := (List.take_sublist i cells).count_le k
  have h2 := hc k
  have h3 := hroom k
  have h4 := keccak_le_cellBumps
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
