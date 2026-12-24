module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsSpec
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsDrain
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsGroups
public import ProverAsm.Runtime.Mono

/-!
# `step_sums`' `BitFold`s dispatch: the site's contracts from the trampoline's (x86-64)

The trampoline's contract (`FoldsTrampSpec`: an `AllocJobSpecAlloc`, stopping only on an allocation
failure, from the job's invariant `FoldsInv`, with the effect `FoldsLayout.eff` and the blocks'
shape `FoldsLayout.Bk`) gives the site's contract on all the tasks, `foldsInlineSpec`
(`FoldsInlineSpec`).

The effect writes fixed bytes (`ByteWr`, `runWrs`): task `t`'s `BitFold` words into slot `t` of the
buffer (`structWr`), and `BitFold::new`'s byte tables and nibble entries into the two blocks the
claim keeps for it (`tableWr`, `nibWr`). A claim keeps two blocks a task, of the sizes `foldBl`
gives (`Bk`), in task order. Each byte the writes cover is written by one write only, so memory there
is that write's byte (`runWrs_get`), and every other byte is as it was (`runWrs_out`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt off)

/-! ## Writes of fixed bytes -/

@[expose] public section

/-- A write of the `n` fixed bytes `f 0, …, f (n - 1)` from `a`. -/
structure ByteWr where
  a : BitVec 64
  n : Nat
  f : Nat → UInt8

/-- The writes, one after the other. -/
def runWrs (ws : List ByteWr) (d : DataMem) : DataMem :=
  ws.foldl (fun d w ↦ writeBytes d w.a w.f w.n) d

end

public section

theorem runWrs_cons (w : ByteWr) (ws : List ByteWr) (d : DataMem) :
    runWrs (w :: ws) d = runWrs ws (writeBytes d w.a w.f w.n) := rfl

theorem runWrs_append (l r : List ByteWr) (d : DataMem) :
    runWrs (l ++ r) d = runWrs r (runWrs l d) := by
  simp only [runWrs, List.foldl_append]

/-- A byte no write covers is as it was. -/
theorem runWrs_out {ws : List ByteWr} (hn : ∀ w ∈ ws, w.n ≤ 2 ^ 64) {p : BitVec 64}
    (hp : ∀ w ∈ ws, ¬ InRange w.a w.n p) (d : DataMem) : (runWrs ws d).get? p = d.get? p := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih =>
    rw [runWrs_cons, ih (fun w' h ↦ hn w' (.tail _ h)) (fun w' h ↦ hp w' (.tail _ h)),
      get?_writeBytes _ _ _ _ _ (hn w (.head _)),
      ite_eq_right (show ¬ (p - w.a).toNat < w.n from hp w (.head _))]

/-- **A byte the writes cover, each with the byte `v`, reads `v`.** -/
theorem runWrs_get {ws : List ByteWr} (hn : ∀ w ∈ ws, w.n ≤ 2 ^ 64) {p : BitVec 64} {v : UInt8}
    (hc : ∃ w ∈ ws, InRange w.a w.n p)
    (hv : ∀ w ∈ ws, InRange w.a w.n p → w.f (p - w.a).toNat = v) (d : DataMem) :
    (runWrs ws d).get? p = some v := by
  induction ws generalizing d with
  | nil => simp at hc
  | cons w ws ih =>
    rw [runWrs_cons]
    by_cases h : ∃ w' ∈ ws, InRange w'.a w'.n p
    · exact ih (fun w' h' ↦ hn w' (.tail _ h')) h (fun w' h' ↦ hv w' (.tail _ h')) _
    · have h' : ∀ w' ∈ ws, ¬ InRange w'.a w'.n p := fun w' hw' hin ↦ h ⟨w', hw', hin⟩
      have hw : InRange w.a w.n p := by
        obtain ⟨w', hw', hin⟩ := hc
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact hin
        · exact absurd hin (h' w' hw')
      rw [runWrs_out (fun w' h' ↦ hn w' (.tail _ h')) h',
        get?_writeBytes _ _ _ _ _ (hn w (.head _)), ite_eq_left (show (p - w.a).toNat < w.n from hw),
        hv w (.head _) hw]

/-- **The one write of a byte**: where every write covering a byte of `w` is `w`, the writes leave
`w`'s byte there. -/
theorem runWrs_one {ws : List ByteWr} (hn : ∀ w ∈ ws, w.n ≤ 2 ^ 64) {w : ByteWr} (hw : w ∈ ws)
    (hu : ∀ w' ∈ ws, ∀ p, InRange w.a w.n p → InRange w'.a w'.n p → w' = w) {k : Nat}
    (hk : k < w.n) (d : DataMem) : (runWrs ws d).get? (w.a + BitVec.ofNat 64 k) = some (w.f k) := by
  have hk64 : k < 2 ^ 64 := lt_of_lt_of_le hk (hn w hw)
  have hsub : (w.a + BitVec.ofNat 64 k - w.a).toNat = k := by
    rw [BitVec.add_comm w.a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have hin : InRange w.a w.n (w.a + BitVec.ofNat 64 k) := by
    unfold InRange
    rw [hsub]
    exact hk
  refine runWrs_get hn ⟨w, hw, hin⟩ (fun w' hw' h' ↦ ?_) d
  rw [hu w' hw' _ hin h', hsub]

/-- The claims' writes, one claim after the other. -/
theorem runClaims_runWrs (ws : Claim → List ByteWr) (l : List Claim) (d : DataMem) :
    runClaims (fun c ↦ runWrs (ws c)) l d = runWrs (l.flatMap ws) d := by
  induction l generalizing d with
  | nil => rfl
  | cons c l ih =>
    show runClaims _ l (runWrs (ws c) d) = _
    rw [ih, List.flatMap_cons, runWrs_append]

/-- Two runs apart, neither wrapping around, share no byte. -/
theorem not_both_of_apart {a b p : BitVec 64} {n n' : Nat} (hab : Apart a n b n')
    (ha : NoWrap a n) (hb : NoWrap b n') (h1 : InRange a n p) (h2 : InRange b n' p) : False := by
  unfold Apart at hab
  unfold NoWrap at ha hb
  unfold InRange at h1 h2
  bv_omega

end

/-! ## Two blocks a task -/

public section

theorem pair_length {α : Type} (x y : Nat → α) :
    ∀ m, ((List.range m).flatMap fun t ↦ [x t, y t]).length = 2 * m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, pair_length x y m]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    omega

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.flatMap_cons, h x (.head _), ih fun u hu ↦ h u (.tail _ hu)]

/-- Task `i`'s two entries of a list of two entries a task. -/
theorem pair_getD {α : Type} (x y : Nat → α) (z : α) :
    ∀ m i, i < m → ((List.range m).flatMap fun t ↦ [x t, y t]).getD (2 * i) z = x i ∧
      ((List.range m).flatMap fun t ↦ [x t, y t]).getD (2 * i + 1) z = y i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    have hl := pair_length x y m
    rw [List.range_succ, List.flatMap_append]
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h | rfl
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have := pair_getD x y z m i h
      simp only [List.getD_eq_getElem?_getD] at this
      exact this
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
      simp

theorem mem_pair {α : Type} {x y : Nat → α} {m : Nat} {u : α} :
    u ∈ ((List.range m).flatMap fun t ↦ [x t, y t]) ↔ ∃ t < m, u = x t ∨ u = y t := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]

/-- **Two entries of different tasks, or a task's two, are related** when the list of two entries a
task is pairwise related. -/
theorem pair_rel {α : Type} {R : α → α → Prop} (hR : ∀ u v, R u v → R v u) {x y : Nat → α}
    {m : Nat} (h : ((List.range m).flatMap fun t ↦ [x t, y t]).Pairwise R) :
    (∀ t < m, R (x t) (y t)) ∧ ∀ t t', t < m → t' < m → t ≠ t' →
      ∀ u ∈ [x t, y t], ∀ v ∈ [x t', y t'], R u v := by
  obtain ⟨h1, h2⟩ := List.pairwise_flatMap.mp h
  refine ⟨fun t ht ↦ ?_, fun t t' ht ht' hne u hu v hv ↦ ?_⟩
  · have := h1 t (List.mem_range.mpr ht)
    simpa using this
  · have hp := List.pairwise_iff_getElem.mp h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hp t t' (by simp; omega) (by simp; omega) hlt
      simp only [List.getElem_range] at this
      exact this u hu v hv
    · have := hp t' t (by simp; omega) (by simp; omega) hlt
      simp only [List.getElem_range] at this
      exact hR _ _ (this v hv u hu)

end

/-! ## The job's effect -/

namespace FoldsLayout

@[expose] public section

variable (y : FoldsLayout)

/-- Task `t`'s row: its group's weights. -/
def rowAt (t : Nat) : Array LeanVM.Parameters.E := y.row (y.gs.getD t (0, []))

/-- Task `t`'s bytes a row (`BitFold::new`'s `n_chunks`). -/
def nc (t : Nat) : Nat := (y.rowAt t).size / 8

/-- Task `t`'s `BitFold`'s seven words, with the blocks `T` and `N`. -/
def word (t : Nat) (T N : BitVec 64) : Nat → Nat
  | 1 => T.toNat
  | 3 => 24 * y.nc t
  | 4 => N.toNat
  | 5 => 24 * y.nc t
  | _ => y.nc t

/-- Task `t`'s `BitFold` into slot `t`. -/
def structWr (t : Nat) (T N : BitVec 64) : ByteWr :=
  ⟨y.buf + BitVec.ofNat 64 (56 * t), 56,
    fun i ↦ (LeanVM.Protocol.KeccakHash.wordBytes (y.word t T N (i / 8)).toUInt64).getD (i % 8) 0⟩

/-- Task `t`'s byte tables into the block `T`, `6216` bytes a table. -/
def tableWr (t : Nat) (T : BitVec 64) : ByteWr :=
  ⟨T, 6216 * y.nc t, fun i ↦ (LeanVM.Parameters.E.toBytes
    ((ProverAsm.Mle.bitFoldNew (y.rowAt t)).tables (i / 6216) (i % 6216 / 24))).getD (i % 24) 0⟩

/-- Task `t`'s nibble entries into the block `N`, `64` bytes an entry. -/
def nibWr (t : Nat) (N : BitVec 64) : ByteWr :=
  ⟨N, 64 * (24 * y.nc t),
    fun i ↦ (ProverAsm.Mle.bitFoldNew (y.rowAt t)).nibbles (i / 64) (i % 64 / 32) (i % 32)⟩

/-- Task `t`'s writes. -/
def taskWrs (t : Nat) (T N : BitVec 64) : List ByteWr := [y.structWr t T N, y.tableWr t T, y.nibWr t N]

/-- Claim `c`'s writes, its tasks' in order, task `c.start + i` with the blocks `2 i` and `2 i + 1`
of `bs`. -/
def claimWrs (c : Claim) (bs : List (BitVec 64 × Nat)) : List ByteWr :=
  (List.range (c.stop - c.start)).flatMap fun i ↦
    y.taskWrs (c.start + i) (bs.getD (2 * i) (0, 0)).1 (bs.getD (2 * i + 1) (0, 0)).1

/-- **The job's effect**: claim `c` handed the blocks `bs` writes its tasks' `BitFold`s. -/
def eff (c : Claim) (bs : List (BitVec 64 × Nat)) : DataMem → DataMem := runWrs (y.claimWrs c bs)

/-- Task `i`'s table block at `a i`. -/
def blkT (a : Nat → BitVec 64) (i : Nat) : BitVec 64 × Nat := (a i, 6216 * y.nc i)

/-- Task `i`'s nibble block at `b i`. -/
def blkN (b : Nat → BitVec 64) (i : Nat) : BitVec 64 × Nat := (b i, 64 * (24 * y.nc i))

/-- **The blocks' shape**: claim `c` keeps two blocks a task, in task order, of the sizes
`BitFold::new` gives task `t` (`foldBl`: `6216 nc` bytes of tables, `64 · 24 nc` of nibble
entries). -/
def Bk (c : Claim) (bs : List (BitVec 64 × Nat)) : Prop :=
  ∃ a b : Nat → BitVec 64, bs = (List.range (c.stop - c.start)).flatMap fun i ↦
    [(a i, 6216 * y.nc (c.start + i)), (b i, 64 * (24 * y.nc (c.start + i)))]

end

end FoldsLayout

@[expose] public section

variable [Kraken.Labels]

/-- **The job's invariant**: the bytes the job reads as in a memory where the job's memory
(`FoldsMem`) holds, with what was mapped there mapped, and the buffer apart from what the job
reads. The claims write only the buffer and their new blocks, which hold none of the job's bytes, so
it holds before each claim. -/
def FoldsInv (y : FoldsLayout) (d : DataMem) : Prop :=
  (∃ d0, FoldsMem y d0 ∧ Kept d0 d ∧ ∀ p, FoldsR y p → d.get? p = d0.get? p) ∧
    ∀ p, InRange y.buf (56 * y.n) p → ¬ FoldsR y p

end

@[expose] public section

variable [Host]

/-- **The trampoline's contract**: on every folds job, from the invariant `FoldsInv`, a stack apart
from the job's bytes `FoldsJ`, the effect `FoldsLayout.eff` (each task's `BitFold` written into its
slot and its two new blocks) exactly, the blocks of the shape `FoldsLayout.Bk`, no heap kept across
claims; it stops only on an allocation failure (`AllocJobSpecAlloc`, decision 14(c)). The machine
proof of `foldsTramp` (`map_collect<BitFold, step_sums::{closure}>`'s `for_each` closure) is its
discharge, pending. -/
def FoldsTrampSpec (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ y : FoldsLayout, AllocJobSpecAlloc rt S T tbs off (foldsJob y) cell (FoldsInv y) (FoldsJ y)
    (fun _ _ ↦ True) y.eff (fun _ ↦ []) y.Bk

end

/-! ## The `BitFold`s from the writes -/

namespace FoldsLayout

public section

variable {y : FoldsLayout}

/-- Task `t`'s row has `1`, `2`, `4` or `8` slots of `64` weights: `8` to `64` bytes a row. -/
theorem nc_le {d : DataMem} (hm : FoldsMem y d) {t : Nat} (ht : t < y.n) :
    0 < y.nc t ∧ y.nc t ≤ 64 := by
  have hmem : y.gs.getD t (0, []) ∈ ProverAsm.Model.KeccakGkr.stepGroups y.wts := by
    rw [← hm.gs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    exact List.getElem_mem ht
  have hl := stepGroups_len hmem
  have hs : (y.rowAt t).size = 64 * (y.gs.getD t (0, [])).2.length :=
    ProverAsm.Model.KeccakGkr.size_groupRow _ _
  unfold nc
  rw [hs]
  omega

/-- A task's writes are at most `2 ^ 64` bytes each. -/
theorem taskWrs_n {d : DataMem} (hm : FoldsMem y d) {t : Nat} (ht : t < y.n) {T N : BitVec 64} :
    ∀ w ∈ y.taskWrs t T N, w.n ≤ 2 ^ 64 := by
  have := (nc_le hm ht).2
  intro w hw
  simp only [taskWrs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> simp only [structWr, tableWr, nibWr] <;> omega

/-- **Task `t`'s `BitFold`**: in memory `d'` that holds the bytes of task `t`'s writes, slot `t`
holds `BitFold::new`'s `BitFold` of its row with the blocks `T` and `N`. -/
theorem foldAt_of {d' : DataMem} {t : Nat} {T N : BitVec 64} (hnc : y.nc t ≤ 64)
    (h : ∀ w ∈ y.taskWrs t T N, ∀ k < w.n, d'.get? (w.a + BitVec.ofNat 64 k) = some (w.f k)) :
    FoldAt d' (y.buf + BitVec.ofNat 64 (56 * t)) (y.rowAt t) T N := by
  have hs := h (y.structWr t T N) (by simp [taskWrs])
  have hT := h (y.tableWr t T) (by simp [taskWrs])
  have hN := h (y.nibWr t N) (by simp [taskWrs])
  have hwb : ∀ v : Nat, (LeanVM.Protocol.KeccakHash.wordBytes v.toUInt64).length = 8 := fun v ↦ by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  -- the word `j` of the `BitFold`
  have word : ∀ j < 7, ∀ v, y.word t T N j = v → v < 2 ^ 64 →
      UsizeAt d' (y.buf + BitVec.ofNat 64 (56 * t) + BitVec.ofNat 64 (8 * j)) v :=
      fun j hj v hv hv64 ↦ by
    refine ⟨hv64, fun i hi ↦ ?_⟩
    rw [hwb] at hi
    have := hs (8 * j + i) (by simp only [structWr]; omega)
    simp only [structWr] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, show (8 * j + i) / 8 = j by omega,
      show (8 * j + i) % 8 = i by omega, hv, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hwb]; exact hi), Option.getD_some]
  have hnc' : (y.rowAt t).size / 8 ≤ 64 := hnc
  have hnc64 : y.nc t < 2 ^ 64 := by omega
  have h0 : y.buf + BitVec.ofNat 64 (56 * t) + BitVec.ofNat 64 (8 * 0) =
      y.buf + BitVec.ofNat 64 (56 * t) := by simp
  unfold FoldAt
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj v hv ↦ ?_, fun e he hh hhs i hi ↦ ?_⟩
  · have := word 0 (by decide) _ rfl hnc64; rwa [h0] at this
  · exact word 1 (by decide) _ rfl T.isLt
  · exact word 2 (by decide) _ rfl hnc64
  · exact word 3 (by decide) _ rfl (by omega)
  · exact word 4 (by decide) _ rfl N.isLt
  · exact word 5 (by decide) _ rfl (by omega)
  · exact word 6 (by decide) _ rfl hnc64
  · intro i hi
    have hl : (LeanVM.Parameters.E.toBytes
        ((ProverAsm.Mle.bitFoldNew (y.rowAt t)).tables j v)).length = 24 := SumsLayout.toBytes_length _
    rw [hl] at hi
    have hj' : j < y.nc t := hj
    have := hT (6216 * j + 24 * v + i) (by simp only [tableWr]; omega)
    simp only [tableWr] at this
    show d'.get? (T + BitVec.ofNat 64 (6216 * j + 24 * v) + BitVec.ofNat 64 i) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, this,
      show (6216 * j + 24 * v + i) / 6216 = j by omega,
      show (6216 * j + 24 * v + i) % 6216 / 24 = v by omega,
      show (6216 * j + 24 * v + i) % 24 = i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hl]; exact hi), Option.getD_some]
  · have he' : e < 24 * y.nc t := he
    have := hN (64 * e + 32 * hh + i) (by simp only [nibWr]; omega)
    simp only [nibWr] at this
    rw [show off N (64 * e + 32 * hh + i) = N + BitVec.ofNat 64 (64 * e + 32 * hh + i) from rfl,
      this, show (64 * e + 32 * hh + i) / 64 = e by omega,
      show (64 * e + 32 * hh + i) % 64 / 32 = hh by omega,
      show (64 * e + 32 * hh + i) % 32 = i by omega]

end

end FoldsLayout

/-! ## The site's contract on all the tasks -/

public section

variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}

omit [Host] in
/-- The blocks `foldsBl` gives the `BitFold`s with the blocks `a i`, `b i`: two a task, in task
order. -/
theorem foldsBl_eq (y : FoldsLayout) (a b : Nat → BitVec 64) :
    foldsBl y ((List.range y.n).map fun i ↦ (a i, b i)) =
      (List.range y.n).flatMap fun i ↦
        [(a i, 6216 * y.nc i), (b i, 64 * (24 * y.nc i))] := by
  have hz : y.gs.zip ((List.range y.n).map fun i ↦ (a i, b i)) =
      (List.range y.n).map fun i ↦ (y.gs.getD i (0, []), (a i, b i)) := by
    apply List.ext_getElem (by simp [FoldsLayout.n])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < y.gs.length from h2),
      Option.getD_some]
  rw [foldsBl, hz, List.flatMap_map]
  rfl

/-- The bytes of a block handed out during a call are memory the runtime could change at its
start. -/
theorem rtMem_of_newBlock {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} (hst : RtStep rt T tbs off σ lines σ' lines' m m')
    {b : BitVec 64 × Nat} (hb : NewBlock σ σ' T lines lines' b) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : RtMem σ T lines m.dmem p := by
  rcases hb.2.1 with hn | ⟨i, hi, rfl⟩
  · exact hst.2.2.2.2.2 b hb.1 hn p hp
  · exact .inr (.inr ⟨i, hi, hp⟩)

/-- **The trampoline on all the tasks**: `FoldsInlineSpec` from the trampoline's contract on the one
claim `[0, n)`. -/
theorem foldsInlineSpec (ht : FoldsTrampSpec rt S T tbs off cell) :
    FoldsInlineSpec rt S T tbs off cell := by
  intro σ lines y w0 m ⟨hdi, hsi, hdx, hn, hstk, h16, hdf, hcw, hw0, hm, hrt, htls, hoff, hsj, hbuf⟩
  have hnlt : y.n < 2 ^ 64 := by have := hm.buf.2; unfold NoWrap at this; omega
  have hc : ClaimOf T (foldsJob y).tasks ⟨0, y.n, w0⟩ := ⟨hn, le_refl _, hw0⟩
  refine (ht y ⟨0, y.n, w0⟩ hc σ lines m
    ⟨⟨hdi, by rw [hsi]; rfl, by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt], hstk, h16,
      hsj, hcw, ⟨⟨m.dmem, hm, fun _ h ↦ h, fun _ _ ↦ rfl⟩, hbuf⟩, trivial, hdf⟩,
      heapPre_nil, hrt, htls, hoff⟩).mono ?_
  refine fun st hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', bs, ⟨⟨d, hd, hso⟩, hsv, hdf', hhk⟩, hst, -, -, hpw, hnb, a, b, hbs⟩
  simp only [Nat.sub_zero, Nat.zero_add] at hbs
  have hbs' : bs = (List.range y.n).flatMap fun i ↦ [y.blkT a i, y.blkN b i] := hbs
  subst hd hbs'
  clear hbs
  simp only [FoldsLayout.eff] at hso
  -- the blocks
  have hbx : ∀ i < y.n, (((List.range y.n).flatMap fun i ↦ [y.blkT a i, y.blkN b i]).getD (2 * i) (0, 0)).1 = a i ∧
      (((List.range y.n).flatMap fun i ↦ [y.blkT a i, y.blkN b i]).getD (2 * i + 1) (0, 0)).1 = b i :=
    fun i hi ↦ by
      obtain ⟨e1, e2⟩ := pair_getD (y.blkT a) (y.blkN b) (0, 0) y.n i hi
      exact ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩
  have hW : (y.claimWrs ⟨0, y.n, w0⟩ ((List.range y.n).flatMap fun i ↦ [y.blkT a i, y.blkN b i])) =
      (List.range y.n).flatMap fun i ↦ y.taskWrs i (a i) (b i) := by
    unfold FoldsLayout.claimWrs
    simp only [Nat.sub_zero, Nat.zero_add]
    refine flatMap_congr' fun i hi ↦ ?_
    obtain ⟨e1, e2⟩ := hbx i (List.mem_range.mp hi)
    rw [e1, e2]
  have hmemW : ∀ w, w ∈ (List.range y.n).flatMap (fun i ↦ y.taskWrs i (a i) (b i)) ↔
      ∃ i < y.n, w ∈ y.taskWrs i (a i) (b i) := fun w ↦ by
    simp only [List.mem_flatMap, List.mem_range]
  have hnW : ∀ w ∈ (List.range y.n).flatMap (fun i ↦ y.taskWrs i (a i) (b i)), w.n ≤ 2 ^ 64 :=
    fun w hw ↦ by
      obtain ⟨i, hi, hw⟩ := (hmemW w).mp hw
      exact FoldsLayout.taskWrs_n hm hi w hw
  -- the blocks: new, apart, of no wrap, off the buffer and the stack
  have hlive : ∀ u ∈ (List.range y.n).flatMap (fun i ↦ [y.blkT a i, y.blkN b i]),
      NoWrap u.1 u.2 ∧ ∀ p, InRange u.1 u.2 p → RtMem σ T lines m.dmem p := fun u hu ↦
    ⟨(hst.1.2.1.2.2 u (hnb u hu).1).2.1, fun _ hp ↦ rtMem_of_newBlock hst (hnb u hu) hp⟩
  have hbufJ : ∀ p, InRange y.buf (56 * y.n) p → FoldsJ y p := fun p hp ↦ by
    unfold FoldsJ
    simp only [hp, or_true]
  have hbufOff : ∀ p, InRange y.buf (56 * y.n) p → ¬ RtMem σ T lines m.dmem p := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact not_rtMem (hoff _ (.inl (hbufJ _ hp))) (hm.buf.1 j hj)
  have hscrOff : ∀ p, scratch m S p → ¬ RtMem σ T lines m.dmem p := fun p hp ↦
    not_rtMem (hoff p (.inr (LibcWitness.scratch_scratchRet hp)))
      (mapped_of_scratchRet hstk (LibcWitness.scratch_scratchRet hp))
  -- slot `i` of the buffer
  have hslot : ∀ i < y.n, ∀ p, InRange (y.buf + BitVec.ofNat 64 (56 * i)) 56 p →
      InRange y.buf (56 * y.n) p := fun i hi p hp ↦ by
    have := hm.buf.2
    unfold NoWrap at this
    unfold InRange at hp ⊢
    bv_omega
  have hslot2 : ∀ i i', i < y.n → i' < y.n → ∀ p, InRange (y.buf + BitVec.ofNat 64 (56 * i)) 56 p →
      InRange (y.buf + BitVec.ofNat 64 (56 * i')) 56 p → i = i' := fun i i' hi hi' p h1 h2 ↦ by
    have hnw := hm.buf.2
    unfold NoWrap at hnw
    obtain ⟨k, hk, rfl⟩ := eq_add_of_inRange h1
    obtain ⟨k', hk', e⟩ := eq_add_of_inRange h2
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
    have e' := congrArg BitVec.toNat (add_left_cancel e)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at e'
    omega
  have hrel := pair_rel (α := BitVec 64 × Nat) (R := fun u v ↦ Apart u.1 u.2 v.1 v.2)
    (fun _ _ h ↦ by unfold Apart at h ⊢; exact h.symm) hpw
  -- every write covering a byte of task `i`'s write is that write
  have huniq : ∀ i < y.n, ∀ w ∈ y.taskWrs i (a i) (b i),
      ∀ w' ∈ (List.range y.n).flatMap (fun i ↦ y.taskWrs i (a i) (b i)),
      ∀ p, InRange w.a w.n p → InRange w'.a w'.n p → w' = w := by
    intro i hi w hw w' hw' p h1 h2
    obtain ⟨i', hi', hw'⟩ := (hmemW w').mp hw'
    have hx : ∀ j < y.n, y.blkT a j ∈ (List.range y.n).flatMap (fun i ↦ [y.blkT a i, y.blkN b i]) := fun j hj ↦
      mem_pair.mpr ⟨j, hj, .inl rfl⟩
    have hz : ∀ j < y.n, y.blkN b j ∈ (List.range y.n).flatMap (fun i ↦ [y.blkT a i, y.blkN b i]) := fun j hj ↦
      mem_pair.mpr ⟨j, hj, .inr rfl⟩
    -- a block byte is not the buffer's
    have nbx : ∀ j < y.n, InRange (a j) (6216 * y.nc j) p → ¬ InRange y.buf (56 * y.n) p :=
      fun j hj hp hb ↦ hbufOff p hb ((hlive _ (hx j hj)).2 p hp)
    have nbz : ∀ j < y.n, InRange (b j) (64 * (24 * y.nc j)) p → ¬ InRange y.buf (56 * y.n) p :=
      fun j hj hp hb ↦ hbufOff p hb ((hlive _ (hz j hj)).2 p hp)
    -- two blocks of different slots share no byte
    have nxx : ∀ j j', j < y.n → j' < y.n → j ≠ j' → InRange (a j) (6216 * y.nc j) p →
        InRange (a j') (6216 * y.nc j') p → False := fun j j' hj hj' hne h1 h2 ↦
      not_both_of_apart (hrel.2 j j' hj hj' hne (y.blkT a j) (by simp) (y.blkT a j') (by simp))
        (hlive _ (hx j hj)).1 (hlive _ (hx j' hj')).1 h1 h2
    have nzz : ∀ j j', j < y.n → j' < y.n → j ≠ j' → InRange (b j) (64 * (24 * y.nc j)) p →
        InRange (b j') (64 * (24 * y.nc j')) p → False := fun j j' hj hj' hne h1 h2 ↦
      not_both_of_apart (hrel.2 j j' hj hj' hne (y.blkN b j) (by simp) (y.blkN b j') (by simp))
        (hlive _ (hz j hj)).1 (hlive _ (hz j' hj')).1 h1 h2
    have nxz : ∀ j j', j < y.n → j' < y.n → InRange (a j) (6216 * y.nc j) p →
        InRange (b j') (64 * (24 * y.nc j')) p → False := fun j j' hj hj' h1 h2 ↦ by
      by_cases hne : j = j'
      · subst hne
        exact not_both_of_apart (hrel.1 j hj) (hlive _ (hx j hj)).1 (hlive _ (hz j hj)).1 h1 h2
      · exact not_both_of_apart (hrel.2 j j' hj hj' hne (y.blkT a j) (by simp) (y.blkN b j') (by simp))
          (hlive _ (hx j hj)).1 (hlive _ (hz j' hj')).1 h1 h2
    simp only [FoldsLayout.taskWrs, List.mem_cons, List.not_mem_nil, or_false] at hw hw'
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;>
      simp only [FoldsLayout.structWr, FoldsLayout.tableWr, FoldsLayout.nibWr] at h1 h2 ⊢
    · obtain rfl := hslot2 i' i hi' hi p h2 h1; rfl
    · exact absurd (hslot i hi p h1) (nbx i' hi' h2)
    · exact absurd (hslot i hi p h1) (nbz i' hi' h2)
    · exact absurd (hslot i' hi' p h2) (nbx i hi h1)
    · by_cases hne : i' = i
      · subst hne; rfl
      · exact (nxx i' i hi' hi hne h2 h1).elim
    · exact (nxz i i' hi hi' h1 h2).elim
    · exact absurd (hslot i' hi' p h2) (nbz i hi h1)
    · exact (nxz i' i hi' hi h2 h1).elim
    · by_cases hne : i' = i
      · subst hne; rfl
      · exact (nzz i' i hi' hi hne h2 h1).elim
  -- a byte of task `i`'s write is off the claim's frame
  have hnf : ∀ i < y.n, ∀ w ∈ y.taskWrs i (a i) (b i), ∀ p, InRange w.a w.n p →
      ¬ RtFrame S σ σ' T lines lines' m p := by
    intro i hi w hw p hp hf
    simp only [FoldsLayout.taskWrs, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hblk : ∀ u ∈ (List.range y.n).flatMap (fun i ↦ [y.blkT a i, y.blkN b i]), InRange u.1 u.2 p →
        ¬ RtFrame S σ σ' T lines lines' m p := fun u hu hp' hf' ↦ by
      rcases hf' with hs | ⟨-, hnl⟩
      · exact hscrOff p hs ((hlive u hu).2 p hp')
      · exact hnl ⟨u, (hnb u hu).1, (hnb u hu).2.1, (hnb u hu).2.2, hp'⟩
    rcases hw with rfl | rfl | rfl
    · have hb := hslot i hi p hp
      rcases hf with hs | ⟨hr, -⟩
      · exact hsj p (LibcWitness.scratch_scratchRet hs) (hbufJ p hb)
      · exact hbufOff p hb hr
    · exact hblk (y.blkT a i) (mem_pair.mpr ⟨i, hi, .inl rfl⟩) hp hf
    · exact hblk (y.blkN b i) (mem_pair.mpr ⟨i, hi, .inr rfl⟩) hp hf
  rw [hW] at hso
  have hfold : ∀ i < y.n, FoldAt st.data.dmem (y.buf + BitVec.ofNat 64 (56 * i)) (y.rowAt i) (a i) (b i) :=
    fun i hi ↦ FoldsLayout.foldAt_of (FoldsLayout.nc_le hm hi).2 fun w hw k hk ↦ by
      have hin : InRange w.a w.n (w.a + BitVec.ofNat 64 k) := by
        have := FoldsLayout.taskWrs_n hm hi w hw
        unfold InRange
        rw [BitVec.add_comm w.a, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hk
      rw [hso _ (hnf i hi w hw _ hin)]
      exact runWrs_one hnW ((hmemW w).mpr ⟨i, hi, hw⟩)
        (fun w' hw' p h1 h2 ↦ huniq i hi w hw w' hw' p h1 h2) hk _
  have htn : ∀ i < y.n, ((List.range y.n).map fun i ↦ (a i, b i)).getD i (0, 0) = (a i, b i) :=
    fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
  refine ⟨hpc, hsp, hsv, hdf', σ', lines', (List.range y.n).map fun i ↦ (a i, b i), by simp, hst,
    fun i hi ↦ by rw [htn i hi]; exact ⟨hfold i hi, (FoldsLayout.nc_le hm hi).1⟩, ?_, ?_,
    fun q hq ↦ ?_, hhk⟩
  · -- the blocks are new
    rw [foldsBl_eq]
    exact fun u hu ↦ hnb u hu
  · rw [foldsBl_eq]
    exact hpw
  · -- memory elsewhere
    simp only [not_or] at hq
    obtain ⟨hq1, -, hq3, hq4⟩ := hq
    rw [hso q fun hf ↦ by
      rcases hf with hs | ⟨hr, -⟩
      exacts [hq1 hs, hq4 hr]]
    refine runWrs_out hnW (fun w hw hin ↦ ?_) _
    obtain ⟨i, hi, hw⟩ := (hmemW w).mp hw
    simp only [FoldsLayout.taskWrs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hq3 (hslot i hi q hin)
    · exact hq4 ((hlive (y.blkT a i) (mem_pair.mpr ⟨i, hi, .inl rfl⟩)).2 q hin)
    · exact hq4 ((hlive (y.blkN b i) (mem_pair.mpr ⟨i, hi, .inr rfl⟩)).2 q hin)

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.foldsInlineSpec

end ProverX64V3Clmul.KeccakGkr.Prove
