module

public import ProverX64V3Clmul.Shim.ProveExec.Link
public import ProverAsm.Contract.Prove.RunRepr
import ProverAsm.Heavy

/-!
# What the head of `cpu::prove_execution` reads of a run, from `ExecRepr`'s instance

- `headRepr_run`: `HeadRepr` of `runRepr32`: the words, the trace's rows and the blocks that the head's frees read.
- `execAt_of_runAt`: what a writer of the run owes for `runRepr32`, the bytes (`RunAt32`) and the blocks apart.
- `memLen_word`, `rows_word`: the words of the run that `layout_of`'s fragment takes, the memory's length and the six
tables' row counts, are the run's; `layoutPre_sizes` gives `LayoutPre`'s two clauses on them from the run's own bounds.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.SlotDrop (upTo)
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Trace (RowsOk CapOk szOf runAll runAllM ra rsz ncOf cpOf runAll_eq szOf_mem runAll_perm
  mem_upTo ownedBlock_ne wordOf_of_usizeAt keys_ne pos_of_mem_traceBlocks)
open ProverX64V3Clmul.Shim.Drop.Hints (ups)
open NativeRustcX64.Sym (addr_add)

@[expose] public section

/-- The rows of a run's six tables, in the order of `cpu::trace::Trace`. -/
def rowCounts (t : RunTrace) : List Nat :=
  [t.rows.xor.size, t.rows.mul.size, t.rows.set.size, t.rows.deref.size, t.rows.jump.size, t.rows.keccak.size]

end

public section

/-- `RowsOk` with the sizes of the trace's own blocks, at distinct addresses. -/
theorem rowsOk_szOf {d : DataMem} {T : BitVec 64} (hcap : CapOk d T)
    (hk : (traceBlocks d T).Pairwise fun b b' ↦ b.1 ≠ b'.1) : RowsOk (szOf (traceBlocks d T)) d T := by
  refine ⟨hcap, fun j hj hpos ↦ ?_⟩
  have hle := (hcap j hj).1
  have h0 : wordOf d (ra T j) 8 ≠ 0 := by unfold ncOf at hpos hle; omega
  have hmem : (cpOf d (ra T j), 24 * wordOf d (ra T j) 8) ∈ runAllM d T :=
    List.mem_append_left _ (mem_upTo hj (List.mem_append_right _
      (by rw [ownedBlock_ne h0]; exact List.mem_singleton_self _)))
  have e := szOf_mem hk ((runAll_perm _ _).subset hmem)
  dsimp only at e
  rw [e]
  exact Nat.mul_le_mul_left _ hle

/-- A trace's chunks are within their `Vec`s' capacities. -/
theorem capOk_of_body {d : DataMem} {T : BitVec 64} {t : RunTrace} (h : TraceBody32 d T t) : CapOk d T := by
  have hv : ∀ {α : Type} {sz : Nat} {f : DataMem → BitVec 64 → α → Prop} {a : BitVec 64} {rows : Array α},
      RowsBody sz f d a rows → ncOf d a ≤ wordOf d a 8 ∧ ncOf d a < 2 ^ 64 := by
    intro α sz f a rows hr
    obtain ⟨-, cp, nc, ⟨cap, h0, -, h2, hle, -⟩, -⟩ := hr
    rw [ncOf, wordOf_of_usizeAt h0, wordOf_of_usizeAt h2]
    exact ⟨hle, h2.1⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h
  intro j hj
  match j, hj with
  | 0, _ => exact hv h0
  | 1, _ => exact hv h1
  | 2, _ => exact hv h2
  | 3, _ => exact hv h3
  | 4, _ => exact hv h4
  | 5, _ => exact hv h5

/-- **What the head reads of a run and its lanes** is what `runRepr32` says that they hold. -/
theorem headRepr_run (Block : Type) : HeadRepr (runRepr32 Block) := by
  rintro d ea v e ks ebl kbl ⟨g, h, hebl, hkeys⟩ ⟨-, -, -, hkbl⟩ hnd
  have hk : (traceBlocks d (off ea 56)).Pairwise fun b b' ↦ b.1 ≠ b'.1 := by
    rw [hebl] at hkeys
    exact (List.pairwise_append.mp hkeys).2.1
  have hrun : runAll (szOf (traceBlocks d (off ea 56))) d (off ea 56) = runAllM d (off ea 56) :=
    runAll_eq fun _ hb ↦ szOf_mem hk ((runAll_perm _ _).subset hb)
  let a : RunMem := ⟨g.pages, e.mem.pages, g.pagesBuf, g.pagesCap, g.urBuf, g.urCap, e.unconstrainedReads.length,
    BitVec.ofNat 64 (fieldOf d v 1), fieldOf d v 0⟩
  have hgiven : a.given (szOf (traceBlocks d (off ea 56))) d ea =
      kbl ++ (g.blocks e.mem.pages ++ runAllM d (off ea 56)) := by
    unfold RunMem.given
    rw [hrun, hkbl]
    have e1 : ups a.pg a.np = g.pageBlocks e.mem.pages := (List.map_eq_flatMap ..).symm
    rw [e1]
    unfold RunPtrs.blocks
    simp only [List.append_assoc]
    rfl
  have hperm : (a.given (szOf (traceBlocks d (off ea 56))) d ea).Perm (ebl ++ kbl) := by
    rw [hgiven, hebl]
    exact List.perm_append_comm.trans ((runAll_perm d (off ea 56)).append_left _ |>.append_right _)
  refine ⟨a, szOf (traceBlocks d (off ea 56)), ?_, rowsOk_szOf (capOk_of_body h.trace) hk, rfl, fun b ↦ hperm.mem_iff,
    hperm.nodup_iff.mpr hnd⟩
  exact
    { pagesCap := wordOf_of_usizeAt h.pagesCap
      pagesBuf := wordOf_of_usizeAt h.pagesBuf
      np := wordOf_of_usizeAt h.np
      page := fun p hp ↦ wordOf_of_usizeAt (h.page p hp).1
      le := h.npLe
      urCap := wordOf_of_usizeAt h.urCap
      urBuf := wordOf_of_usizeAt h.urBuf
      urLen := wordOf_of_usizeAt h.urLen
      lanesCap := by
        show wordOf d v 8 = wordOf d (v + BitVec.ofNat 64 (8 * 0)) 8
        rw [Nat.mul_zero, BitVec.add_zero]
      lanesBuf := by
        show wordOf d (off v 8) 8 = (BitVec.ofNat 64 (wordOf d (v + BitVec.ofNat 64 (8 * 1)) 8)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Runtime.wordOf_lt_pow _ _ 8)] }

section
variable {Block : Type} {d : DataMem} {ea : BitVec 64} {bl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)}

/-- **A run in memory whose blocks are pairwise apart, as live blocks are, is `runRepr32`'s.** -/
theorem execAt_of_runAt {g : RunPtrs} (h : RunAt32 d ea e g)
    (hap : (runBlocks d ea e g).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) :
    (runRepr32 Block).execAt d ea e (runBlocks d ea e g) := by
  refine ⟨g, h, rfl, keys_ne (fun b hb ↦ ?_) hap⟩
  unfold runBlocks RunPtrs.blocks RunPtrs.pageBlocks at hb
  simp only [List.mem_append, List.mem_map] at hb
  rcases hb with ((⟨_, -, rfl⟩ | hb) | hb) | hb
  · exact Nat.succ_pos _
  · split at hb
    · cases hb
    · rw [List.mem_singleton] at hb; subst hb; show 0 < 8 * _; omega
  · split at hb
    · cases hb
    · rw [List.mem_singleton] at hb; subst hb; show 0 < 4 * _; omega
  · exact pos_of_mem_traceBlocks hb

/-- The word that `layout_of`'s fragment reads as the memory's length. -/
theorem memLen_word (h : (runRepr32 Block).execAt d ea e bl) : wordOf d (off ea 24) 8 = e.mem.len := by
  obtain ⟨g, h, -⟩ := h
  exact wordOf_of_usizeAt h.memLen

/-- The words that `layout_of`'s fragment reads as the tables' row counts. -/
theorem rows_word (h : (runRepr32 Block).execAt d ea e bl) :
    ∀ t < 6, wordOf d (off ea (80 + 32 * t)) 8 = (rowCounts e.trace).getD t 0 := by
  obtain ⟨g, h, -⟩ := h
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h.trace
  have hv : ∀ {α : Type} {sz : Nat} {f : DataMem → BitVec 64 → α → Prop} {rows : Array α} {o : Nat},
      RowsBody sz f d (off (off ea 56) o) rows → wordOf d (off ea (80 + o)) 8 = rows.size := by
    intro α sz f rows o hr
    have := wordOf_of_usizeAt hr.1
    rw [off, off, off, addr_add, addr_add, show 56 + (o + 24) = 80 + o by omega] at this
    exact this
  intro t ht
  match t, ht with
  | 0, _ => exact hv h0
  | 1, _ => exact hv h1
  | 2, _ => exact hv h2
  | 3, _ => exact hv h3
  | 4, _ => exact hv h4
  | 5, _ => exact hv h5

/-- `LayoutPre.memLe` and `LayoutPre.rowsLe` from the run's bounds. -/
theorem layoutPre_sizes (h : (runRepr32 Block).execAt d ea e bl) (hm : e.mem.len.log2 ≤ 32)
    (hr : ∀ n ∈ rowCounts e.trace, n ≤ 2 ^ 30) :
    (wordOf d (off ea 24) 8).log2 ≤ 32 ∧ ∀ t < 6, wordOf d (off ea (80 + 32 * t)) 8 ≤ 2 ^ 30 := by
  refine ⟨by rw [memLen_word h]; exact hm, fun t ht ↦ ?_⟩
  rw [rows_word h t ht, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show t < (rowCounts e.trace).length from ht)]
  exact hr _ (List.getElem_mem _)

end

end

#guard_axioms headRepr_run
#guard_axioms layoutPre_sizes
#guard_axioms execAt_of_runAt

end ProverX64V3Clmul.Shim.ProveExec
