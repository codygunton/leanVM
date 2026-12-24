module

public import ProverAsm.Layout.X64.Build.S4Bufs

/-!
# The small memory's fill in memory

`fillMemorySmall` writes each cell's four values through the memory's four windows (`writeCell`). `bufsAt_writeCell`:
the buffers hold `writeCell`'s after a step that writes the cell's four slots (`hnew`) and keeps every other written
slot (`hold`). `memPre i` is the buffers after the first `i` cells, `fillMemorySmall`'s at the memory's length.
-/

namespace ProverAsm.Layout.X64.Build

open ProverAsm.Model.Witness.Columns (Buf Win Bufs Cell cellValues writeCell fillMemorySmall fold_inv gPowers)
open ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open LeanVM.Parameters (K)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks)

@[expose] public section

/-- **The buffers after a cell's four writes**: each of the cell's slots in bounds holds its value (`hnew`), every
other written slot keeps its word (`hold`). -/
theorem bufsAt_writeCell {d d' : DataMem} {ba : BufAddrs} {b : Bufs} {wins : Array Win} {gpow : Array K}
    {page : Option (Array Cell)} {i : Nat} (hb : BufsAt d ba b)
    (hnew : ∀ c (hc : c < 4), (wins.getD c Win.empty).off + i < b.len (wins.getD c Win.empty).buf →
      KsAt d' (off (ba.at (wins.getD c Win.empty).buf) (8 * ((wins.getD c Win.empty).off + i)))
        [(cellValues gpow page i)[c]])
    (hold : ∀ buf j v, b.get buf j = some v →
      (∀ c < 4, ¬ (buf = (wins.getD c Win.empty).buf ∧ j = (wins.getD c Win.empty).off + i)) →
      KsAt d (off (ba.at buf) (8 * j)) [v] → KsAt d' (off (ba.at buf) (8 * j)) [v]) :
    BufsAt d' ba (writeCell b wins gpow page i) := by
  refine bufsAt_iff.2 ?_
  unfold writeCell
  have key := fold_inv (fun k (b' : Bufs) => (∀ buf, b'.len buf = b.len buf) ∧ ∀ buf j v, b'.get buf j = some v →
      (∀ c, k ≤ c → c < 4 → ¬ (buf = (wins.getD c Win.empty).buf ∧ j = (wins.getD c Win.empty).off + i)) →
      KsAt d' (off (ba.at buf) (8 * j)) [v]) 4
    (fun c hc b => b.write (wins.getD c Win.empty) i (cellValues gpow page i)[c]) b
    ⟨fun _ => rfl, fun buf j v h hn => hold buf j v h (fun c hc => hn c (Nat.zero_le _) hc)
      (bufsAt_iff.1 hb buf j v h)⟩
    (fun k hk a ⟨hl, ha⟩ => ⟨fun buf => (Bufs.len_write _ _ _ _ buf).trans (hl buf), fun buf j v h hn => by
      rw [Bufs.get_write] at h
      split_ifs at h with hw
      · cases h
        obtain ⟨rfl, rfl, hj⟩ := hw
        exact hnew k hk (by rw [← hl]; exact hj)
      · refine ha buf j v h fun c h1 h2 => ?_
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact fun ⟨e1, e2⟩ => hw ⟨e1, e2, get_lt h⟩
        · exact hn c h1 h2⟩)
  exact fun buf j v h => key.2 buf j v h fun c h1 h2 => absurd h2 (by omega)

/-- The buffers' lengths after a cell's writes. -/
theorem len_writeCell (b : Bufs) (wins : Array Win) (gpow : Array K) (page : Option (Array Cell)) (i : Nat)
    (buf : Buf) : (writeCell b wins gpow page i).len buf = b.len buf := by
  unfold writeCell
  exact fold_inv (fun _ (b' : Bufs) => b'.len buf = b.len buf) 4 _ b rfl
    fun _ _ a ha => (Bufs.len_write _ _ _ _ buf).trans ha

/-- **The small fill's buffers after `i` cells**, from `b`, page `0` of the memory read. -/
def memPre (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory) (i : Nat) :
    Bufs :=
  Nat.fold i (fun j _ b ↦ writeCell b wins gpow (mem.page 0) j) b

theorem memPre_zero (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory) :
    memPre b wins gpow mem 0 = b := by
  simp [memPre]

theorem memPre_succ (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (i : Nat) : memPre b wins gpow mem (i + 1) = writeCell (memPre b wins gpow mem i) wins gpow (mem.page 0) i := by
  unfold memPre
  rw [Nat.fold_succ]

theorem memPre_len (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory) :
    memPre b wins gpow mem mem.len = fillMemorySmall b wins gpow mem := rfl

theorem len_memPre (b : Bufs) (wins : Array Win) (gpow : Array K) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (i : Nat) (buf : Buf) : (memPre b wins gpow mem i).len buf = b.len buf := by
  induction i with
  | zero => rw [memPre_zero]
  | succ i ih => rw [memPre_succ, len_writeCell, ih]

/-- A cell's writes keep the buffers' sizes. -/
theorem writeCell_sizes (b : Bufs) (wins : Array Win) (gpow : Array K) (page : Option (Array Cell)) (i : Nat) :
    (∀ buf, (writeCell b wins gpow page i).len buf = b.len buf) ∧
      (writeCell b wins gpow page i).words.size = b.words.size ∧
      (writeCell b wins gpow page i).inputs.size = b.inputs.size := by
  unfold writeCell
  exact fold_inv (fun _ (a : Bufs) => (∀ buf, a.len buf = b.len buf) ∧ a.words.size = b.words.size ∧
      a.inputs.size = b.inputs.size) 4 _ b ⟨fun _ => rfl, rfl, rfl⟩ fun _ _ a ha =>
    ⟨fun buf => (Bufs.len_write _ _ _ _ buf).trans (ha.1 buf),
      (Bufs.sizes_write _ _ _ _).1.trans ha.2.1, (Bufs.sizes_write _ _ _ _).2.trans ha.2.2⟩

/-- A cell's writes keep the buffers' blocks. -/
theorem blocks_writeCell (ba : BufAddrs) (b : Bufs) (wins : Array Win) (gpow : Array K) (page : Option (Array Cell))
    (i : Nat) : ba.blocks (writeCell b wins gpow page i) = ba.blocks b := by
  obtain ⟨hl, hw, hi⟩ := writeCell_sizes b wins gpow page i
  have hq : (writeCell b wins gpow page i).q.size = b.q.size := hl .stack
  have hw' : ∀ w, ((writeCell b wins gpow page i).words.getD w #[]).size = (b.words.getD w #[]).size :=
    fun w => hl (.word w)
  have hi' : ∀ v, ((writeCell b wins gpow page i).inputs.getD v #[]).size = (b.inputs.getD v #[]).size :=
    fun v => hl (.input v)
  simp only [BufAddrs.blocks, hq, hw, hi, hw', hi']

theorem blocks_memPre (ba : BufAddrs) (b : Bufs) (wins : Array Win) (gpow : Array K)
    (mem : ProverAsm.Model.Witness.Columns.Memory) (i : Nat) : ba.blocks (memPre b wins gpow mem i) = ba.blocks b := by
  induction i with
  | zero => rw [memPre_zero]
  | succ i ih => rw [memPre_succ, blocks_writeCell, ih]

section
variable [Kraken.Labels] {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {m0 : MachineData}

/-- The slot of window `c` at cell `i`, 8 bytes. -/
abbrev slot4At (ba : BufAddrs) (wins : Array Win) (c i : Nat) : BitVec 64 :=
  ba.at (wins.getD c Win.empty).buf + BitVec.ofNat 64 (8 * ((wins.getD c Win.empty).off + i))

/-- **S4's buffers across a cell's writes**, from `σ` in `d` to `σ'` in `d'`: the blocks handed out kept, each of the
cell's four slots in bounds holding its value, the other bytes of the blocks handed out kept. -/
theorem Bufs4.cell {ba : BufAddrs} {b : Bufs} {wins : Array Win} {gpow : Array K} {page : Option (Array Cell)}
    {i : Nat} {g : Nat → BitVec 64} {σ σ' : RtState} {d d' : MachineData}
    (h : Bufs4 σs T sc tk m0 ba b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    (hfr : ∀ x, FreshB σs T sc tk σ m0 x d → FreshB σs T sc tk σ' m0 x d')
    (hnew : ∀ c (hc : c < 4), (wins.getD c Win.empty).off + i < b.len (wins.getD c Win.empty).buf →
      KsAt d'.dmem (off (ba.at (wins.getD c Win.empty).buf) (8 * ((wins.getD c Win.empty).off + i)))
        [(cellValues gpow page i)[c]])
    (hsame : ∀ x, FreshB σs T sc tk σ m0 x d → ∀ j < x.2,
      (∀ c < 4, (wins.getD c Win.empty).off + i < b.len (wins.getD c Win.empty).buf →
        ¬ InRange (slot4At ba wins c i) 8 (x.1 + BitVec.ofNat 64 j)) →
      d'.dmem.get? (x.1 + BitVec.ofNat 64 j) = d.dmem.get? (x.1 + BitVec.ofNat 64 j))
    (hgp : ∀ x, FreshB σs T sc tk σ m0 x d → x ∉ gPowBlocks d.dmem → x ∉ gPowBlocks d'.dmem) :
    Bufs4 σs T sc tk m0 ba (writeCell b wins gpow page i) wins g σ' d' := by
  obtain ⟨hf, hwl, hpw, hwa, hba, hng, hgb, hgw⟩ := h
  obtain ⟨hpw0, hpw1⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
  -- a slot of the cell lies in its buffer's block, a nonempty one
  have slotIn : ∀ c < 4, (wins.getD c Win.empty).off + i < b.len (wins.getD c Win.empty).buf → ∀ q,
      InRange (slot4At ba wins c i) 8 q →
        InRange (ba.at (wins.getD c Win.empty).buf) (8 * b.len (wins.getD c Win.empty).buf) q ∧
          (ba.at (wins.getD c Win.empty).buf, 8 * b.len (wins.getD c Win.empty).buf) ∈ ba.blocks b ∧
          0 < 8 * b.len (wins.getD c Win.empty).buf := fun c _ hl q hq => by
    have hpos : 0 < b.len (wins.getD c Win.empty).buf := by omega
    have hmem := List.mem_of_getElem? (blocks_get ba hpos)
    have hnw : NoWrap (ba.at (wins.getD c Win.empty).buf) (8 * b.len (wins.getD c Win.empty).buf) :=
      (hf _ hmem (by omega)).1.2.2.2.1
    obtain ⟨j, hj, hqe⟩ := inRange_eq hq
    subst hqe
    refine ⟨?_, hmem, by omega⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold NoWrap at hnw
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [blocks_writeCell]
    exact fun x hx hp => hfr x (hf x hx hp)
  · rw [(writeCell_sizes b wins gpow page i).1]
    exact hwl c hc
  · rw [blocks_writeCell]
    exact hpw
  · refine winsAt_agree hwa fun j hj => hsame _ hW j hj fun c hc hl hq => ?_
    obtain ⟨hin, hmem, hpos⟩ := slotIn c hc hl _ hq
    exact hpw0 _ hmem _ (inR _ hj) hin
  · refine bufsAt_writeCell hba (fun c hc hl => hnew c hc hl) fun buf j v hget hnc hk => ?_
    have hj := get_lt hget
    have hpos : 0 < b.len buf := by omega
    have hmem := List.mem_of_getElem? (blocks_get ba hpos)
    have hfb := hf _ hmem (by omega)
    have hnw : NoWrap (ba.at buf) (8 * b.len buf) := hfb.1.2.2.2.1
    refine ksAt_agree hk fun u hu => ?_
    simp only [List.length_singleton] at hu
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hsame _ hfb _ (by omega) fun c hc hl hq => ?_
    obtain ⟨hin, hmem', hpos'⟩ := slotIn c hc hl _ hq
    by_cases hb : (wins.getD c Win.empty).buf = buf
    · subst hb
      have hne : j ≠ (wins.getD c Win.empty).off + i := fun e => hnc c hc ⟨rfl, e⟩
      unfold NoWrap at hnw
      have hs : (slot4At ba wins c i).toNat = (ba.at (wins.getD c Win.empty).buf).toNat +
          8 * ((wins.getD c Win.empty).off + i) := toNat_add_ofNat _ _ (by omega)
      dsimp only at hq
      rw [inRange_iff (by rw [hs]; omega), hs, toNat_add_ofNat _ _ (by omega)] at hq
      omega
    · exact bufs_apart hpw1 hb (by omega) hpos hin (inR _ (by omega))
  · rw [blocks_writeCell]
    exact fun x hx hp => hgp x (hf x hx hp) (hng x hx hp)
  · rw [blocks_writeCell]
    exact hgb
  · exact Or.imp_right (fun hx => ⟨hfr _ hx.1, hgp _ hx.1 hx.2.1, hx.2.2⟩) hgw

end

end

end ProverAsm.Layout.X64.Build
