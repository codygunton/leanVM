module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Model.Gkr.Products.Fold
public import ProverAsm.Model.Gkr.Products.Rounds
public import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Two.Room
import all ProverAsm.Bus.X64.Products.Two.Room
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# A folded tree's state

`fold_state`: the words of a tree's state after its fold, with the new rows and the halved runs in new buffers, are those of the folded tree. `row_values`: the values of the first folded row.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Model.Gkr (TreeOk Rep LayerState coarsen foldValue foldRowList fullT foldScalar_rep foldScalar_toList foldScalar_fields treeOk_of_fold rows_of_groups)
open ProverAsm.Bus.X64.Products.Two (usize_fw)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The buffers of a folded tree**: the new rows' and the halved runs', with the groups' as they were. -/
def foldBufs (b : TreeBufs) (q : BitVec 64) (n : Nat) (V : Buf) : TreeBufs := ⟨⟨q, n, b.gp, b.gcap, b.sp, b.scap, V.ptr⟩, V.cap⟩

end

public section

/-- **The state of a folded tree** `s'`, in the words that the code writes. -/
theorem fold_state {m0 m m' : MachineData} {o i n : Nat} {b : TreeBufs} {s s' : Layer} {T : Array E} {c : E} {q : BitVec 64} {V : Buf} (h : TreeStateAt m.dmem (gf m0 o) b s T (i + 1)) (hg : s.groups = #[])
    (hlr : s'.logicalRows = s.logicalRows / 2) (hgr : s'.groups = s.groups) (hones : s'.ones = coarsen s.ones 1) (hR : Rep s'.values (coarsen s.ones 1) (s.logicalRows / 2) ∧ fullT s'.values (s.logicalRows / 2) = foldStride 2 c (fullT s.values s.logicalRows))
    (hn : s'.values.size = n ∧ 4 ≤ n ∧ n < 2 ^ 63) (hq : q ≠ 0 ∧ q.toNat % 8 = 0) (hV : V.ptr ≠ 0 ∧ V.ptr.toNat % 8 = 0 ∧ V.cap < 2 ^ 63 ∧ (coarsen s.ones 1).length ≤ V.cap)
    (w0 : FW m0 m' o n) (w1 : FW m0 m' (o + 8) q.toNat) (w2 : FW m0 m' (o + 16) n) (w3 : FW m0 m' (o + 72) V.cap) (w4 : FW m0 m' (o + 80) V.ptr.toNat) (w5 : FW m0 m' (o + 88) (coarsen s.ones 1).length)
    (w6 : FW m0 m' (o + 96) (s.logicalRows / 2)) (hk : Ag m.dmem m'.dmem (gf m0 (o + 24)) 48) (hes : EsAt m'.dmem q s'.values.toList) (hra : RangesAt m'.dmem V.ptr (coarsen s.ones 1)) :
    TreeStateAt m'.dmem (gf m0 o) (foldBufs b q n V) s' (foldStride 2 c T) i := by
  have hk' : ∀ {u v : Nat}, 24 ≤ u → u + 8 ≤ 72 → UsizeAt m.dmem (off (gf m0 o) u) v → UsizeAt m'.dmem (off (gf m0 o) u) v := fun {u v} h1 h2 hu ↦ Ag.usize hu (by
    have := hk.part (o := u - 24) (k := 8) (by omega)
    rwa [off, ← gf_add, show o + 24 + (u - 24) = o + u by omega, gf_add] at this)
  have hrows : s.rows = s.values := rows_of_groups s hg
  have hrows' : s'.rows = s'.values := rows_of_groups s' (hgr.trans hg)
  obtain ⟨⟨-, -⟩, -, ⟨p, ⟨cp, v1, v2, v3, v4, v5, v6, v7⟩, -⟩, -, -⟩ := h.layer
  obtain ⟨-, -, b3, b4, b5, b6, -⟩ := h.bufs
  have e0 : off (gf m0 o) 0 = gf m0 o := by rw [off, BitVec.add_zero]
  have u0 := usize_fw (o := o) (i := 0) w0
  rw [e0] at u0
  have g0 : s'.groups.size = 0 := by rw [hgr, hg]; rfl
  have o2 : ∀ {x y : Nat}, off (off (gf m0 o) x) y = off (gf m0 o) (x + y) := fun {x y} ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨⟨⟨n, u0, usize_fw w1, by rw [Array.length_toList, hn.1]; exact usize_fw w2, by rw [Array.length_toList, hn.1], hn.2.2, hq.1, hq.2⟩, hes⟩, u0, ⟨p, ⟨cp, hk' (by omega) (by omega) v1, ?_, ?_, ?_, v5, v6, v7⟩, fun i hi ↦ by omega⟩,
      ⟨V.ptr, ⟨V.cap, usize_fw w3, by rw [o2]; exact usize_fw w4, by rw [o2, hones]; exact usize_fw w5, by rw [hones]; exact hV.2.2.2, hV.2.2.1, hV.1, hV.2.1⟩, by rw [hones]; exact hra⟩, by rw [hlr]; exact usize_fw w6⟩,
    ⟨u0, usize_fw w1, hk' (by omega) (by omega) b3, hk' (by omega) (by omega) b4, hk' (by omega) (by omega) b5, hk' (by omega) (by omega) b6, usize_fw w4⟩, ⟨usize_fw w3, by rw [hones]; exact hV.2.2.2⟩, ⟨by rw [g0]; exact Nat.zero_le _, h.groups.2⟩, ?_, ?_,
    fun i hi ↦ by omega, by rw [hrows', hn.1]; exact hn.2.1, fun r hr ↦ ?_⟩
  · rw [o2] at v2 ⊢; exact hk' (by omega) (by omega) v2
  · rw [o2] at v3 ⊢; rw [hgr]; exact hk' (by omega) (by omega) v3
  · rw [hgr]; exact v4
  · obtain ⟨x, h1, h2⟩ := h.spare
    exact ⟨x, hk' (by omega) (by omega) h1, h2⟩
  · exact treeOk_of_fold h.ok c hlr hones (by rw [hrows']; exact hR.1) (by rw [hrows', hrows]; exact hR.2)
  · rw [hones] at hr
    obtain ⟨-, r0, h1, -, h2⟩ := ProverAsm.Model.Gkr.mem_coarsen hr
    have := h.ends r0 h1
    rw [hlr]
    omega

/-- The blocks of a folded tree. -/
theorem fold_blocks {b : TreeBufs} {q : BitVec 64} {n : Nat} {V : Buf} (hn : 0 < n) :
    (foldBufs b q n V).blocks = (q, 24 * n) :: (([(b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)] : List (BitVec 64 × Nat)).filter (0 < ·.2) ++ V.block 16) := by
  show List.filter _ [(q, 24 * n), (b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)] ++ V.block 16 = _
  rw [List.filter_cons_of_pos (by simpa using hn)]
  rfl

/-- The blocks of a tree, its rows' and its runs' apart. -/
theorem tree_blocks {b : TreeBufs} :
    b.blocks = (Buf.mk b.vp b.vcap).block 24 ++ (([(b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)] : List (BitVec 64 × Nat)).filter (0 < ·.2) ++ (Buf.mk b.op b.ocap).block 16) := by
  show List.filter _ [(b.vp, 24 * b.vcap), (b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)] ++ _ = _
  rw [← List.append_assoc]
  congr 1
  unfold Buf.block
  by_cases h : b.vcap = 0
  · rw [List.filter_cons_of_neg (by simp [h])]; simp [h]
  · rw [List.filter_cons_of_pos (by simpa using Nat.pos_of_ne_zero h)]; simp [h]

section
variable {s : Layer} {T : Array E} {c : E}

/-- **A tree of two rows** stores one or both. -/
theorem last_size (h : TreeOk s T 1) (hg : s.groups = #[]) (h4 : 4 ≤ s.rows.size) : s.logicalRows = 2 ∧ ∃ z < 2, s.values.size = 4 + 4 * z := by
  have hr := rows_of_groups s hg
  have h1 := h.rep.1
  have h2 := h.rep.2.1
  have h3 := h.rows
  rw [hr] at h1 h2 h4
  rw [h3] at h2
  exact ⟨h3, s.values.size / 4 - 1, by omega, by omega⟩

/-- **The fold of such a tree** is one row. -/
theorem last_values (h : TreeOk s T 1) (hg : s.groups = #[]) (h4 : 4 ≤ s.rows.size) (t : Nat) : (s.foldScalar t c).values.toList = foldRowList s.values c 0 := by
  obtain ⟨hl, z, hz, hs⟩ := last_size h hg h4
  have hr := rows_of_groups s hg
  have hrep := h.rep
  rw [hr] at hrep
  rw [foldScalar_toList t c s hrep h.sorted (by omega), show (s.values.size / 4 + 1) / 2 = 1 by omega]
  rfl

/-- The pair of rows, as the closure folds it. -/
theorem last_pair (h : TreeOk s T 1) (hg : s.groups = #[]) (hs : s.values.size = 8) : (LayerState.foldedRows s.values c (coarsen s.ones 1) 0 1).toList = foldRowList s.values c 0 := by
  have hr := rows_of_groups s hg
  have hrep := h.rep
  rw [hr] at hrep
  have := h.rows
  rw [ProverAsm.Model.Gkr.foldedRows_toList hrep h.sorted (by omega) c (by omega)]
  simp [List.range']

/-- The odd row. -/
theorem last_odd (hs : s.values.size = 4) : foldRowList s.values c 0 = (List.range 4).map fun i ↦ ProverAsm.Model.Gkr.interp (s.values.getD i 0) 1 c := by
  have : ¬ 8 * 0 + 8 ≤ s.values.size := by omega
  have e : ∀ i, foldValue s.values c 0 i = ProverAsm.Model.Gkr.interp (s.values.getD i 0) 1 c := fun i ↦ by
    unfold foldValue ProverAsm.Model.Gkr.interp
    rw [ite_eq_right this, Nat.mul_zero, Nat.zero_add, mul_comm]
  unfold foldRowList
  rw [e, e, e, e]
  rfl

end

end

#guard_axioms fold_state
#guard_axioms last_values

end ProverAsm.Bus.X64.Products.Round
