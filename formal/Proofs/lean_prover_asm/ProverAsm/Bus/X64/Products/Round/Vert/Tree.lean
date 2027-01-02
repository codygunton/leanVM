module

public import ProverAsm.Bus.X64.Products.Round.Vert.Serial
public import ProverAsm.Bus.X64.Products.Round.Vert.EndRun
public import ProverAsm.Bus.X64.Products.Round.Frame
import ProverAsm.Bus.X64.Products.Two.Room
import all ProverAsm.Bus.X64.Products.Two.Room
import ProverAsm.Bus.X64.Products.Two.ParTree
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Slots.Words
import ProverAsm.Bus.X64.Products.Slots.Tramp.VFoldJob
import ProverAsm.Bus.X64.Products.Shape
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Model.Gkr.Vertical.Kernels
import ProverAsm.Heavy

/-!
# The vertical fold: the model's side

`fold_cx`: the weights and the layers of a round are as the tasks take them. `next_groups`, `next_messages`: what the tasks wrote and added are the folded layers' groups and the next messages. `tree_next`: the words of a
tree's state after the fold are those of the folded tree.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build
open ProverAsm.Bus.X64.Products.Two (usize_fw msgW msgW_sum accW_msg)
open ProverAsm.Model.Gkr LeanVM.Semantics LeanVM.Parameters LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The layers after the fold at `c`, with the next messages, for the point `pt` of the message's weights. -/
abbrev nextF (ls : Fin 3 → Layer) (c : E) (pt : List E) : (Fin 3 → Layer) × (Fin 3 → Msg) := foldAndMessage Vertical.kernels ls c (SplitEq.new pt)

/-- **The buffers of a tree after the vertical fold**: no scalars, the folded groups in `q`, the old groups' buffer as the spare one, the halved runs in `o`. -/
def vertBufs (b : TreeBufs) (q o : Buf) : TreeBufs := ⟨⟨8, 0, q.ptr, q.cap, b.gp, b.gcap, o.ptr⟩, o.cap⟩

end

public section

section
variable {ls : Fin 3 → Layer} {c : E} {pt : List E} {tt : Fin 3 → Array E} {i : Nat}

/-- **The folded layers**, field by field. -/
theorem next_fields (h : 1024 ≤ (ls 0).logicalRows) (t : Fin 3) : ((nextF ls c pt).1 t).values = #[] ∧ ((nextF ls c pt).1 t).logicalRows = (ls t).logicalRows / 2 ∧ ((nextF ls c pt).1 t).groups = (Vertical.fold (inps ls) c (SplitEq.new pt)).1 t ∧
    ((nextF ls c pt).1 t).ones = coarsen (ls t).ones 1 ∧ (nextF ls c pt).2 t = (Vertical.fold (inps ls) c (SplitEq.new pt)).2 t := by
  have e := foldAndMessage_vertical ls c (SplitEq.new pt) h
  unfold nextF
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The round's layers are as the tasks take them.** -/
theorem fold_cx {q : Nat → Buf} (hok : ∀ t, TreeOk (ls t) (tt t) i) (hnc : ∀ t, NonesCovered (ls t)) (hi : 1024 ≤ 2 ^ i) (hi' : i < 64) (hpt : pt.length + 2 = i) (hq : ∀ t < 3, Roomy (q t) (outN ls t)) (hp : ∀ t < 3, 0 < outN ls t) : FoldCx ls (SplitEq.new pt) q := by
  have h10 : 10 ≤ i := by
    by_contra hx
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ 9 by omega)
    omega
  have two : ∀ {a b : Nat}, a + b = i → 2 ^ i = 2 ^ a * 2 ^ b := fun h ↦ by rw [← h, Nat.pow_add]
  have hG : ∀ t : Fin 3, 8 * Vertical.nOutOf (inps ls) t ≤ 2 ^ pt.length := fun t ↦ by
    have e : Vertical.nOutOf (inps ls) t = outN ls t.val := by rw [outN, vNOut, dite_eq_left t.isLt]
    have hr := (hok t).rep.2.1
    rw [(hok t).rows, two hpt] at hr
    have e5 : 2 ^ i = 2 ^ (i - 5) * 32 := two (b := 5) (by omega)
    have ept : 2 ^ pt.length = 8 * 2 ^ (i - 5) := by rw [show pt.length = 3 + (i - 5) by omega, Nat.pow_add]
    rw [e, outN_eq]
    by_cases h : (ls t).groups.size = 0
    · rw [rows_of_groups _ (Array.size_eq_zero_iff.mp h)] at hr
      rw [ite_eq_left h]
      omega
    · have hz : (ls t).rows.size = 64 * (ls t).groups.size := by
        unfold LayerState.rows
        rw [ite_eq_right (by simpa using h)]
        exact Array.size_ofFn
      rw [ite_eq_right h]
      omega
  refine ⟨hq, hp, fun t ↦ ⟨splitEq_shape (by omega) (by omega) (hG t), splitEq_loFits (by omega) _⟩, fun t ↦ ⟨(hok t).sorted, fun gs hg j hj hn ↦ ?_⟩⟩
  rw [inps_data] at hg
  by_cases h : (ls t).groups.size = 0
  · rw [ite_eq_left h] at hg; cases hg
  · rw [ite_eq_right h] at hg
    obtain rfl := Vertical.Data.groups.inj hg
    exact hnc t j hj hn

/-- **The groups that the tasks wrote are those of the folded layers.** -/
theorem next_groups {q : Nat → Buf} {d : DataMem} (hw : ∀ j < (vfoldTasks (outN ls)).length, Wrote ls c q d j) (t : Fin 3) (hm : Mapped d (q t.val).ptr (1536 * outN ls t.val)) (g : Nat) (h : g < ((Vertical.fold (inps ls) c (SplitEq.new pt)).1 t).size) :
    GroupAt d (off (q t.val).ptr (1536 * g)) ((Vertical.fold (inps ls) c (SplitEq.new pt)).1 t)[g] := by
  have e : Vertical.nOutOf (inps ls) t = outN ls t.val := by rw [outN, vNOut, dite_eq_left t.isLt]
  have hg : g < Vertical.nOutOf (inps ls) t := by rwa [Vertical.fold_outs_size] at h
  have ho := Vertical.fold_outs (inps ls) c (SplitEq.new pt) t hg
  rw [Array.getElem?_eq_getElem h, Option.some.injEq] at ho
  rw [ho]
  rw [e] at hg
  by_cases hcv : Vertical.covered (coarsen (inps ls t).ones 1) (16 * g) (16 * g + 16)
  · rw [ite_eq_left hcv]
    intro n hn
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega)
  · rw [ite_eq_right hcv]
    have hc : g / 32 < cnt (outN ls) t.val := by unfold cnt; omega
    have hj := tasks_get (outN ls) t.isLt hc
    have hlt : pre (outN ls) t.val + g / 32 < (vfoldTasks (outN ls)).length := (List.getElem?_eq_some_iff.mp hj).1
    have hmem : (t, g) ∈ vfoldGroups (inps ls) (pre (outN ls) t.val + g / 32) := by
      unfold vfoldGroups
      have e1 : (vfoldTasks (vNOut (inps ls))).getD (pre (outN ls) t.val + g / 32) (0, 0) = (t.val, 32 * (g / 32)) := by rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD (0, 0)) hj
      simp only [e1]
      rw [dite_eq_left t.isLt]
      refine List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ?_, by simpa using hcv⟩, rfl⟩
      have h2 : g < vNOut (inps ls) t.val := hg
      unfold Vertical.TASK
      omega
    have h3 : Wrote ls c q d (pre (outN ls) t.val + g / 32) := hw _ hlt
    have hb := h3 (t, g) hmem
    dsimp only [vfoldOut, dstF] at hb
    exact VFold.groupEnc.rep d _ _ hb

/-- The tasks' messages add up to the fold's. -/
theorem sum_tasks (t : Fin 3) : sumTasks (vfoldTasks (outN ls)).length (fun j ↦ vfoldValue (inps ls) c (SplitEq.new pt) j t) = (Vertical.fold (inps ls) c (SplitEq.new pt)).2 t := by
  have h : ∀ (l : List Nat) (a : Fin 3 → Msg), l.foldl (fun acc j ↦ add4 acc (vfoldValue (inps ls) c (SplitEq.new pt) j t)) (a t) = (a + (l.map (vfoldValue (inps ls) c (SplitEq.new pt))).sum) t := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons j l ih =>
      intro a
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
      exact ih (a + vfoldValue (inps ls) c (SplitEq.new pt) j)
  have e : ((List.range (vfoldTasks (vNOut (inps ls))).length).map (vfoldValue (inps ls) c (SplitEq.new pt))).sum = (Vertical.fold (inps ls) c (SplitEq.new pt)).2 := by
    rw [Vertical.fold_messages, show vfoldValue (inps ls) c (SplitEq.new pt) = fun i ↦ vfoldVec (inps ls) c (SplitEq.new pt) ((vfoldTasks (vNOut (inps ls))).getD i (0, 0)) from rfl, map_range_getD, vfoldTasks_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [vfoldVec, p.1.2]
  have := h (List.range (vfoldTasks (outN ls)).length) 0
  rw [zero_add, e] at this
  exact this

/-- **The words of the next messages.** -/
theorem next_words (t : Fin 3) (e : Fin 4) (l : Fin 3) : xorAll (fun j ↦ accW (flatV ls c (SplitEq.new pt) j) (12 * t.val + 3 * e.val + l.val)) (List.range (vfoldTasks (outN ls)).length) =
    (((Vertical.fold (inps ls) c (SplitEq.new pt)).2 t e).limb l).lane.toBitVec := by
  have h1 : ∀ j, accW (flatV ls c (SplitEq.new pt) j) (12 * t.val + 3 * e.val + l.val) = msgW (vfoldValue (inps ls) c (SplitEq.new pt) j t) (3 * e.val + l.val) := fun j ↦ by
    have h2 : (flatV ls c (SplitEq.new pt) j).getD (4 * t.val + e.val) 0 = vfoldValue (inps ls) c (SplitEq.new pt) j t e := by
      fin_cases t <;> fin_cases e <;> rfl
    have a1 : (12 * t.val + 3 * e.val + l.val) / 3 = 4 * t.val + e.val := by omega
    have a2 : (12 * t.val + 3 * e.val + l.val) % 3 = l.val := by omega
    have a3 : (3 * e.val + l.val) / 3 % 4 = e.val := by omega
    have a4 : (3 * e.val + l.val) % 3 = l.val := by omega
    unfold accW msgW Round.limbWord
    simp only [a1, a2, a3, a4, h2]
  rw [xorAll_congr fun j _ ↦ h1 j, msgW_sum, sum_tasks]
  have a3 : (3 * e.val + l.val) / 3 % 4 = e.val := by omega
  have a4 : (3 * e.val + l.val) % 3 = l.val := by omega
  unfold msgW Round.limbWord
  simp only [a3, a4]

theorem groups_eq {d : DataMem} {p : BitVec 64} {A B : Array (Option Vertical.Group)} (h : A = B) (hB : ∀ g (h : g < B.size), GroupAt d (off p (1536 * g)) B[g]) : ∀ g (h : g < A.size), GroupAt d (off p (1536 * g)) A[g] := by
  subst h
  exact hB

/-- **The state of a tree after the vertical fold**, in the words that the code writes. -/
theorem tree_next {m0 m : MachineData} {t : Fin 3} {b : TreeBufs} {gr sp o : Nat → Buf} {gl sl rows : Nat → Nat} {ones : Nat → List (Nat × Nat)} (h : EndOut m0 m gr sp o gl sl rows ones t.val) (hg : gr t.val = ⟨b.gp, b.gcap⟩) (hgl : gl t.val = (ls t).groups.size)
    (hsl : sl t.val = outN ls t.val) (hr : rows t.val = (ls t).logicalRows) (ho : ones t.val = (ls t).ones) (hn : 0 < outN ls t.val) (hb : (ls t).groups.size ≤ b.gcap ∧ 1536 * b.gcap < 2 ^ 63 ∧ b.gp ≠ 0 ∧ b.gp.toNat % 64 = 0)
    (h10 : 1024 ≤ (ls 0).logicalRows) (hq : Roomy (sp t.val) (outN ls t.val)) (hG : ∀ g (h : g < ((Vertical.fold (inps ls) c (SplitEq.new pt)).1 t).size), GroupAt m.dmem (off (sp t.val).ptr (1536 * g)) ((Vertical.fold (inps ls) c (SplitEq.new pt)).1 t)[g])
    (hends : ∀ r ∈ (ls t).ones, r.2 ≤ (ls t).logicalRows) {u : Array E} {j : Nat} (hok : TreeOk ((nextF ls c pt).1 t) u j) :
    TreeStateAt m.dmem (gf m0 (1808 + 104 * t.val)) (vertBufs b (sp t.val) (o t.val)) ((nextF ls c pt).1 t) u j := by
  obtain ⟨f1, f2, f3, f4, -⟩ := next_fields (ls := ls) (c := c) (pt := pt) h10 t
  obtain ⟨⟨v0, v1, v2⟩, ⟨g0, g1, g2⟩, ⟨s0, s1, s2⟩, ⟨o0, o1, o2⟩, w96⟩ := h.words
  obtain ⟨c1, c2, c3, c4⟩ := h.ok
  have hra := h.runs
  rw [hg] at s0 s1
  rw [hgl] at s2
  rw [hsl] at g2
  rw [hr] at w96
  rw [ho] at o2 c1 hra
  have e0 : off (gf m0 (trO t.val)) 0 = gf m0 (trO t.val) := by rw [off, BitVec.add_zero]
  have oo : ∀ {x y : Nat}, off (off (gf m0 (trO t.val)) x) y = off (gf m0 (trO t.val)) (x + y) := fun {x y} ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have U : ∀ {x v : Nat}, FW m0 m (trO t.val + x) v → UsizeAt m.dmem (off (gf m0 (trO t.val)) x) v := fun h ↦ usize_fw h
  have U0 := usize_fw (o := trO t.val) (i := 0) v0
  rw [e0] at U0
  have hsz : ((nextF ls c pt).1 t).groups.size = outN ls t.val := by
    refine (congrArg Array.size f3).trans ((Vertical.fold_outs_size (inps ls) c (SplitEq.new pt) t).trans ?_)
    rw [outN, vNOut, dite_eq_left t.isLt]
  have hrows : 64 ≤ ((nextF ls c pt).1 t).rows.size := by
    have hz : ((nextF ls c pt).1 t).rows.size = 64 * ((nextF ls c pt).1 t).groups.size := by
      unfold LayerState.rows
      rw [ite_eq_right (by rw [Array.isEmpty_iff_size_eq_zero]; omega)]
      exact Array.size_ofFn
    omega
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have tr : gf m0 (1808 + 104 * t.val) = gf m0 (trO t.val) := rfl
  rw [tr]
  refine ⟨⟨⟨⟨0, U0, U v1, by rw [f1]; exact U v2, by rw [f1]; exact Nat.le_refl 0, by decide, (by decide : (8 : BitVec 64) ≠ 0), (by decide : (8 : BitVec 64).toNat % 8 = 0)⟩, ?_⟩, U0, ⟨(sp t.val).ptr, ⟨(sp t.val).cap, U g0, by rw [oo]; exact U g1, by rw [oo, hsz]; exact U g2, by rw [hsz]; exact q1,
      by omega, q3, by omega⟩, ?_⟩, ⟨(o t.val).ptr, ⟨(o t.val).cap, U o0, by rw [oo]; exact U o1, by rw [oo, f4]; exact U o2, by rw [f4]; exact c1, c2, c3, c4⟩, by rw [f4]; exact hra⟩, by rw [f2]; exact U w96⟩,
    ⟨U0, U v1, U g0, U g1, U s0, U s1, U o1⟩, ⟨U o0, by rw [f4]; exact c1⟩, ⟨by rw [hsz]; exact q1, q2, q3, q4⟩, ⟨_, U s2, hb⟩, hok, ?_, by omega, fun r hr' ↦ ?_⟩
  · rw [f1]
    exact ⟨by show (8 : BitVec 64).toNat + 24 * 0 ≤ 2 ^ 64; decide, fun n hn ↦ by cases hn⟩
  · exact groups_eq f3 hG
  · exact fun g hg' hn' ↦ Vertical.none_covered ls c (SplitEq.new pt) t g hg' hn'
  · rw [f4] at hr'
    obtain ⟨-, r0, h1, -, h2⟩ := mem_coarsen hr'
    have := hends r0 h1
    rw [f2]
    omega

end

end

#guard_axioms fold_cx
#guard_axioms next_groups
#guard_axioms next_words
#guard_axioms tree_next

end ProverAsm.Bus.X64.Products.Vert
