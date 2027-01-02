module

public import ProverX64V3Clmul.Whir.Open.Groups.Sort
public import ProverAsm.Whir.Rec.OpenFirst.Order.Cuts
import ProverAsm.Heavy

/-!
# The opened leaves are sorted and made unique: the regions of the cuts

`Here`: what the code is given. Each `F….good` says that the facts of a cut (`Groups/Facts.lean`) give the regions of the cut of this code.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F261 F210 FI FIns FPrev FPut F237 FD F139 F158 F177 F186 F189 F110 Base pn bl elt_eval p_lt put1 after after0 wrote1 read1 has_lt AtC)
open ProverX64V3Clmul.Whir.Open
open ProverAsm.Runtime hiding setAt setAt_ne byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding Cx

@[expose] public section

/-- **What the code is given**: the queries' copy is a block of its own, and it has one or more numbers. -/
structure Here [Kraken.Labels] (x : Fx) (v : Cx) : Prop where
  ok : Ok x
  F : x.F = 96
  n0 : 0 < v.n
  got : In x.Rd (gotAddr "malloc") 8

end

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat}

theorem _root_.ProverX64V3Clmul.Whir.Open.Groups.Base.slot {g : Nat → BitVec 64} (h : Base v g) (hv : Here x v) : In x.Rd (g 18) 8 := by rw [h.g18]; exact hv.got

theorem F79.good (hv : Here x v) : Good x k c6963 v.new (F79 v) := fun g d h hp ↦ by
  have := h.n2
  have h0 : g 19 = at8 v.p 0 := h.g19.trans (at8_zero _)
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ trivial
    ⟨.inr (bl v h0 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

theorem F261.good (hv : Here x v) (F : Nat → Nat) : Good x k c7508 v.new (F261 v F) := fun g d h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ trivial trivial .nil trivial, aliasOk trivial⟩

theorem F210.good (hv : Here x v) (s : Nat) (F : Nat → Nat) : Good x k c7142 v.new (F210 v s F) := fun g d h hp ↦ by
  have := h.lt; have := h.s0
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := s - 1) rfl h.g21 h.g25 (by simp only; omega), trivial⟩⟩

theorem FIns.good (hv : Here x v) (i b s h u : Nat) (F : Nat → Nat) (hb : b ≤ 1) : Good x k (cIns i) v.new (FIns v b s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hole.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.slot hv, trivial⟩ trivial ⟨.inr (bl v f.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := h) rfl f.g26 f.g25 (by simp only; omega), trivial⟩⟩

theorem FPrev.good (hv : Here x v) (i b s h u : Nat) (F : Nat → Nat) (hb : b ≤ 1) : Good x k (cPrev i) v.new (FPrev v b s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hole.le; have := f.h0
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.slot hv, trivial⟩ ⟨bl v f.g25 (by omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := h - 1) rfl f.g26 f.g25 (by simp only; omega), trivial⟩⟩

theorem F203.good (hv : Here x v) (s h u : Nat) (F : Nat → Nat) : Good x k c7135 v.new (FPut v 1 s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hole.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.slot hv, trivial⟩ trivial ⟨.inr (bl v f.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := h) rfl f.g29 f.g25 (by simp only; omega), trivial⟩⟩

theorem F237.good (hv : Here x v) (s h u : Nat) (F : Nat → Nat) : Good x k c7160 v.new (F237 v s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hs
  refine ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.slot hv, trivial⟩ ⟨bl v f.g30 (by omega) (by decide), trivial⟩
    ⟨.inr (bl v f.g25 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨⟨?_, trivial⟩, trivial⟩,
    aliasOk ⟨al (i := s) rfl f.g21 f.g30 (by simp only; omega), al (i := h) rfl f.g29 f.g25 (by simp only; omega), trivial⟩⟩
  show Apart (g 25) 8 (g 30) 16
  rw [f.g25, f.g30]
  exact Part.apart (c := (v.p, 8 * v.n)) (pn hp).1 (show 8 * h + 8 ≤ 8 * v.n by omega) (show 8 * s + 16 ≤ 8 * v.n by omega) (by omega) (by decide) (by decide)

theorem F139.good (hv : Here x v) (i : Nat) (F : Nat → Nat) : Good x k c7069 v.new (F139 v i F) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := i - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), trivial⟩⟩

theorem F158.good (hv : Here x v) (i : Nat) (F : Nat → Nat) : Good x k c7087 v.new (F158 v i F) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ trivial ⟨.inr (bl v h.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := i - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega),
      al (i := i - 1) rfl (elt_eval h.g19 h.g22) h.g25 (by simp only; omega), trivial⟩⟩

theorem F177.good (hv : Here x v) (w a : Nat) (F G : Nat → Nat) : Good x k c7109 v.new (F177 v w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos; have := h.kept.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), bl v h.g26 (by omega) (by decide), trivial⟩
    trivial .nil trivial, aliasOk ⟨al (i := w - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), al (i := a) rfl (elt_eval h.g19 h.g22) h.g26 (by simp only; omega), trivial⟩⟩

theorem F186.good (hv : Here x v) (b w a : Nat) (F G : Nat → Nat) : Good x k c7117 v.new (F186 v b w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.le; have := h.b1
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ trivial ⟨.inr (bl v h.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := w) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), trivial⟩⟩

theorem F192.good (hv : Here x v) (b w a : Nat) (F G : Nat → Nat) : Good x k c7123 v.new (F186 v b w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.le; have := h.b1
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ trivial ⟨.inr (bl v h.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := w) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), trivial⟩⟩

theorem F189.good (hv : Here x v) (w a : Nat) (F G : Nat → Nat) : Good x k c7120 v.new (F189 v w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos; have := h.kept.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), bl v h.g26 (by omega) (by decide), trivial⟩
    trivial .nil trivial, aliasOk ⟨al (i := w - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), al (i := a + 1) rfl (elt_eval h.g19 h.g22) h.g26 (by simp only; omega), trivial⟩⟩

theorem F110.good (hv : Here x v) (w : Nat) (F G : Nat → Nat) : Good x k c7102 v.new (F110 v w F G) := fun g d h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.slot hv, trivial⟩ trivial trivial .nil trivial, aliasOk trivial⟩

end

end

end ProverAsm.Whir.Rec.OpenFirst.Order
