module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Cert
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: `MUL`'s product

The steps from `M` through `A` and `B` to `X`: each walk one leaf that writes no memory
(`nw_MAB`), its edge's ghosts the product's (`σM`, `σA`, `σB`); at `X` the value's lanes are
`mul` of the words' (`prod_lanes`, `lanesOf_mul`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (pOf xOf)

public section

/-- **A product's lanes** are `F192`'s `mul` of the factors'. -/
theorem lanesOf_mul (a b : LeanVM.Parameters.E) : lanesOf (a * b) = ProverAsm.FieldE.mul (lanesOf a) (lanesOf b) :=
  (congrArg lanesOf (ProverAsm.FieldE.toE_mul (lanesOf a) (lanesOf b))).symm

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

theorem from_B (H : r.Hyp ρ k) (hX : r.From ρ k X r.qX) : r.From ρ k B r.qB := by
  intro g st hA
  obtain ⟨hS, hx, eM, eA, hA', hB', hLa, hLb⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wB ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine hX _ _ (next (A := B) (B := X) H.pre hA hm hpc ok_B_X.1 ok_B_X.2 rfl rfl rfl (by decide) (fresh2_none (by decide))
    (no_al rfl) ⟨hS.of_same (same_nw hA hm nw_MAB.2.2), ?_, ?_, ?_⟩)
  rotate_left
  · exact ((gOf_keep (env := B.envAt k g st.data) rfl).trans (hB' 64)).trans ((hA' 64).trans hLa.2)
  · exact ((gOf_keep (env := B.envAt k g st.data) rfl).trans (hB' 65)).trans ((hA' 65).trans hLb.2)
  -- `X`'s lanes: the product of `M`'s.
  have hp := prod_lanes eM eA (B.envAt k g st.data) hA' hB'
  have hpa : pOf eM = lanesOf r.va := hLa.1
  have hpb : xOf eM = lanesOf r.vb := hLb.1
  rw [hpa, hpb, ← lanesOf_mul] at hp
  show (⟨_, _, _⟩ : ProverAsm.FieldE.F192) = lanesOf (arithVal r.isXor r.va r.vb)
  rw [show arithVal r.isXor r.va r.vb = r.va * r.vb by simp [arithVal, hx]]
  exact hp

theorem from_A (H : r.Hyp ρ k) (hB : r.From ρ k B r.qB) : r.From ρ k A r.qA := by
  intro g st hA
  obtain ⟨hS, hx, eM, hgM, hLa, hLb⟩ := hA.p.2.2
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wA ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact hB _ _ (next (A := A) (B := B) H.pre hA hm hpc ok_A_B.1 ok_A_B.2 rfl rfl rfl (by decide)
    (fresh2_none (by decide)) (no_al rfl)
    ⟨hS.of_same (same_nw hA hm nw_MAB.2.1), hx, eM, A.envAt k g st.data, hgM, fun _ ↦ rfl,
      hLa, hLb⟩)

theorem from_M (H : r.Hyp ρ k) (hA : r.From ρ k A r.qA) : r.From ρ k M r.qM := by
  intro g st hM
  obtain ⟨hS, hx, hLa, hLb⟩ := hM.p.2.2
  refine At2.walkE H.ok H.placed hM (H.cut0 hM rfl) wM ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact hA _ _ (next (A := M) (B := A) H.pre hM hm hpc ok_M_A.1 ok_M_A.2 rfl rfl rfl (by decide)
    (fresh2_none (by decide)) (no_al rfl)
    ⟨hS.of_same (same_nw hM hm nw_MAB.1), hx, M.envAt k g st.data, fun _ ↦ rfl, hLa, hLb⟩)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
