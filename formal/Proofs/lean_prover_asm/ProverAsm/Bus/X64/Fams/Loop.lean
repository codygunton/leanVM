module

public import ProverAsm.Bus.X64.Fams.Gap

/-!
# `fold_and_message_scalar`'s task: the fold, whole

From the search's end (`fold_step`) the fold's cuts' steps, to the message part's start with the stage
written up to the rows' end, or `slice_index_fail`. The steps' measure (`μ`): eight per element of the
stage left to write (`128 - w`), and the cut's rank, so that each step decreases it: a segment done
`7`, the head `6`, the run read `5`, a segment `4`, a gap's row `3`, an identity element `2`.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

/-- The measure: eight per element left to write, and the cut's rank. -/
def μ (w rank : Nat) : Nat := 8 * (128 - w) + rank

/-- The elements written at a cut whose row is ghost 40. -/
def wr (index : Nat) (g : Nat → BitVec 64) : Nat := 4 * ((g 40).toNat - 32 * index)

end

public section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- The fold's states, each with its measure below `n`. -/
def FoldAt (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (n : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  let At := fun (c : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop) =>
    At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) c
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 Q) g st
  (At h (HQ values r identity index m0) ∧ μ (wr index g) 6 < n) ∨
  (At rr (fun g d => RQ identity index m0 g ∧ WQ values r identity index g d) ∧ μ (wr index g) 5 < n) ∨
  (At sg (fun g d => GQ identity index m0 g ∧ WQ values r identity index g d) ∧ μ (wr index g) 4 < n) ∨
  (At fo (FB values r identity index m0 []) ∧ μ (4 * (rowOf g - 32 * index)) 3 < n) ∨
  (∃ e, At on (OQ values r identity index m0 e) ∧ μ e 2 < n) ∨
  (At nx (fun g d => NQ identity index m0 g ∧ WQ values r identity index g d) ∧ μ (wr index g) 7 < n)

/-- The fold done: the message part's start, the stage written up to the rows' end. -/
@[expose] def FoldDone (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g, At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) ms
    (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
      TQ pairs rows index m0 g ∧ MQ values r identity index g d) g st

/-- **The fold's steps**, by the measure. -/
theorem fold_loop (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) : ∀ n g st, FoldAt pairs rows identity values r identityPairs eq dst index S k m0 n g st →
      Eventually (step1 Host.exe) (FoldDone pairs rows identity values r identityPairs eq dst index S k m0) st
  | 0, _, _, H => by
    rcases H with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨-, h⟩ <;> exact absurd h (Nat.not_lt_zero _)
  | n + 1, g, st, H => by
    have ih := fold_loop hp hpre hS n
    rcases H with ⟨hA, hμ⟩ | ⟨hA, hμ⟩ | ⟨hA, hμ⟩ | ⟨hA, hμ⟩ | ⟨e, hA, hμ⟩ | ⟨hA, hμ⟩
    · -- the head
      refine (h_step hp hpre hS hA).bind fun st' ⟨g', e40, hx⟩ => ih g' st' ?_
      have ew : wr index g' = wr index g := by rw [wr, wr, e40]
      rcases hx with hx | hx
      · exact .inr (.inl ⟨hx, by rw [ew]; unfold μ at hμ ⊢; omega⟩)
      · exact .inr (.inr (.inl ⟨hx, by rw [ew]; unfold μ at hμ ⊢; omega⟩))
    · -- the run read
      refine (rr_step hp hpre hS hA).bind fun st' ⟨g', e40, hx⟩ => ih g' st' ?_
      have ew : wr index g' = wr index g := by rw [wr, wr, e40]
      exact .inr (.inr (.inl ⟨hx, by rw [ew]; unfold μ at hμ ⊢; omega⟩))
    · -- a segment
      refine (sg_step hp hpre hS hA).bind fun st' hx => ?_
      rcases hx with hx | ⟨g', ⟨hrow, hx⟩ | hx⟩
      · exact .done _ (.inl hx)
      · refine ih g' st' (.inr (.inr (.inr (.inl ⟨hx, ?_⟩))))
        rw [hrow]; simp only [μ, wr] at hμ ⊢; omega
      · refine ih g' st' (.inr (.inr (.inr (.inr (.inl ⟨_, hx, ?_⟩)))))
        simp only [μ, wr] at hμ ⊢; omega
    · -- a gap's row
      obtain ⟨-, tq, -, ⟨-, h40, h40r, hr51, h51, -⟩, -⟩ := hA.p
      have h33 := g33_le tq
      refine (fo_body hp hpre hS hA).bind fun s1 ⟨g1, hrow1, h1⟩ => (c323_step hp hpre hS h1).bind fun st' hx => ?_
      rcases hx with hx | ⟨g', ⟨hrow, hx⟩ | ⟨h40', hx⟩⟩
      · exact .done _ (.inl hx)
      · refine ih g' st' (.inr (.inr (.inr (.inl ⟨hx, ?_⟩))))
        rw [hrow, hrow1]; simp only [μ, rowOf] at hμ h40r hr51 ⊢; omega
      · refine ih g' st' (.inr (.inr (.inr (.inr (.inr ⟨hx, ?_⟩)))))
        simp only [μ, wr]; rw [h40', hrow1]; simp only [μ, rowOf] at hμ h40r hr51 ⊢; omega
    · -- an identity element
      obtain ⟨-, tq, -, -, -, h51, -, -, -, he2, -⟩ := hA.p
      have h33 := g33_le tq
      refine (on_step hp hpre hS hA).bind fun st' ⟨g', hx⟩ => ih g' st' ?_
      rcases hx with hx | ⟨hw, hx⟩
      · exact .inr (.inr (.inr (.inr (.inl ⟨_, hx, by unfold μ at hμ ⊢; omega⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨hx, by unfold μ wr; rw [hw]; unfold μ at hμ; omega⟩))))
    · -- a segment done
      refine (nx_step hp hpre hS hA).bind fun st' ⟨g', e40, hx⟩ => ?_
      rcases hx with hx | hx
      · exact .done _ (.inr ⟨g', hx⟩)
      · have ew : wr index g' = wr index g := by rw [wr, wr, e40]
        exact ih g' st' (.inl ⟨hx, by rw [ew]; unfold μ at hμ ⊢; omega⟩)

/-- **The fold**: from the search's end to the message part's start, the stage written up to the rows'
end, or `slice_index_fail`. -/
theorem fold_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) e1
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ SQ identity (runsP m0) g ∧ Q80 identity (32 * index) g) g st) :
    Eventually (step1 Host.exe) (FoldDone pairs rows identity values r identityPairs eq dst index S k m0) st :=
  (e1_step hp hpre hS hA).bind fun st' ⟨g', hx⟩ => hx.elim (fun hx => .done _ (.inr ⟨g', hx⟩))
    fun hx => fold_loop hp hpre hS _ g' st' (.inl ⟨hx, Nat.lt_succ_self _⟩)

end

end ProverAsm.Bus.X64.Fams
