module

public import ProverAsm.Layout.X64.Build.T.Base

/-!
# The committed stack `q` across S3 (x86-64)

`Kp g0 d0 g d`: from a cut with ghosts `g0` and memory `d0` to one with `g` and `d`, the stack's length (ghost 94) and address (ghost 95) are the same and its bytes are unchanged. S3 writes the frame, `IN_TASK`, the windows and the
padding `Vec`, and no byte of `q`. `BufMem.kp`: a walk that keeps the blocks' bytes but the windows' (the hypotheses of `BufMem.keep`) has it.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier

public section

/-- **The stack `q` is kept** from the cut with ghosts `g0` and memory `d0` to the one with `g` and `d`. -/
def Kp (g0 : Nat → BitVec 64) (d0 : DataMem) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  g 94 = g0 94 ∧ g 95 = g0 95 ∧ ∀ q, InRange (g0 95) (8 * (g0 94).toNat) q → d.get? q = d0.get? q

theorem Kp.refl (g : Nat → BitVec 64) (d : DataMem) : Kp g d g d := ⟨rfl, rfl, fun _ _ ↦ rfl⟩

theorem Kp.trans {g0 g1 g2 : Nat → BitVec 64} {d0 d1 d2 : DataMem} (h : Kp g0 d0 g1 d1) (h' : Kp g1 d1 g2 d2) : Kp g0 d0 g2 d2 :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun q hq ↦ (h'.2.2 q (by rw [h.2.1, h.1]; exact hq)).trans (h.2.2 q hq)⟩

theorem Kp.lift {p : Prop} {g0 g1 g2 : Nat → BitVec 64} {d0 d1 d2 : DataMem} (w : p ∧ Kp g1 d1 g2 d2) (h : Kp g0 d0 g1 d1) : p ∧ Kp g0 d0 g2 d2 :=
  ⟨w.1, h.trans w.2⟩

section
variable [Host] {σ0 σ : RtState} {a : BuildArgs} {m0 d d' : MachineData} {g g' : Nat → BitVec 64} {ba : BufAddrs} {b : Bufs} {wins : Array Win}

/-- **`q` is kept by a walk** that keeps the blocks' bytes but the windows'. -/
theorem _root_.ProverAsm.Layout.X64.Build.BufMem.kp (hb : BufMem σ0 m0 a g ba b wins σ d) (hq : b.q.size = (g 94).toNat) (he : ∀ j < 200, g' j = g j)
    (hs : ∀ x ∈ blocksE g ba b, x ≠ (g 173, 16 * nCols) → ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q) :
    Kp g d.dmem g' d'.dmem := by
  have hap := (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 hb.apart).2).2).2).1
  refine ⟨he 94 (by omega), he 95 (by omega), fun q hqr ↦ ?_⟩
  rw [← hb.q, ← hq] at hqr
  have hx : (ba.q, 8 * b.q.size) ∈ ba.blocks b := List.mem_append_left _ List.mem_cons_self
  refine hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))) (fun he ↦ hap _ hx q ?_ hqr) q hqr
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  rw [← h1, ← h2]
  exact hqr

end

end

end ProverAsm.Layout.X64.Build.S3
