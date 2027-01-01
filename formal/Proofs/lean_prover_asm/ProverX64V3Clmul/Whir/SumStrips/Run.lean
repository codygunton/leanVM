module

public import ProverX64V3Clmul.Whir.SumStrips.Strip

/-!
# The sparse transform's second pass: the job

- `final`: after the strips, the two calls of `free` and the return. `sumStripsRun`: **every claim of the job returns with its strips of `kept` as the model's**, or
  stops at one of its two refused allocations.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut)

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 b2 : BitVec 64 × Nat}

theorem sX1 : Shape L [] [] cX1 := ⟨rfl, rfl, rfl, rfl⟩

/-- **The strips are the effect's.** -/
theorem kd_eff [Kraken.Labels] (h : Clm A D c m S) (hk : Kd A D c c.stop d) {q : BitVec 64} (hq : sumW A D c q) : d.get? q = (sumEff A D c m.dmem).get? q := by
  have hkp := h.inv.place.kept
  obtain ⟨q1, q2, q3⟩ := hq
  have eq : A.kept + BitVec.ofNat 64 (q - A.kept).toNat = q := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]; exact BitVec.sub_add_cancel _ _
  unfold sumEff
  rw [get?_writeBytes _ _ _ _ _ (by omega), ite_eq_left q1, eq, ite_eq_left (show sumW A D c q from ⟨q1, q2, q3⟩)]
  have := hk ((q - A.kept).toNat / 24) (by omega) q2 q3 ((q - A.kept).toNat % 24) (Nat.mod_lt _ (by decide))
  rw [show 24 * ((q - A.kept).toNat / 24) + (q - A.kept).toNat % 24 = (q - A.kept).toNat by omega, eq] at this
  exact this

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k kr : Nat} {stop : MachineState → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the last strip to the return.** -/
theorem final (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S [b2, b1] d) (hS : 368 + rt.budget ≤ S)
    (hA : AT A D c m S k [b2, b1] d cX (fun g d ↦ Buf c b1 b2 g ∧ Kd A D c c.stop d) g st) :
    AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop (fun bs st ↦ bs = [] ∧ ClaimEnd (sumEff A D) (sumW A D) c m st) 2 [b2, b1] st := by
  obtain ⟨hB, hK⟩ := hA.p.p
  refine freeGo (B := cX1) (b := b2) hp hcl hsg hS hA sX sX1 rfl wX (by decide +kernel) (by decide) rfl rfl (by simp) hB.g41 fun st1 g1 hsg1 h1 e1 ↦ ?_
  rw [List.erase_cons_head] at hsg1 h1 ⊢
  refine freeGo (B := cX2) (b := b1) hp hcl hsg1 hS h1 sX1 sCut rfl wX1 (by decide +kernel) (by decide) rfl rfl (by simp) ((e1 40).trans hB.g40) fun st2 g2 hsg2 h2 e2 ↦ ?_
  rw [List.erase_cons_head] at hsg2 h2 ⊢
  have hok := hcl.ok hsg2 hcl.mapped
  refine .run ((run_kept (walkAt (R := fun st ↦ [] = ([] : List (BitVec 64 × Nat)) ∧ ClaimEnd (sumEff A D) (sumW A D) c m st)
    (step_lift (fun q ↦ sub_rd (d := st2.data.dmem) (q := q)) (fun q ↦ sub_wr (d := st2.data.dmem) (q := q))) hp hok (conOk hcl) sCut h2 (by simp) noOwn wX2
    (fun lf hk ↦ ?_) fun lf st3 hk hm _ hpc ↦ ?_)).monoR fun _ ⟨a1, a2, a3⟩ ↦ .inr ⟨⟨a2, a3⟩, goEnd a1⟩)
  · unfold okX2 at hk
    split at hk
    · rename_i hs; rw [hs]; trivial
    · cases hk
  unfold okX2 at hk
  split at hk
  · rename_i a hs
    rw [hs] at hpc
    obtain ⟨e1, e2, e3, e4, e5⟩ := leave h2 hm hpc hk
    refine .done _ ⟨rfl, ?_, e2, e3, e4, fun q hq ↦ ?_⟩
    · rw [e1]
      have hs : ∀ q, InRange (rspOf m) 8 q → st2.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ retKept h2 hok hsg2 hq
      exact retOf_same hcl.stk hs
    · rw [e5]
      refine (h2.p.p q hq).trans ((h1.p.p q hq).trans ?_)
      exact kd_eff hcl hK hq
  · cases hk

end

end

end ProverX64V3Clmul.Whir.SumStrips
