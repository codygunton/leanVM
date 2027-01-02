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
theorem final (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S [b2, b1] d) (hS : 368 + rt.budget ≤ S) (hret : Ret m d)
    (hA : AT A D c m S k [b2, b1] d cX (fun g d ↦ Buf c b1 b2 g ∧ Kd A D c c.stop d) g st) :
    AllocGo rt S tb (RS A D c ids tb) (sumW A D c) m (fun _ _ ↦ True) stop (fun bs st ↦ bs = [] ∧ ClaimEnd (sumEff A D) (sumW A D) c m st) 2 [b2, b1] st := by
  obtain ⟨hB, hK⟩ := hA.p.p
  refine freeGo (B := cX1) (b := b2) hp hcl hsg hS hA sX sX1 rfl wX (by decide +kernel) (by decide) rfl rfl (by simp) hB.g41 fun st1 g1 hsg1 h1 e1' ↦ ?_
  rw [List.erase_cons_head] at hsg1 h1 ⊢
  refine freeGo (B := cX2) (b := b1) hp hcl hsg1 hS h1 sX1 sCut rfl wX1 (by decide +kernel) (by decide) rfl rfl (by simp) ((e1' 40).trans hB.g40) fun st2 g2 hsg2 h2 e2' ↦ ?_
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
    · have hr : Ret m st2.data.dmem := (hret.next hA h1 (e1' 16)).next h1 h2 (e2' 16)
      exact e1.trans (congrArg Int64.ofBitVec hr)
    · rw [e5]
      refine (h2.p.p q hq).trans ((h1.p.p q hq).trans ?_)
      exact kd_eff hcl hK hq
  · cases hk

/-- **Every claim of the job** returns with its strips of `kept` as the model's, or stops at one of its two refused allocations. -/
theorem sumStripsRun : SumStripsRun := fun k kr hp hpr rt S T tbs ids vt cell A D stop hS hstop c hc m hpre hgot _ _ ↦ by
  have he : (Kraken.label! sumLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  obtain ⟨p1, p2, p3, p4, p5, p6, -, ⟨p7, p8⟩, -, p9⟩ := hpre
  have e2 : reg m .rsi = BitVec.ofNat 64 c.start := by rw [← p2]; exact BitVec.eq_of_toNat_eq (toNat_ofNat_of (BitVec.isLt _)).symm
  have e3 : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← p3]; exact BitVec.eq_of_toNat_eq (toNat_ofNat_of (BitVec.isLt _)).symm
  have hcl : Clm A D c m S := ⟨p7, p8, fun l hl ↦ hgot.1 l (got_mem hl).1, hc.1, hc.2.1, p4, by omega, p5, p9, p6, p1, e2, e3⟩
  rw [show (⟨A.env, vt, 64, Kraken.label! sumLabel⟩ : Job).entry = Host.addrOf k from he]
  refine toBufs (n := 2) hp hcl (by omega) hstop fun st b1 b2 g d n1 n2 hsg hret hA ↦ ?_
  have T' : Two A D b1 b2 [b2, b1] := ⟨by simp, by simp, n1, n2, ((List.pairwise_cons.1 hsg.apart).1 b1 (by simp)).symm⟩
  refine goRun (Eventually.bindR (toStrips hp hcl hsg hA) fun st1 ⟨g1, h1⟩ ↦ ?_)
  refine Eventually.monoR (allStrips hp hpr hcl hsg hS T' (c.stop - c.start - 1) c.start g1 st1 (by have := hc.1; omega) h1) fun st2 ⟨g2, h2⟩ ↦ .inr ?_
  exact final hp hcl hsg (by omega) hret h2

#guard_axioms sumStripsRun

end

end

end ProverX64V3Clmul.Whir.SumStrips
