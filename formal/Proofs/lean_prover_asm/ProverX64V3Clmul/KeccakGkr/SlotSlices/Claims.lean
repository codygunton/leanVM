module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Job
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.TaskRun
import ProverAsm.Heavy

/-!
# `slot_slices`' claims, confined, with their values

`slices_claims`: each claim of the job, from the memory `e` of the dispatch's start (`JobIn`, `TaskEnv.Ok`), is `ClaimRunSlots`: it keeps to the
bytes that it reads, its worker's slot and the slot's vector, and it adds to the vector `v.delta t` for each of its tasks `t`, or the run stops where
its `malloc` failed (`sliceCalls`). No fact of a task is a hypothesis.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

public section

/-- The environment in another memory that agrees on what a claim reads. -/
theorem TaskEnv.Ok.agree [Kraken.Labels] {v : TaskEnv} {E : BitVec 64} {R R' : BitVec 64 → Prop} {d d' : DataMem} (h : v.Ok E R d) (hR : ∀ q, R q → R' q)
    (hd : ∀ q, R q → d'.get? q = d.get? q) : v.Ok E R' d' where
  words p hp := by
    refine ⟨(h.words p hp).1.of_agree fun i hi ↦ ?_, (h.words p hp).2⟩
    have : ∃ r ∈ v.objs E, p.1 = r.1 ∧ p.2.1 + 8 ≤ r.2 := by
      simp only [TaskEnv.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(E, 48), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(E, 48), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(E, 48), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(E, 48), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(E, 48), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(E, 48), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(v.qc, 8), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(v.qn, 8), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(v.fp, 56), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(v.fp, 56), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(v.fp, 56), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(v.hv, 24), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
      · exact ⟨(v.hv, 24), by simp [TaskEnv.objs], rfl, Nat.le_of_ble_eq_true rfl⟩
    obtain ⟨r, hr, e1, e2⟩ := this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, e1]
    exact hd _ ((h.obj r hr).2.2 _ (by omega))
  obj r hr := by
    obtain ⟨h1, h2, h3⟩ := h.obj r hr
    exact ⟨fun i hi ↦ by rw [hd _ (h3 i hi)]; exact h1 i hi, h2, fun i hi ↦ hR _ (h3 i hi)⟩
  cbs i hi := (hd _ ((h.obj (v.cp, 8 * v.cl) (by simp [TaskEnv.objs])).2.2 i hi)).trans (h.cbs i hi)
  hbs i hi := (hd _ ((h.obj (v.ha, 24 * v.hl) (by simp [TaskEnv.objs])).2.2 i hi)).trans (h.hbs i hi)
  nibsA e he u hu i hi := (hd _ ((h.obj (v.nib, 49152) (by simp [TaskEnv.objs])).2.2 _ (by show _ < 49152; omega))).trans (h.nibsA e he u hu i hi)
  masks l hl := by
    obtain ⟨h1, h2, h3, h4⟩ := h.masks l hl
    exact ⟨fun j hj ↦ (h1 j hj).of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hd _ (h3 _ (by omega)), h2, fun i hi ↦ hR _ (h3 i hi), h4⟩
  low4 := ⟨(hd _ h.low4.2).trans h.low4.1, hR _ h.low4.2⟩

variable [Host] {k : Nat} {x : Ctx} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {J : BitVec 64 → Prop} {e : DataMem}

/-- **Each claim's confined walk, with its values.** -/
theorem slices_claims (hp : Placed code k) (hst : ∀ s, ClaimNull (sliceCalls k) s → x.stp s) {cell : BitVec 64} (hj : JobIn k x tbs ids job J e) {v : TaskEnv}
    (hv : v.Ok x.cenv x.R e) (hf : v.Fits x.slots job.tasks) :
    ClaimRunSlots x.rt x.S x.T tbs ids job cell J (slotK x.arr x.slots v.delta) (fun _ ↦ x.R) (slotW x) (fun _ _ _ ↦ True) (fun _ ↦ 2) x.stp e :=
  slices_run hp hst hj fun _ _ hc hx hR ↦ task_ok hx hp (Nat.lt_of_le_of_lt hc.2.1 hj.tasks) (hv.agree (fun _ h ↦ .inl h) hR) hf hc.2.1

#guard_axioms slices_claims
#guard_axioms slices_use

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
