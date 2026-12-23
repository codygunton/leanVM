module

public import ProverX64V3Clmul.Execute.SegRun.Worker.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Worker.Next

/-!
# The segment worker (x86-64) meets its contract, given its segments' steps

`worker_spec_of`: placed anywhere, with every cut of a segment's body (nodes `2` to `46`) stepping
to a cut of lower measure, the return or a stop (`BodySteps`), the worker returns as `WorkerPost`
says or stops (`WorkerSpec`). The proof walks the table of cuts (`node`, `fact`, `heap`) by
`Cfg.spec2`: the entry (`entry_step`), the head (`head_step`), the body, the last cut (`outW_step`)
and the return (`fin_step`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Execute (GPowTable)
open ProverAsm.Model.Segments (SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host] {k : Nat}

/-- **The body's steps**: from each cut of a segment's body, nodes `2` to `46`. -/
@[expose] def BodySteps (k : Nat) (c : Call T) : Prop :=
  ∀ j, 2 ≤ j → j ≤ 46 → ∀ g st, At2 k c.m0 frameSize c.Out (heap c j) (node j) (fact c j) g st →
    Goal k c j g st

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- The measure at a segment's cut, below the entry's. -/
theorem μ_lt_entry {c : Call T} {j : Nat} (hj : 1 ≤ j) {g g' : Nat → BitVec 64}
    {d d' : MachineData} : μ c j g' d' < μ c 0 g d := by
  simp only [μ, ↓reduceIte]
  split
  · omega
  split
  · exact Nat.two_pow_pos _
  have hi : c.hi < 2 ^ 64 := (reg c.m0 .rdx).isLt
  have hin := inner_lt j g'
  have hph : phOf j ≤ 60 * 2 ^ 150 := by
    unfold phOf ph; split
    · exact Nat.mul_le_mul_right _ (by omega)
    split <;> exact Nat.mul_le_mul_right _ (by omega)
  have h1 : (c.hi - (g' 26).toNat) * 2 ^ 160 ≤ 2 ^ 64 * 2 ^ 160 :=
    Nat.mul_le_mul_right _ (by omega)
  have e1 : (2 : Nat) ^ 64 * 2 ^ 160 = 2 ^ 224 := by rw [← Nat.pow_add]
  have e2 : (2 : Nat) ^ 230 = 64 * 2 ^ 224 := by rw [show 230 = 6 + 224 from rfl, Nat.pow_add]
  have e3 : (2 : Nat) ^ 224 = 2 ^ 74 * 2 ^ 150 := by rw [← Nat.pow_add]
  rw [e2]
  rw [e1] at h1
  rw [e3] at h1 ⊢
  generalize (2 : Nat) ^ 150 = P at *
  have : 61 * P ≤ 2 ^ 74 * P := Nat.mul_le_mul_right _ (by decide)
  have : 2 ^ 74 * P + 61 * P ≤ 64 * (2 ^ 74 * P) := by omega
  omega

/-- **Every cut's step**, the body's given. -/
theorem step (hp : Placed code k) {c : Call T} (he : c.Entry) (hmal : MallocSpec c.rt c.S)
    (hbody : BodySteps k c) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 frameSize c.Out (heap c j) (node j) (fact c j) g st) : Goal k c j g st := by
  match j, hA with
  | 0, hA =>
    exact (entry_step hp he hA).mono fun st' h ↦ h.elim
      (fun ⟨g', h⟩ ↦ .inr ⟨1, g', h, μ_lt_entry le_rfl⟩)
      fun ⟨g', h⟩ ↦ .inr ⟨finIdx, g', h, μ_lt_entry (by decide)⟩
  | 1, hA => exact head_step hp he hmal hA
  | j + 2, hA =>
    if h46 : j + 2 ≤ 46 then exact hbody (j + 2) (by omega) h46 g st hA
    else if h47 : j + 2 = 47 then
      rw [h47] at hA ⊢; exact outW_step hp he hA
    else
      have e : node (j + 2) = fin := by
        obtain ⟨i, hi⟩ : ∃ i, j = i + 46 := ⟨j - 46, by omega⟩
        subst hi; rfl
      have e' : fact c (j + 2) = Pfin c := by
        obtain ⟨i, hi⟩ : ∃ i, j = i + 46 := ⟨j - 46, by omega⟩
        subst hi; rfl
      have hA' : At2 k c.m0 frameSize c.Out c.H fin (Pfin c) g st := by
        rw [← e, ← e']; exact hA
      exact (fin_step hp he hA').mono fun _ h ↦ .inl (.inl h)

/-- **The segment worker meets its contract**, the runtime's `malloc` meeting its own and every
segment's body stepping (`BodySteps`). -/
theorem worker_spec_of (hp : Placed code k) {K : WalkKit T} {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S)
    (hbody : ∀ c : Call T, c.K = K → c.rt = rt → c.S = S → c.Entry →
      WorkerRoom c.plan c.s c.p c.bs c.m0 → BodySteps k c) :
    WorkerSpec K rt S := by
  intro σ plan s p bs E hc hd ha hp' hs hcv es pcs pg n m0 ⟨hpre, hroom⟩
  let c : Call T := ⟨K, rt, S, σ, plan, s, p, bs, E, hc, hd, ha, hp', hs, hcv, es, pcs, pg, n, m0⟩
  have he : c.Entry := hpre
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  refine (Cfg.spec2 node (heap c) (fact c) (μ c)
    (step hp he hmal (hbody c rfl rfl rfl he hroom))
    (j := 0) (entry_at he)).mono fun st h ↦ ?_
  rcases h with h | h
  · exact .inl h
  · exact .inr h

end

end ProverX64V3Clmul.Execute.SegRun.Worker
