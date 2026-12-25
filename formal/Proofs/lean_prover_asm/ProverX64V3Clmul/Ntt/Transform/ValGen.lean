module

public import ProverX64V3Clmul.Ntt.Transform.ValCore

/-!
# Site-generic facts for `transform`'s dispatches

Facts that the hand-over's proof states for its own site, stated here for any site and any block size, so that the
deep pass's segment can use them too. The hand-over's copies stay in place until a later change removes them.

- `blk_succ_le`, `blk_lt`: block `i` of `b` rows of `rows` rows is in them (the hand-over's
  `mul_lt_of_lt_div'` and `blk_lt`, at `b = 2^k`).
- `runClaims_get_off`: the claims, in any order, keep each byte off the footprints that each claim's effect can
  change (the hand-over's `runClaims_get_off`, at footprints `W c` and the blocks `B` of the claim's result).
- `JobSpecInLive.jobSpec`: the trampoline's contract of the linearizable route gives the race-free route's
  (`JobSpec`) when every byte is among `Fresh` (a job with no sink).
- `Call.rtAt`, `Call.rtAt_spec`: a runtime and scratches of `Call.DoneAt` with the blocks `bs` and `Call.HeapAt` at
  a head's data, if any (the hand-over's `Call.hoRt`, at `bs = []`).
-/

namespace ProverX64V3Clmul.Ntt

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit

@[expose] public section

/-- **Block `i` of `b` rows of `rows` rows ends in them.** -/
theorem blk_succ_le {rows b i : Nat} (hi : i < rows / b) : (i + 1) * b ≤ rows := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at hi
  · exact (Nat.le_div_iff_mul_le hb).mp hi

/-- **Block `i` of `b` rows of `rows` rows starts in them.** -/
theorem blk_lt {rows b i : Nat} (hi : i < rows / b) : i * b < rows := by
  have h1 := blk_succ_le hi
  have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  rw [Nat.succ_mul] at h1
  omega

/-- **The claims keep each byte off their footprints**: for claims `π` whose effect on each memory `d` changes
only the bytes `F c d`, none of which is `q`, the claims in order keep `q`. -/
theorem runClaims_get_off {eff : Claim → DataMem → DataMem} {F : Claim → DataMem → BitVec 64 → Prop}
    {q : BitVec 64} : ∀ (π : List Claim), (∀ c ∈ π, ∀ d, SameOutside d (eff c d) (F c d)) →
      (∀ c ∈ π, ∀ d, ¬ F c d q) → ∀ d : DataMem, (runClaims eff π d).get? q = d.get? q
  | [], _, _, _ => rfl
  | c :: π, hc, hq, d =>
    (runClaims_get_off π (fun c' h ↦ hc c' (List.mem_cons_of_mem _ h))
      (fun c' h ↦ hq c' (List.mem_cons_of_mem _ h)) (eff c d)).trans
      (hc c List.mem_cons_self d q (hq c List.mem_cons_self d))

/-- **The trampoline's contract of the race-free route from the linearizable route's**: `JobSpecInLive` with
every byte among `Fresh` (the precondition's `RtMem` clause then holds always) gives `JobSpec`, the claims' bound
on their live blocks (`Live`) and `HeapOld` dropped. -/
theorem JobSpecInLive.jobSpec [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh : BitVec 64 → Prop}
    {Live : LiveBound} (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh Live)
    (hF : ∀ q, Fresh q) : JobSpec rt S T tbs off job cell Inv J Ready eff Same H := by
  intro c hc σ lines m hpre
  refine (h c hc σ lines m ⟨hpre, fun p _ ↦ hF p⟩).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', hcp, hst, hjh, -, -⟩
  exact ⟨hpc, hsp, σ', lines', hcp, hst, hjh⟩

end

end ProverX64V3Clmul.Ntt

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

section
variable [Kraken.Labels] {c : Call}

open Classical in
/-- **A runtime and scratches at a head's data** `d`, the sink called on the blocks `bs`: some of `Call.DoneAt` and
`Call.HeapAt` there, if any. -/
noncomputable def Call.rtAt (c : Call) (bs : List Nat) (d : MachineData) : RtState × (Nat → BitVec 64 × Nat) :=
  if hx : ∃ σ l, c.DoneAt bs σ l d ∧ c.HeapAt σ l d then (hx.choose, hx.choose_spec.choose) else (c.σ, c.sc.lines)

/-- The chosen runtime and scratches are some of `Call.DoneAt` and `Call.HeapAt` where any are. -/
theorem Call.rtAt_spec {bs : List Nat} {d : MachineData} (hx : ∃ σ l, c.DoneAt bs σ l d ∧ c.HeapAt σ l d) :
    c.DoneAt bs (c.rtAt bs d).1 (c.rtAt bs d).2 d ∧ c.HeapAt (c.rtAt bs d).1 (c.rtAt bs d).2 d := by
  unfold Call.rtAt
  simp only [hx, ↓reduceDIte]
  exact hx.choose_spec.choose_spec

end

end

end ProverX64V3Clmul.Ntt.Transform
