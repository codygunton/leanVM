module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Dead
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaWalks

/-!
# The merge's first half in `segments::run` (x86-64): no walk reaches a panic

Each walk of the first half that has a leaf at a panic (`wHead` at `4958`, `wBucket` and
`wDeltaBucket` at `5094`) has that leaf's conditions false at every environment whose ghosts hold
the merge's facts (`Merge.Dead`): `j < L` (ghosts `128`, `132`), `used ≤ PAGE · pages` (ghosts `64`,
`66`). A step proof drops those leaves by these lemmas.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

public section

variable [Kraken.Labels]

/-- **`wHead` never reaches panic `4958`** when `j < L`. -/
theorem wHead_no4958 {env : Env} {j L : Nat} (h128 : env.vars 128 = BitVec.ofNat 64 j)
    (h132 : env.vars 132 = BitVec.ofNat 64 L) (hjL : j < L) (hL : L < 2 ^ 64) :
    ∀ lv, run code jumpTargets headCuts cHead.i cHead.S = some lv →
      ∀ lf ∈ lv, lf.stop = .at 4958 → ¬ CondsOk env lf.conds := by
  intro lv h
  rw [wHead] at h
  cases h
  have hd := dead4958 h128 h132 hjL hL
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro lf (rfl | rfl | rfl) hs hc
  · have h : SBool.eval env (SBool.cmp .eq .W64 (.var 128) (.var 132)) = true := hc.1
    rw [hd] at h
    exact absurd h (by decide)
  · exact absurd hs (by decide)
  · exact absurd hs (by decide)

/-- The used cells' bound, and a loaded `u32` cell. -/
theorem no5094 {env : Env} (hu : (env.vars 64).toNat ≤ 65536 * (env.vars 66).toNat)
    (hlt : ((SBool.cmp .ult .W64 (.var 64) (.load 14 0 4)).or
      (SBool.cmp .eq .W64 (.var 64) (.load 14 0 4))).eval env = false) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.load 14 0 4) (.lit 16)) (.var 66)).eval env = true :=
  dead5094 (load4_lt env 14 0) hu hlt

/-- **`wBucket` (the seeds' check) never reaches panic `5094`** when `used ≤ PAGE · pages`. -/
theorem wBucket_no5094 {env : Env} (hu : (env.vars 64).toNat ≤ 65536 * (env.vars 66).toNat) :
    ∀ lv, run code jumpTargets seedCuts cBucket.i cBucket.S = some lv →
      ∀ lf ∈ lv, lf.stop = .at 5094 → ¬ CondsOk env lf.conds := by
  intro lv h
  rw [wBucket] at h
  cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro lf (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) hs hc <;>
    first
    | exact absurd hs (by decide)
    | (obtain ⟨h1, h2, -⟩ := hc
       have h1' : (!SBool.eval env
           (SBool.cmp .ult .W64 (.bin .shr .W32 (.load 14 0 4) (.lit 16)) (.var 66))) = true := h1
       rw [no5094 hu h2] at h1'
       exact absurd h1' (by decide))

/-- **`wDeltaBucket` (the deltas) never reaches panic `5094`** when `used ≤ PAGE · pages`. -/
theorem wDeltaBucket_no5094 {env : Env}
    (hu : (env.vars 64).toNat ≤ 65536 * (env.vars 66).toNat) :
    ∀ lv, run code jumpTargets deltaCuts cDeltaBucket.i cDeltaBucket.S = some lv →
      ∀ lf ∈ lv, lf.stop = .at 5094 → ¬ CondsOk env lf.conds := by
  intro lv h
  rw [wDeltaBucket] at h
  cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro lf (rfl | rfl | rfl | rfl | rfl | rfl | rfl) hs hc <;>
    first
    | exact absurd hs (by decide)
    | (obtain ⟨h1, h2, -⟩ := hc
       have h1' : SBool.eval env
           (SBool.cmp .ult .W64 (.bin .shr .W32 (.load 14 0 4) (.lit 16)) (.var 66)) = false := h1
       rw [no5094 hu h2] at h1'
       exact absurd h1' (by decide))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
