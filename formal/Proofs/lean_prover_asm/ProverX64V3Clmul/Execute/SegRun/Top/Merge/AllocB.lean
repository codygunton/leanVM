module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.AllocA

/-!
# `merge`'s head in `segments::run` (x86-64): `wSteps` and `wAllocB`

At `cSteps` (`2317`) `run.steps += r.steps` (`segments.rs:374`, the `Run`'s word `264` plus
output `j`'s, `stepsSum`); its walk `wSteps` has three leaves (`steps_step`):

- `4339` (`cFailA`, `k0`) when the sum is past `MAX_STEPS = 2 ^ 27` (`cond_over`);
- `2437` (`cCmp`, `k1`) when the run has no streams (`len`, ghost `52`, zero; `B` the dangling
  `8`);
- the call of `__rust_alloc(8 len, 8)` returning to `2339` (`cAllocB`, `k2`) otherwise.

Each writes only `limS`. At `cAllocB` `__rust_alloc` has returned `B` (RAX, ghost `73`); its
walk `wAllocB` writes nothing and has four leaves (`allocB_step`):

- `5086` when `B` is null: a stop entry (`wStop5086_ok`), so the run stops (`stop_leaf_frame`);
- `2363` (`cVecB16`, `k16`) when `len ≥ 17`, `2413` (`cVecB4`, `k4`) when `5 ≤ len < 17`,
  `2430` (`cOneB`, `k1`) when `len < 5`, all with `B ≠ 0` (`cond_ge`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

public section

/-! ## The conditions -/

section
variable [Kraken.Labels]

/-- `run.steps + r.steps`: the `Run`'s word `264` (region `4`) plus output `j`'s (region `13`). -/
@[expose] def stepsSum : Sym := .bin .add .W64 (.load 13 264 8) (.load 4 264 8)

/-- **A count past `MAX_STEPS`** (`2 ^ 27`, unsigned `cmp`, `ja`). -/
theorem cond_over {E : Env} {x : Sym} {b : Bool}
    (h : (SBool.and (SBool.cmp .ult .W64 x (.lit 134217728)).not
      (SBool.cmp .eq .W64 x (.lit 134217728)).not).eval E = b) :
    134217728 < (x.eval E).toNat ↔ b = true := by
  have e : (BitVec.ofNat 64 134217728).toNat = 134217728 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by norm_num)
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h
  subst h
  generalize x.eval E = v
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, BitVec.toNat_ne, e]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    omega

/-- **A count at least `k`** (unsigned `cmp`, `jae`). -/
theorem cond_ge {E : Env} {x : Sym} {k : Nat} (hk : k < 2 ^ 64) {b : Bool}
    (h : (SBool.cmp .ult .W64 x (.lit k)).not.eval E = b) : k ≤ (x.eval E).toNat ↔ b = true := by
  have e : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hk
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h
  subst h
  generalize x.eval E = v
  simp only [Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, e]
  exact Nat.not_lt.symm

end

/-! ## `wSteps` -/

section
variable [Host] {c : Ctx}

/-- **`wSteps`'s step** from `cSteps` (ghosts `g`): with the steps' sum (`stepsSum`) past
`2 ^ 27` the machine is at `cFailA` (`k0`); else with no streams (`g 52 = 0`) at `cCmp` (`k1`),
with some it calls `__rust_alloc` (`k2`, the call's leaf); memory changed only in `limS`. -/
theorem steps_step (hp : Placed code c.k) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cSteps P g st) {R : MachineState → Prop}
    (k0 : ∀ st' : MachineState, 134217728 < (stepsSum.eval (cSteps.envAt c.k g st.data)).toNat →
      Match (cSteps.envAt c.k g st.data) wSteps.S0 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cSteps.envAt c.k g st.data) limS) →
      st'.pc = Host.addrOf (c.k + cFailA.i) → Eventually (step1 Host.exe) R st')
    (k1 : ∀ st' : MachineState, (stepsSum.eval (cSteps.envAt c.k g st.data)).toNat ≤ 134217728 →
      g 52 = 0#64 → Match (cSteps.envAt c.k g st.data) wSteps.S1 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cSteps.envAt c.k g st.data) limS) →
      st'.pc = Host.addrOf (c.k + cCmp.i) → Eventually (step1 Host.exe) R st')
    (k2 : ∀ st1 : MachineState, (stepsSum.eval (cSteps.envAt c.k g st.data)).toNat ≤ 134217728 →
      g 52 ≠ 0#64 → Match (cSteps.envAt c.k g st.data) wSteps.S2 st1.data →
      SameOutside st.data.dmem st1.data.dmem (InLim (cSteps.envAt c.k g st.data) limS) →
      Stop.Ok (cSteps.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2339) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  set E := cSteps.envAt c.k g st.data
  have hle : ∀ {b : Bool}, (SBool.and (SBool.cmp .ult .W64 stepsSum (.lit 134217728)).not
      (SBool.cmp .eq .W64 stepsSum (.lit 134217728)).not).eval E = b → b = false →
      (stepsSum.eval E).toNat ≤ 134217728 := fun hc hb ↦
    Nat.le_of_not_lt fun h ↦ absurd ((cond_over hc).mp h) (by rw [hb]; decide)
  refine At2.walk hp hA wSteps ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `4339` (`cFailA`): past `MAX_STEPS`
    exact k0 st' ((cond_over hc.1).mpr rfl) hm (hm.sameOutside_within hA.wf wSteps_within.1) hpc
  · -- `2437` (`cCmp`): no streams
    exact k1 st' (hle hc.2.1 rfl) ((cond_nz hc.1).mpr rfl) hm
      (hm.sameOutside_within hA.wf wSteps_within.2.1) hpc
  · -- the call of `__rust_alloc(8 len, 8)`
    exact k2 st1 (hle hc.2.1 rfl) (fun h ↦ absurd ((cond_nz hc.1).mp h) (by decide)) hm
      (hm.sameOutside_within hA.wf wSteps_within.2.2) hpc

end

/-! ## `wAllocB` -/

section
variable [Host] {c : Ctx}

/-- **`wAllocB`'s step** from `cAllocB` (ghosts `g`, `Sofar` at its memory): a null `B` (ghost
`73`) stops the run (`R` holds at a stop: `hR`); otherwise, `len` the ghost `52`, the machine is at
`cVecB16` for `len ≥ 17` (`k16`), `cVecB4` for `5 ≤ len < 17` (`k4`) or `cOneB` for `len < 5`
(`k1`), `B ≠ 0`, memory as at `cAllocB`. -/
theorem allocB_step (hp : Placed code c.k) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocB P g st) {σ : RtState}
    {lv : List Region} {tb : Option GPowHdr} (hso : Sofar c σ lv tb st.data.dmem)
    {R : MachineState → Prop} (hR : ∀ st', AtStop st' → R st')
    (k16 : ∀ st' : MachineState, 17 ≤ (g 52).toNat → g 73 ≠ 0 →
      Match (cAllocB.envAt c.k g st.data) wAllocB.S1 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocB.envAt c.k g st.data) []) →
      st'.pc = Host.addrOf (c.k + cVecB16.i) → Eventually (step1 Host.exe) R st')
    (k4 : ∀ st' : MachineState, 5 ≤ (g 52).toNat → (g 52).toNat < 17 → g 73 ≠ 0 →
      Match (cAllocB.envAt c.k g st.data) wAllocB.S2 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocB.envAt c.k g st.data) []) →
      st'.pc = Host.addrOf (c.k + cVecB4.i) → Eventually (step1 Host.exe) R st')
    (k1 : ∀ st' : MachineState, (g 52).toNat < 5 → g 73 ≠ 0 →
      Match (cAllocB.envAt c.k g st.data) wAllocB.S3 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocB.envAt c.k g st.data) []) →
      st'.pc = Host.addrOf (c.k + cOneB.i) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set E := cAllocB.envAt c.k g st.data
  have hnz : ∀ {b : Bool},
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 73) (.var 73)) (.lit 0)).eval E = b →
      b = false → g 73 ≠ 0 := fun hc hb h0 ↦ by
    have := (cond_nz hc).mp h0
    rw [hb] at this
    exact absurd this (by decide)
  have hge : ∀ {k : Nat} {b : Bool}, k < 2 ^ 64 →
      (SBool.cmp .ult .W64 (.var 52) (.lit k)).not.eval E = b → (k ≤ (g 52).toNat ↔ b = true) :=
    fun hk hc ↦ cond_ge hk hc
  obtain ⟨lf, l, ri, hw, hs, hl⟩ := wStop5086_ok
  refine At2.walk hp hA wAllocB ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5086`: `B` null, a stop entry
    exact (stop_leaf_frame hp hA rfl hso hm wAllocB_rsp0 hw hs hl hpc).mono fun _ h ↦ hR _ h
  · -- `2363` (`cVecB16`): `len ≥ 17`
    exact k16 st' ((hge (by norm_num) hc.1).mpr rfl) (hnz hc.2.2.1 rfl) hm
      (hm.sameOutside_within hA.wf wAllocB_within.1) hpc
  · -- `2413` (`cVecB4`): `5 ≤ len < 17`
    exact k4 st' ((hge (by norm_num) hc.2.1).mpr rfl)
      (Nat.lt_of_not_le fun h ↦ absurd ((hge (by norm_num) hc.1).mp h) (by decide))
      (hnz hc.2.2.1 rfl) hm (hm.sameOutside_within hA.wf wAllocB_within.2.1) hpc
  · -- `2430` (`cOneB`): `len < 5`
    exact k1 st' (Nat.lt_of_not_le fun h ↦ absurd ((hge (by norm_num) hc.1).mp h) (by decide))
      (hnz hc.2.1 rfl) hm (hm.sameOutside_within hA.wf wAllocB_within.2.2) hpc

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
