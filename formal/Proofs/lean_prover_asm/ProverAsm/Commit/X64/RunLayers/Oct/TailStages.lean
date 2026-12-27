module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageWalks

/-!
# The radix-8 closure: a group's last lanes, the schedule's steps

`cT_step`: from the schedule's cut `q` to a later one. `cT10_step`: from its last cut to the outputs `cO big`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-- The next cuts are later ones. -/
theorem nxt_lt : ∀ q < 10, ∀ al ∈ nxt q, q < al.1 ∧ al.1 < 11 := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **A step of the schedule**: on to a later cut. -/
theorem cT_step (C : OConf tr Rd Wr S a m0) (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {q : Nat} (hq : q < 10) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cT q) (PT q S a m0 s) g st) :
    Eventually tr (fun st' => ∃ q', (q < q' ∧ q' < 11) ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cT q')
      (PT q' S a m0 s) g' st' ∧ g' 57 = g 57) st := by
  obtain ⟨i, c, hP⟩ := hA.p
  have key : ∀ {lv : List Leaf}, run code jt (cutsFor 0) (cT q).i (cT q).S = some lv →
      lv.all (fun lf => retB (cT q) lf.stop && (false || (nxt q).any fun al =>
        altOk true false (cT q) (laneL (stg q).Y (stg q).F) (ghS 200) (stg q).z al lf)) = true →
      Eventually tr (fun st' => ∃ q', (q < q' ∧ q' < 11) ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cT q')
        (PT q' S a m0 s) g' st' ∧ g' 57 = g 57) st := fun hw hc =>
    (stg_run C hp h hS (big := false) hA hP (fun h => nomatch h) hw hc).monoR fun _ ⟨al, hal, g', hA', e57⟩ =>
      ⟨al.1, nxt_lt q hq al hal, g', ⟨hA'.pc, hA'.fixed, hA'.wf, hA'.m, hA'.kept, hA'.frame, hA'.outer, hA'.born,
        i, c, hA'.p.1⟩, e57⟩
  interval_cases q
  · have hc := kT0
    rw [wT0, Option.getD_some] at hc
    exact key wT0 hc
  · have hc := kT1
    rw [wT1, Option.getD_some] at hc
    exact key wT1 hc
  · have hc := kT2
    rw [wT2, Option.getD_some] at hc
    exact key wT2 hc
  · have hc := kT3
    rw [wT3, Option.getD_some] at hc
    exact key wT3 hc
  · have hc := kT4
    rw [wT4, Option.getD_some] at hc
    exact key wT4 hc
  · have hc := kT5
    rw [wT5, Option.getD_some] at hc
    exact key wT5 hc
  · have hc := kT6
    rw [wT6, Option.getD_some] at hc
    exact key wT6 hc
  · have hc := kT7
    rw [wT7, Option.getD_some] at hc
    exact key wT7 hc
  · have hc := kT8
    rw [wT8, Option.getD_some] at hc
    exact key wT8 hc
  · have hc := kT9
    rw [wT9, Option.getD_some] at hc
    exact key wT9 hc

/-- **The schedule's last step**: on to the outputs, with `r ≥ 4` the rows' first halves as regions. -/
theorem cT10_step (C : OConf tr Rd Wr S a m0) (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cT 10) (PT 10 S a m0 s) g st) :
    Eventually tr (fun st' => ∃ big g', At2 k m0 48 (OutB S a m0) (HB a) (cO big) (PO S a m0 s big) g' st' ∧
      g' 57 = g 57) st := by
  obtain ⟨i, c, hP⟩ := hA.p
  have key : ∀ {big : Bool} {lv : List Leaf}, (big = true ↔ c + 4 ≤ a.n) →
      run code jt (cutsFor 0) (cT 10).i (cT 10).S = some lv →
      lv.all (fun lf => retB (cT 10) lf.stop && (false || (nxt 10).any fun al =>
        altOk true big (cT 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true →
      Eventually tr (fun st' => ∃ big g', At2 k m0 48 (OutB S a m0) (HB a) (cO big) (PO S a m0 s big) g' st' ∧
        g' 57 = g 57) st := fun {big _} hb hw hc =>
    (stg_run C hp h hS (big := big) hA hP hb.mp hw hc).monoR fun _ ⟨al, hal, g', hA', e57⟩ => by
      have h11 : al.1 = 11 := (show ∀ al ∈ nxt 10, al.1 = 11 by decide) al hal
      rw [h11] at hA'
      exact ⟨big, g', ⟨hA'.pc, hA'.fixed, hA'.wf, hA'.m, hA'.kept, hA'.frame, hA'.outer, hA'.born,
        i, c, hA'.p.1, hb, hA'.p.2⟩, e57⟩
  by_cases hc4 : c + 4 ≤ a.n
  · have hc := kT10b
    rw [wT10, Option.getD_some] at hc
    exact key (big := true) ⟨fun _ => hc4, fun _ => rfl⟩ wT10 hc
  · have hc := kT10
    rw [wT10, Option.getD_some] at hc
    exact key (big := false) ⟨fun h => absurd h (by decide), fun h => absurd h hc4⟩ wT10 hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
