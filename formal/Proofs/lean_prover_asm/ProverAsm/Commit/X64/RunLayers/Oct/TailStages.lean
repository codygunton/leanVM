module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStagesS
public import ProverAsm.Commit.X64.RunLayers.Oct.TailStagesN

/-!
# The radix-8 closure: a group's last lanes, the schedule's steps

`cT_step`: from the schedule's cut `q` to a later one. `cT10_step`: from its last cut to the outputs `cO s big`.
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
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cT s q) (PT q S a m0 s) g st) :
    Eventually tr (fun st' => ∃ q', (q < q' ∧ q' < 11) ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cT s q')
      (PT q' S a m0 s) g' st' ∧ g' 57 = g 57) st := by
  obtain ⟨i, c, hP⟩ := hA.p
  have key : ∀ {lv : List Leaf}, run code (jumpTable code) (cutsFor 0) (cT s q).i (cT s q).S = some lv →
      lv.all (fun lf => retB (cT s q) lf.stop && (false || (nxt q).any fun al =>
        altOk s false (cT s q) (laneL (stg q).Y (stg q).F) (ghS 200) (stg q).z al lf)) = true →
      Eventually tr (fun st' => ∃ q', (q < q' ∧ q' < 11) ∧ ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (cT s q')
        (PT q' S a m0 s) g' st' ∧ g' 57 = g 57) st := fun hw hc =>
    (stg_run C hp h hS (big := false) hA hP (fun h => nomatch h) hw hc).monoR fun _ ⟨al, hal, g', hA', e57⟩ =>
      ⟨al.1, nxt_lt q hq al hal, g', ⟨hA'.pc, hA'.fixed, hA'.wf, hA'.m, hA'.kept, hA'.frame, hA'.outer, hA'.born,
        i, c, hA'.p.1⟩, e57⟩
  cases s with
  | true =>
    interval_cases q
    · have hc := kT0s
      rw [wT0s, Option.getD_some] at hc
      exact key wT0s hc
    · have hc := kT1s
      rw [wT1s, Option.getD_some] at hc
      exact key wT1s hc
    · have hc := kT2s
      rw [wT2s, Option.getD_some] at hc
      exact key wT2s hc
    · have hc := kT3s
      rw [wT3s, Option.getD_some] at hc
      exact key wT3s hc
    · have hc := kT4s
      rw [wT4s, Option.getD_some] at hc
      exact key wT4s hc
    · have hc := kT5s
      rw [wT5s, Option.getD_some] at hc
      exact key wT5s hc
    · have hc := kT6s
      rw [wT6s, Option.getD_some] at hc
      exact key wT6s hc
    · have hc := kT7s
      rw [wT7s, Option.getD_some] at hc
      exact key wT7s hc
    · have hc := kT8s
      rw [wT8s, Option.getD_some] at hc
      exact key wT8s hc
    · have hc := kT9s
      rw [wT9s, Option.getD_some] at hc
      exact key wT9s hc
  | false =>
    interval_cases q
    · have hc := kT0n
      rw [wT0n, Option.getD_some] at hc
      exact key wT0n hc
    · have hc := kT1n
      rw [wT1n, Option.getD_some] at hc
      exact key wT1n hc
    · have hc := kT2n
      rw [wT2n, Option.getD_some] at hc
      exact key wT2n hc
    · have hc := kT3n
      rw [wT3n, Option.getD_some] at hc
      exact key wT3n hc
    · have hc := kT4n
      rw [wT4n, Option.getD_some] at hc
      exact key wT4n hc
    · have hc := kT5n
      rw [wT5n, Option.getD_some] at hc
      exact key wT5n hc
    · have hc := kT6n
      rw [wT6n, Option.getD_some] at hc
      exact key wT6n hc
    · have hc := kT7n
      rw [wT7n, Option.getD_some] at hc
      exact key wT7n hc
    · have hc := kT8n
      rw [wT8n, Option.getD_some] at hc
      exact key wT8n hc
    · have hc := kT9n
      rw [wT9n, Option.getD_some] at hc
      exact key wT9n hc

/-- **The schedule's last step**: on to the outputs, with `r ≥ 4` the rows' first halves as regions. -/
theorem cT10_step (C : OConf tr Rd Wr S a m0) (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cT s 10) (PT 10 S a m0 s) g st) :
    Eventually tr (fun st' => ∃ big g', At2 k m0 48 (OutB S a m0) (HB a) (cO s big) (PO S a m0 s big) g' st' ∧
      g' 57 = g 57) st := by
  obtain ⟨i, c, hP⟩ := hA.p
  have key : ∀ {big : Bool} {lv : List Leaf}, (big = true ↔ c + 4 ≤ a.n) →
      run code (jumpTable code) (cutsFor 0) (cT s 10).i (cT s 10).S = some lv →
      lv.all (fun lf => retB (cT s 10) lf.stop && (false || (nxt 10).any fun al =>
        altOk s big (cT s 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true →
      Eventually tr (fun st' => ∃ big g', At2 k m0 48 (OutB S a m0) (HB a) (cO s big) (PO S a m0 s big) g' st' ∧
        g' 57 = g 57) st := fun {big _} hb hw hc =>
    (stg_run C hp h hS (big := big) hA hP hb.mp hw hc).monoR fun _ ⟨al, hal, g', hA', e57⟩ => by
      have h11 : al.1 = 11 := (show ∀ al ∈ nxt 10, al.1 = 11 by decide) al hal
      rw [h11] at hA'
      exact ⟨big, g', ⟨hA'.pc, hA'.fixed, hA'.wf, hA'.m, hA'.kept, hA'.frame, hA'.outer, hA'.born,
        i, c, hA'.p.1, hb, hA'.p.2⟩, e57⟩
  by_cases hc4 : c + 4 ≤ a.n
  · have hb : true = true ↔ c + 4 ≤ a.n := ⟨fun _ => hc4, fun _ => rfl⟩
    cases s with
    | true =>
      have hc := kT10sb
      rw [wT10s, Option.getD_some] at hc
      exact key hb wT10s hc
    | false =>
      have hc := kT10nb
      rw [wT10n, Option.getD_some] at hc
      exact key hb wT10n hc
  · have hb : false = true ↔ c + 4 ≤ a.n := ⟨fun h => absurd h (by decide), fun h => absurd h hc4⟩
    cases s with
    | true =>
      have hc := kT10s
      rw [wT10s, Option.getD_some] at hc
      exact key hb wT10s hc
    | false =>
      have hc := kT10n
      rw [wT10n, Option.getD_some] at hc
      exact key hb wT10n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
