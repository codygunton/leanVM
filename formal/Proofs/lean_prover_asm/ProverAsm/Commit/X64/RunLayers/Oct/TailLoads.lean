module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsS
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadsN

/-!
# The radix-8 closure: a group's last lanes, the loads' steps

`cWh_walk`, `cL_walk`: the loads' walks (`TailLoadsS`, `TailLoadsN`), each leaf by `ldLive`: the next half-row's
`memcpy` into `cL s k'`, or the schedule.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-- The next cut after `cL s k`. -/
def nxtL (k : Nat) : Nat := if k + 2 < 16 then k + 2 else 16

/-- What the loads' edges set. -/
theorem sv_ld (s : Bool) :
    (∀ k < 16, k % 2 = 0 → ∀ t < 4, sv (σLd s k) (gh 200 0 (k / 2) 0 t) = .load 4 (40 + 8 * t) 8) ∧
    (∀ k < 16, k % 2 = 1 → ∀ t < 4, sv (σLd s k) (gh 200 0 (k / 2) 1 t) = .load 4 (40 + 8 * t) 8) ∧
    (∀ k < 15, k % 2 = 1 → ∀ t < 4,
      sv (σLd s k) (gh 200 0 (k / 2 + 1) 0 t) = .load (ldReg s (k / 2 + 1)) (8 * t) 8) ∧
    (∀ k < 16, ∀ q ∈ σLd s k, 200 + 4 * k ≤ q.1) ∧
    (∀ t < 4, sv (σWhole s 0) (gh 200 0 0 0 t) = .load (ldReg s 0) (8 * t) 8) ∧
    (∀ j < 8, ∀ t < 4, sv (σWE s) (gh 200 0 j 0 t) = .load (ldReg s j) (8 * t) 8) ∧
    (∀ q ∈ σWhole s 0, 200 ≤ q.1) := by
  cases s <;> decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **The first whole load** (`cWh`, `r ≥ 4`). -/
theorem cWh_walk (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cWh s) (PWh S a m0 s) g st) :
    Eventually tr (AfterL k S a m0 s 1 g) st := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := sv_ld s
  cases s with
  | true =>
    have hc := kWhs
    rw [wWhs, Option.getD_some] at hc
    exact cWh_step C hp hmc hSm h hS hA wWhs hc h1 h2 h3
  | false =>
    have hc := kWhn
    rw [wWhn, Option.getD_some] at hc
    exact cWh_step C hp hmc hSm h hS hA wWhn hc h1 h2 h3

/-- **A load** (`cL s k`): the next half-row's `memcpy`, or the schedule. -/
theorem cL_walk (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk : kk < 16) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cL s kk) (PL S a m0 s kk) g st) :
    Eventually tr (AfterL k S a m0 s (nxtL kk) g) st := by
  obtain ⟨hev, hodd, hwh, hkey, -⟩ := sv_ld s
  cases s with
  | true =>
    interval_cases kk
    · have hc := kL0s
      rw [wL0s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 0) rfl (by decide) hA wL0s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 0 (by decide) rfl) (hkey 0 (by decide))
    · have hc := kL1s
      rw [wL1s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 1) rfl (by decide) hA wL1s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 1 (by decide) rfl) (fun _ => hwh 1 (by decide) rfl) (hkey 1 (by decide))
    · have hc := kL2s
      rw [wL2s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 2) rfl (by decide) hA wL2s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 2 (by decide) rfl) (hkey 2 (by decide))
    · have hc := kL3s
      rw [wL3s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 3) rfl (by decide) hA wL3s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 3 (by decide) rfl) (fun _ => hwh 3 (by decide) rfl) (hkey 3 (by decide))
    · have hc := kL4s
      rw [wL4s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 4) rfl (by decide) hA wL4s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 4 (by decide) rfl) (hkey 4 (by decide))
    · have hc := kL5s
      rw [wL5s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 5) rfl (by decide) hA wL5s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 5 (by decide) rfl) (fun _ => hwh 5 (by decide) rfl) (hkey 5 (by decide))
    · have hc := kL6s
      rw [wL6s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 6) rfl (by decide) hA wL6s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 6 (by decide) rfl) (hkey 6 (by decide))
    · have hc := kL7s
      rw [wL7s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 7) rfl (by decide) hA wL7s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 7 (by decide) rfl) (fun _ => hwh 7 (by decide) rfl) (hkey 7 (by decide))
    · have hc := kL8s
      rw [wL8s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 8) rfl (by decide) hA wL8s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 8 (by decide) rfl) (hkey 8 (by decide))
    · have hc := kL9s
      rw [wL9s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 9) rfl (by decide) hA wL9s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 9 (by decide) rfl) (fun _ => hwh 9 (by decide) rfl) (hkey 9 (by decide))
    · have hc := kL10s
      rw [wL10s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 10) rfl (by decide) hA wL10s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 10 (by decide) rfl) (hkey 10 (by decide))
    · have hc := kL11s
      rw [wL11s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 11) rfl (by decide) hA wL11s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 11 (by decide) rfl) (fun _ => hwh 11 (by decide) rfl) (hkey 11 (by decide))
    · have hc := kL12s
      rw [wL12s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 12) rfl (by decide) hA wL12s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 12 (by decide) rfl) (hkey 12 (by decide))
    · have hc := kL13s
      rw [wL13s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 13) rfl (by decide) hA wL13s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 13 (by decide) rfl) (fun _ => hwh 13 (by decide) rfl) (hkey 13 (by decide))
    · have hc := kL14s
      rw [wL14s, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 14) rfl (by decide) hA wL14s hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
        (hev 14 (by decide) rfl) (hkey 14 (by decide))
    · have hc := kL15s
      rw [wL15s, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 15) rfl (by decide) hA wL15s hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
        (hodd 15 (by decide) rfl) (fun h => absurd h (by decide)) (hkey 15 (by decide))
  | false =>
    interval_cases kk
    · have hc := kL0n
      rw [wL0n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 0) rfl (by decide) hA wL0n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 0 (by decide) rfl) (hkey 0 (by decide))
    · have hc := kL1n
      rw [wL1n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 1) rfl (by decide) hA wL1n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 1 (by decide) rfl) (fun _ => hwh 1 (by decide) rfl) (hkey 1 (by decide))
    · have hc := kL2n
      rw [wL2n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 2) rfl (by decide) hA wL2n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 2 (by decide) rfl) (hkey 2 (by decide))
    · have hc := kL3n
      rw [wL3n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 3) rfl (by decide) hA wL3n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 3 (by decide) rfl) (fun _ => hwh 3 (by decide) rfl) (hkey 3 (by decide))
    · have hc := kL4n
      rw [wL4n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 4) rfl (by decide) hA wL4n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 4 (by decide) rfl) (hkey 4 (by decide))
    · have hc := kL5n
      rw [wL5n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 5) rfl (by decide) hA wL5n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 5 (by decide) rfl) (fun _ => hwh 5 (by decide) rfl) (hkey 5 (by decide))
    · have hc := kL6n
      rw [wL6n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 6) rfl (by decide) hA wL6n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 6 (by decide) rfl) (hkey 6 (by decide))
    · have hc := kL7n
      rw [wL7n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 7) rfl (by decide) hA wL7n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 7 (by decide) rfl) (fun _ => hwh 7 (by decide) rfl) (hkey 7 (by decide))
    · have hc := kL8n
      rw [wL8n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 8) rfl (by decide) hA wL8n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 8 (by decide) rfl) (hkey 8 (by decide))
    · have hc := kL9n
      rw [wL9n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 9) rfl (by decide) hA wL9n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 9 (by decide) rfl) (fun _ => hwh 9 (by decide) rfl) (hkey 9 (by decide))
    · have hc := kL10n
      rw [wL10n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 10) rfl (by decide) hA wL10n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 10 (by decide) rfl) (hkey 10 (by decide))
    · have hc := kL11n
      rw [wL11n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 11) rfl (by decide) hA wL11n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 11 (by decide) rfl) (fun _ => hwh 11 (by decide) rfl) (hkey 11 (by decide))
    · have hc := kL12n
      rw [wL12n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 12) rfl (by decide) hA wL12n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hev 12 (by decide) rfl) (hkey 12 (by decide))
    · have hc := kL13n
      rw [wL13n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 13) rfl (by decide) hA wL13n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (hodd 13 (by decide) rfl) (fun _ => hwh 13 (by decide) rfl) (hkey 13 (by decide))
    · have hc := kL14n
      rw [wL14n, Option.getD_some] at hc
      exact cLe_step C hp hmc hSm h hS (kk := 14) rfl (by decide) hA wL14n hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
        (hev 14 (by decide) rfl) (hkey 14 (by decide))
    · have hc := kL15n
      rw [wL15n, Option.getD_some] at hc
      exact cLo_step C hp hmc hSm h hS (kk := 15) rfl (by decide) hA wL15n hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
        (hodd 15 (by decide) rfl) (fun h => absurd h (by decide)) (hkey 15 (by decide))

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
