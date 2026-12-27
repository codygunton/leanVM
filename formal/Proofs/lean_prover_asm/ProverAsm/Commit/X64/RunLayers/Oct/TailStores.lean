module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoresS
public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoresN
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoads

/-!
# The radix-8 closure: a group's last lanes, the stores' steps

`cO_walk`, `cS_walk`: the stores' walks (`TailStoresS`, `TailStoresN`), each leaf by `stLive`: the `memcpy` of the next
output half-row into `cS s k'`, or the group's end.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **The outputs** (`cO s big`): the first store's `memcpy`, or with `r = 4` the group's end. -/
theorem cO_walk (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s big : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cO s big) (PO S a m0 s big) g st) :
    Eventually tr (AfterS k S a m0 s (if big then 1 else 0) g) st := by
  cases s <;> cases big
  · have hc := kOnn
    rw [wOnn, Option.getD_some] at hc
    exact cOn_step C hp hmc hSm h hS hA wOnn hc
  · have hc := kObn
    rw [wObn, Option.getD_some] at hc
    exact cOb_step C hp hmc hSm h hS hA wObn hc
  · have hc := kOns
    rw [wOns, Option.getD_some] at hc
    exact cOn_step C hp hmc hSm h hS hA wOns hc
  · have hc := kObs
    rw [wObs, Option.getD_some] at hc
    exact cOb_step C hp hmc hSm h hS hA wObs hc

/-- **A store** (`cS s k`): the next output half-row's `memcpy`, or the group's end. -/
theorem cS_walk (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk : kk < 16) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS s kk) (POut S a m0 s kk) g st) :
    Eventually tr (AfterS k S a m0 s (nxtL kk) g) st := by
  cases s with
  | true =>
    interval_cases kk
    · have hc := kS0s
      rw [wS0s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 0) rfl (by decide) hA wS0s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS1s
      rw [wS1s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 1) rfl (by decide) hA wS1s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS2s
      rw [wS2s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 2) rfl (by decide) hA wS2s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS3s
      rw [wS3s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 3) rfl (by decide) hA wS3s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS4s
      rw [wS4s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 4) rfl (by decide) hA wS4s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS5s
      rw [wS5s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 5) rfl (by decide) hA wS5s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS6s
      rw [wS6s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 6) rfl (by decide) hA wS6s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS7s
      rw [wS7s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 7) rfl (by decide) hA wS7s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS8s
      rw [wS8s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 8) rfl (by decide) hA wS8s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS9s
      rw [wS9s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 9) rfl (by decide) hA wS9s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS10s
      rw [wS10s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 10) rfl (by decide) hA wS10s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS11s
      rw [wS11s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 11) rfl (by decide) hA wS11s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS12s
      rw [wS12s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 12) rfl (by decide) hA wS12s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE _ hnc => len4_eval ht hE hnc)
    · have hc := kS13s
      rw [wS13s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 13) rfl (by decide) hA wS13s hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS14s
      rw [wS14s, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 14) rfl (by decide) hA wS14s hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide))
    · have hc := kS15s
      rw [wS15s, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 15) rfl (by decide) hA wS15s hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
  | false =>
    interval_cases kk
    · have hc := kS0n
      rw [wS0n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 0) rfl (by decide) hA wS0n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS1n
      rw [wS1n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 1) rfl (by decide) hA wS1n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS2n
      rw [wS2n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 2) rfl (by decide) hA wS2n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS3n
      rw [wS3n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 3) rfl (by decide) hA wS3n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS4n
      rw [wS4n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 4) rfl (by decide) hA wS4n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS5n
      rw [wS5n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 5) rfl (by decide) hA wS5n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS6n
      rw [wS6n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 6) rfl (by decide) hA wS6n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS7n
      rw [wS7n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 7) rfl (by decide) hA wS7n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS8n
      rw [wS8n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 8) rfl (by decide) hA wS8n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS9n
      rw [wS9n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 9) rfl (by decide) hA wS9n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS10n
      rw [wS10n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 10) rfl (by decide) hA wS10n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
    · have hc := kS11n
      rw [wS11n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 11) rfl (by decide) hA wS11n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS12n
      rw [wS12n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 12) rfl (by decide) hA wS12n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
        (fun _ => fun ht hE _ hnc => len4_eval ht hE hnc)
    · have hc := kS13n
      rw [wS13n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 13) rfl (by decide) hA wS13n hc
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
    · have hc := kS14n
      rw [wS14n, Option.getD_some] at hc
      exact cSe_step C hp hmc hSm h hS (kk := 14) rfl (by decide) hA wS14n hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide))
    · have hc := kS15n
      rw [wS15n, Option.getD_some] at hc
      exact cSo_step C hp hmc hSm h hS (kk := 15) rfl (by decide) hA wS15n hc
        (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
