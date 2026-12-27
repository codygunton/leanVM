module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreWalks
public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoads

/-!
# The radix-8 closure: a group's last lanes, the stores' steps

`cO_walk`, `cS_walk`: the stores' walks (`TailStoreWalks`), each leaf by `stLive`: the `memcpy` of the next
output half-row into `cS k'`, or the group's end.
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

/-- **The outputs** (`cO big`): the first store's `memcpy`, or with `r = 4` the group's end. -/
theorem cO_walk (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s big : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (cO big) (PO S a m0 s big) g st) :
    Eventually tr (AfterS k S a m0 s (if big then 1 else 0) g) st := by
  cases big
  · have hc := kOn s
    rw [wOn, Option.getD_some] at hc
    exact cOn_step C hp hmc hSm h hS hA wOn hc
  · have hc := kOb s
    rw [wOb, Option.getD_some] at hc
    exact cOb_step C hp hmc hSm h hS hA wOb hc

/-- **A store** (`cS k`): the next output half-row's `memcpy`, or the group's end. -/
theorem cS_walk (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {kk : Nat} (hk : kk < 16) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) (cS kk) (POut S a m0 s kk) g st) :
    Eventually tr (AfterS k S a m0 s (nxtL kk) g) st := by
  interval_cases kk
  · have hc := kS0 s
    rw [wS0, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 0) rfl (by decide) hA wS0 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  · have hc := kS1 s
    rw [wS1, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 1) rfl (by decide) hA wS1 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
  · have hc := kS2 s
    rw [wS2, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 2) rfl (by decide) hA wS2 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  · have hc := kS3 s
    rw [wS3, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 3) rfl (by decide) hA wS3 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
  · have hc := kS4 s
    rw [wS4, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 4) rfl (by decide) hA wS4 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  · have hc := kS5 s
    rw [wS5, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 5) rfl (by decide) hA wS5 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
  · have hc := kS6 s
    rw [wS6, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 6) rfl (by decide) hA wS6 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  · have hc := kS7 s
    rw [wS7, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 7) rfl (by decide) hA wS7 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
  · have hc := kS8 s
    rw [wS8, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 8) rfl (by decide) hA wS8 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  · have hc := kS9 s
    rw [wS9, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 9) rfl (by decide) hA wS9 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
  · have hc := kS10 s
    rw [wS10, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 10) rfl (by decide) hA wS10 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun _ => fun ht hE hcn hnc => (len02_eval h ht hE hcn hnc).2)
  · have hc := kS11 s
    rw [wS11, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 11) rfl (by decide) hA wS11 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
  · have hc := kS12 s
    rw [wS12, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 12) rfl (by decide) hA wS12 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
      (fun _ => fun ht hE _ hnc => len4_eval ht hE hnc)
  · have hc := kS13 s
    rw [wS13, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 13) rfl (by decide) hA wS13 hc
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)) (fun _ => rfl)
  · have hc := kS14 s
    rw [wS14, Option.getD_some] at hc
    exact cSe_step C hp hmc hSm h hS (kk := 14) rfl (by decide) hA wS14 hc
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
  · have hc := kS15 s
    rw [wS15, Option.getD_some] at hc
    exact cSo_step C hp hmc hSm h hS (kk := 15) rfl (by decide) hA wS15 hc
      (fun h => absurd h (by decide)) (fun _ => rfl) (fun h => absurd h (by decide))

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
