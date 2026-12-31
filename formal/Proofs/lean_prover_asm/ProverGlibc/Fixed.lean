module

public import ProverGlibc.Entry
public import Bridge.ProverAsm.Statement.Runtime.Libc
import ProverAsm.Heavy

/-!
# From the runtime's fixed bytes to a call's tuning words

`WordFixed rt l n v`: the word at `l` is one of the runtime's fixed words. `WordFixed.word`: then a call by the calling rule finds it in memory.
-/

namespace ProverGlibc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- In every state of the runtime, the `n` bytes at the label `l` are the runtime's and hold `v`. -/
def WordFixed [Kraken.Labels] (rt : Runtime) (l : Label) (n v : Nat) : Prop :=
  NoWrap (Kraken.Labels.label! l).toBitVec n ∧ ∀ i < n, rt.Fixes ((Kraken.Labels.label! l).toBitVec + BitVec.ofNat 64 i) (some (UInt8.ofNat (v / 256 ^ i)))

end

public section

variable {rt : Runtime} {m : MachineData}

theorem WordFixed.word [Kraken.Labels] {W : BitVec 64 → Prop} {l : Label} {n v : Nat} (h : WordFixed rt l n v) (hv : v < 2 ^ (8 * n)) (hd : rt.DataOk W m.dmem) : Word m l n v := by
  have hb : ∀ i < n, m.dmem.get? ((Kraken.Labels.label! l).toBitVec + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := fun i hi ↦ (hd _ _ (h.2 i hi)).1
  refine ⟨fun i hi ↦ by rw [hb i hi]; rfl, h.1, ?_⟩
  rw [loadInt_of_get? _ _ _ _ hb, ofBytes_natCast]
  congr 2
  clear hb h
  induction n generalizing v with
  | zero => simp at hv; subst hv; rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show Nat.ofBytes ((List.range n).map fun i : Nat ↦ UInt8.ofNat (v / (256 : Nat) ^ (i + 1))) * 256 + (UInt8.ofNat (v / (256 : Nat) ^ 0)).toNat = v
    have e : (fun i : Nat ↦ UInt8.ofNat (v / (256 : Nat) ^ (i + 1))) = fun i : Nat ↦ UInt8.ofNat (v / 256 / (256 : Nat) ^ i) := by
      funext i
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [e, ih (v := v / 256) (by rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add] at hv; omega), Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
    omega

/-- The return address stays a stack of the budget 0. -/
theorem stackOk_zero {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  refine ⟨Nat.zero_le _, h.2.1, fun i hi ↦ ?_⟩
  have h := h.2.2 (S + i) (by omega)
  have e : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) = rspOf m - BitVec.ofNat 64 0 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add]; bv_omega
  rwa [e] at h

end

end ProverGlibc
