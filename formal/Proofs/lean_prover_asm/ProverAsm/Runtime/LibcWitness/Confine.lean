module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym.VecMem
import all Kraken.Mem

/-!
# What one access of a confined step does to memory

`step1In` asks that each access of an instruction is in its footprint (`AllIn`). It does not say in words that a byte
outside the write set keeps its value. Each store goes through Kraken's `require_write_access`, whose span is in the
write set (`write_fr`), and an atomic read-modify-write changes only its word (`rmw_fr`). `LibcWitness/Frame.lean` has
the fact for a whole step, on every host.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime

public section

/-- `d'` is `d` but for bytes of `Wr`, and each byte mapped in `d` is mapped in `d'`. -/
@[expose] def Fr (Wr : BitVec 64 → Prop) (d d' : DataMem) : Prop := SameOutside d d' Wr ∧ Kept d d'

theorem Fr.refl (Wr : BitVec 64 → Prop) (d : DataMem) : Fr Wr d d := ⟨fun _ _ => rfl, fun _ h => h⟩

theorem Fr.trans {Wr : BitVec 64 → Prop} {d d' d'' : DataMem} (h : Fr Wr d d') (h' : Fr Wr d' d'') : Fr Wr d d'' :=
  ⟨fun p hp => (h'.1 p hp).trans (h.1 p hp), fun p hp => h'.2 p (h.2 p hp)⟩

/-! ## One access -/

theorem get?_storeInt_out {d : DataMem} {a p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : n ≤ (p - a).toNat) : (Mem.storeInt d a n v).get? p = d.get? p := by
  unfold Mem.storeInt
  rw [NativeRustcX64.Sym.get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; exact hn), Int.toBytes_length]
  exact ite_eq_right (by omega)

theorem isSome_storeInt {d : DataMem} (a : BitVec 64) {p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : (d.get? p).isSome) : ((Mem.storeInt d a n v).get? p).isSome := by
  by_cases hp : (p - a).toNat < n
  · unfold Mem.storeInt
    rw [NativeRustcX64.Sym.get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; exact hn), Int.toBytes_length,
      ite_eq_left hp, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hp)]
    rfl
  · rw [get?_storeInt_out v hn (by omega)]
    exact h

section
variable {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop}

theorem read_fr (a : BitVec 64) (n : UInt64) {ok₁ ok₂ : Unit → Effects}
    (hok : AllIn Rd Wr P (ok₁ ()) → AllIn Rd Wr Q (ok₂ ()))
    (h : AllIn Rd Wr P (Kraken.require_access Kraken.Effects.require_read_access a n ok₁)) :
    AllIn Rd Wr Q (Kraken.require_access Kraken.Effects.require_read_access a n ok₂) := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : a.toFin.castSucc.val + n.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte] at h ⊢
    exact ⟨h.1, hok h.2⟩
  · simp only [hle, ↓reduceDIte] at h ⊢
    exact ⟨h.1, h.2.1, hok h.2.2⟩

/-- A store's request puts its bytes in the write set, whether it wraps around or not. -/
theorem write_fr (a : BitVec 64) {n : Nat} (hn : n ≤ 8) {ok₁ ok₂ : Unit → Effects}
    (hok : (∀ q, InRange a n q → Wr q) → AllIn Rd Wr P (ok₁ ()) → AllIn Rd Wr Q (ok₂ ()))
    (h : AllIn Rd Wr P (Kraken.require_access Kraken.Effects.require_write_access a (UInt64.ofNat n) ok₁)) :
    AllIn Rd Wr Q (Kraken.require_access Kraken.Effects.require_write_access a (UInt64.ofNat n) ok₂) := by
  have hz : UInt64.size = 2 ^ 64 := rfl
  have h8 : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  have ha := a.isLt
  by_cases hle : a.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte] at h ⊢
    refine ⟨h.1, hok (fun q hq => h.1 q ?_ ?_) h.2⟩ <;>
    · simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hz] at hle ⊢
      unfold InRange at hq
      rw [BitVec.toNat_sub] at hq
      have := q.isLt
      omega
  · simp only [hle, ↓reduceDIte] at h ⊢
    refine ⟨h.1, h.2.1, hok (fun q hq => ?_) h.2.2⟩
    simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hz] at hle
    unfold InRange at hq
    rw [BitVec.toNat_sub] at hq
    have := q.isLt
    by_cases hq' : a.toNat ≤ q.toNat
    · refine h.1 q ?_ ?_
      · simpa only [Fin.val_castSucc, BitVec.val_toFin] using hq'
      · simp only [Fin.val_last, hz]
        exact this
    · refine h.2.1 q (Nat.zero_le _) ?_
      simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hz]
      omega

/-- An atomic read-modify-write changes only its word. -/
theorem rmw_fr {m : MachineData} (a : BitVec 64) (w : Width) (op : w.type → Option w.type)
    {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v, ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → SameOutside m.dmem m₁.dmem (InRange a w.bytes) →
      AllIn Rd Wr P (ret₁ v m₁) → AllIn Rd Wr Q (ret₂ v m₁))
    (h : AllIn Rd Wr P (m.rmw a w op ret₁)) : AllIn Rd Wr Q (m.rmw a w op ret₂) := by
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine read_fr a _ (fun h1 => ?_) h
  refine write_fr a hw (fun hW h2 => ?_) h1
  cases hl : Mem.loadInt m.dmem a w.bytes with
  | none => rw [hl] at h2; exact h2.elim
  | some i =>
    rw [hl] at h2
    dsimp only at h2 ⊢
    cases hop : op (BitVec.ofInt w.bits i) with
    | none =>
      rw [hop] at h2
      exact hret _ _ (Fr.refl _ _) (fun _ _ => rfl) h2
    | some v =>
      rw [hop] at h2
      exact hret _ _ ⟨fun p hp => get?_storeInt_out _ (by omega) (Nat.le_of_not_lt fun hr => hp (hW p hr)),
        fun p hp => isSome_storeInt a _ (by omega) hp⟩
        (fun p hp => get?_storeInt_out _ (by omega) (Nat.le_of_not_lt hp)) h2

end

theorem allIn_all {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {e : Effects} (h : AllIn Rd Wr P e) : e.All P := by
  induction e with
  | done a => exact h
  | undefined _ ih => exact fun v ↦ ih v (h v)
  | require_read_access _ _ ih => exact ih () h.2
  | require_write_access _ _ ih => exact ih () h.2
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

theorem all_allIn {P : MachineState → Prop} {e : Effects} (h : e.All P) :
    AllIn (fun _ ↦ True) (fun _ ↦ True) P e := by
  induction e with
  | done a => exact h
  | undefined _ ih => exact fun v ↦ ih v (h v)
  | require_read_access _ _ ih => exact ⟨fun _ _ _ ↦ trivial, ih () h⟩
  | require_write_access _ _ ih => exact ⟨fun _ _ _ ↦ trivial, ih () h⟩
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

end

end ProverAsm.Runtime.LibcWitness
