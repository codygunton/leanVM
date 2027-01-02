module

public import ProverAsm.Runtime.ClaimAlloc

/-!
# One bound for all returns of a call (x86-64)

A claim's walk (`AllocGo`) has a number of segment ends that is fixed before it runs, but a call of the allocator can return
in many states, and the rest of the walk is a different one from each. `state_bdd`: a number for each machine state gives
one number for all of them, because the machine has finitely many states: sixteen registers of 64 bits, the vector registers, the
flags, the program counter, and at each of the `2^64` addresses a byte or none. So the bound exists whatever the call returns; it is
not computed, and says nothing of the time that a walk takes.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **`α` is bounded**: a property of an element and a number, kept by larger numbers, that holds of each element with some number holds of
all of them with one. A finite type is. -/
def Bdd (α : Type) : Prop :=
  ∀ p : α → Nat → Prop, (∀ a k j, p a k → p a (k + j)) → (∀ a, ∃ k, p a k) → ∃ K, ∀ a, p a K

end

public section

theorem Bdd.surj {α β : Type} (h : Bdd α) (f : α → β) (hf : ∀ b, ∃ a, f a = b) : Bdd β := fun p hp hk ↦ by
  obtain ⟨K, hK⟩ := h (fun a ↦ p (f a)) (fun a ↦ hp (f a)) fun a ↦ hk (f a)
  refine ⟨K, fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  exact hK a

theorem Bdd.prod {α β : Type} (ha : Bdd α) (hb : Bdd β) : Bdd (α × β) := fun p hp hk ↦ by
  obtain ⟨K, hK⟩ := ha (fun a k ↦ ∀ b, p (a, b) k) (fun a k j h b ↦ hp _ k j (h b))
    fun a ↦ hb (fun b ↦ p (a, b)) (fun b ↦ hp (a, b)) fun b ↦ hk (a, b)
  exact ⟨K, fun x ↦ hK x.1 x.2⟩

theorem Bdd.fin : ∀ n : Nat, Bdd (Fin n)
  | 0 => fun _ _ _ ↦ ⟨0, fun a ↦ a.elim0⟩
  | n + 1 => fun p hp hk ↦ by
    obtain ⟨K, hK⟩ := Bdd.fin n (fun a ↦ p a.castSucc) (fun a ↦ hp _) fun a ↦ hk _
    obtain ⟨k, hk⟩ := hk (Fin.last n)
    refine ⟨K + k, fun a ↦ ?_⟩
    by_cases h : a.1 < n
    · exact hp _ _ _ (hK ⟨a.1, h⟩)
    · have : a = Fin.last n := Fin.ext (by have := a.2; simp only [Fin.val_last]; omega)
      subst this
      rw [Nat.add_comm]
      exact hp _ _ _ hk

theorem Bdd.bitVec (n : Nat) : Bdd (BitVec n) :=
  (Bdd.fin (2 ^ n)).surj BitVec.ofFin fun b ↦ ⟨b.toFin, rfl⟩

theorem Bdd.bool : Bdd Bool :=
  (Bdd.fin 2).surj (fun i ↦ i.1 == 0) fun b ↦ by cases b; exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

theorem Bdd.u64 : Bdd UInt64 := (Bdd.bitVec 64).surj UInt64.ofBitVec fun b ↦ ⟨b.toBitVec, rfl⟩

theorem Bdd.i64 : Bdd Int64 := (Bdd.bitVec 64).surj Int64.ofBitVec fun b ↦ ⟨b.toBitVec, rfl⟩

theorem Bdd.byte : Bdd (Option UInt8) :=
  (Bdd.bool.prod (Bdd.bitVec 8)).surj (fun x ↦ if x.1 then some (UInt8.ofBitVec x.2) else none) fun b ↦ by
    cases b with
    | none => exact ⟨(false, 0), rfl⟩
    | some b => exact ⟨(true, b.toBitVec), rfl⟩

/-- **A memory with given bytes.** -/
theorem exists_mem (f : BitVec 64 → Option UInt8) : ∃ d : DataMem, ∀ q, d.get? q = f q := by
  have h : ∀ n : Nat, ∃ d : DataMem, ∀ q, d.get? q = if q.toNat < n then f q else none := by
    intro n
    induction n with
    | zero => exact ⟨∅, fun q ↦ by simp [Std.ExtHashMap.get?_eq_getElem?]⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      by_cases hn : n < 2 ^ 64
      · have key : ∀ q : BitVec 64, q ≠ BitVec.ofNat 64 n → (q.toNat < n + 1 ↔ q.toNat < n) := fun q hq ↦
          ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) fun he ↦ hq (BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, he])), fun h ↦ Nat.lt_succ_of_lt h⟩
        have hnn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
        cases hf : f (BitVec.ofNat 64 n) with
        | none =>
          refine ⟨d, fun q ↦ ?_⟩
          by_cases hq : q = BitVec.ofNat 64 n
          · subst hq; rw [hd, hnn, ite_eq_right (Nat.lt_irrefl n), ite_eq_left (Nat.lt_succ_self n), hf]
          · rw [hd]; simp only [key q hq]
        | some b =>
          refine ⟨d.insert (BitVec.ofNat 64 n) b, fun q ↦ ?_⟩
          rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
          by_cases hq : q = BitVec.ofNat 64 n
          · subst hq; rw [hnn, ite_eq_left (Nat.lt_succ_self n), hf]; simp
          · have : (BitVec.ofNat 64 n == q) = false := by simpa using fun h ↦ hq h.symm
            rw [this, ← Std.ExtHashMap.get?_eq_getElem?, hd]
            simp only [key q hq, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨d, fun q ↦ ?_⟩
        have := q.isLt
        rw [hd, ite_eq_left (by omega), ite_eq_left (by omega)]
  obtain ⟨d, hd⟩ := h (2 ^ 64)
  exact ⟨d, fun q ↦ by rw [hd, ite_eq_left q.isLt]⟩

theorem mem_ext {d d' : DataMem} (h : ∀ q, d.get? q = d'.get? q) : d = d' :=
  Std.ExtHashMap.ext_getElem? fun q ↦ by simpa only [Std.ExtHashMap.get?_eq_getElem?] using h q

theorem Bdd.mem : Bdd DataMem := fun p hp hk ↦ by
  have h : ∀ n : Nat, n ≤ 2 ^ 64 → ∀ d₀ : DataMem, ∃ K, ∀ d, (∀ q, n ≤ q.toNat → d.get? q = d₀.get? q) → p d K := by
    intro n
    induction n with
    | zero =>
      intro _ d₀
      obtain ⟨K, hK⟩ := hk d₀
      exact ⟨K, fun d hd ↦ mem_ext (fun q ↦ hd q (Nat.zero_le _)) ▸ hK⟩
    | succ n ih =>
      intro hn d₀
      have hd' : ∀ v : Option UInt8, ∃ d₁ : DataMem, ∀ q, d₁.get? q = if q = BitVec.ofNat 64 n then v else d₀.get? q :=
        fun v ↦ exists_mem _
      obtain ⟨K, hK⟩ := Bdd.byte (fun v K ↦ ∀ d : DataMem, (∀ q, n + 1 ≤ q.toNat → d.get? q = d₀.get? q) →
          d.get? (BitVec.ofNat 64 n) = v → p d K) (fun v k j h d h1 h2 ↦ hp d k j (h d h1 h2)) fun v ↦ by
        obtain ⟨d₁, h₁⟩ := hd' v
        obtain ⟨K, hK⟩ := ih (Nat.le_of_succ_le hn) d₁
        refine ⟨K, fun d h2 h3 ↦ hK d fun q hq ↦ ?_⟩
        rw [h₁]
        split
        · next h => rw [h, h3]
        · next h =>
          refine h2 q (Nat.lt_of_le_of_ne hq fun he ↦ h (BitVec.eq_of_toNat_eq ?_))
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, he]
      exact ⟨K, fun d hd ↦ hK _ d hd rfl⟩
  obtain ⟨K, hK⟩ := h (2 ^ 64) (Nat.le_refl _) ∅
  exact ⟨K, fun d ↦ hK d fun q hq ↦ absurd q.isLt (Nat.not_lt.mpr hq)⟩

private theorem Bdd.two {α : Type} (h : Bdd α) : Bdd (α × α) := h.prod h

private theorem Bdd.four {α : Type} (h : Bdd α) : Bdd ((α × α) × α × α) := h.two.two

theorem Bdd.regs : Bdd Reg64s :=
  (Bdd.u64.four.four).surj (fun x ↦ ⟨x.1.1.1.1, x.1.1.1.2, x.1.1.2.1, x.1.1.2.2, x.1.2.1.1, x.1.2.1.2, x.1.2.2.1, x.1.2.2.2,
      x.2.1.1.1, x.2.1.1.2, x.2.1.2.1, x.2.1.2.2, x.2.2.1.1, x.2.2.1.2, x.2.2.2.1, x.2.2.2.2⟩)
    fun r ↦ ⟨((((r.rax, r.rbx), r.rcx, r.rdx), (r.rsi, r.rdi), r.rsp, r.rbp), ((r.r8, r.r9), r.r10, r.r11), (r.r12, r.r13), r.r14, r.r15), rfl⟩

theorem Bdd.zmms : Bdd RegZmms :=
  have h : Bdd AvxWidth.W512.type := Bdd.bitVec 512
  ((h.four.four).prod h.four.four).surj
    (fun x ↦ ⟨x.1.1.1.1.1, x.1.1.1.1.2, x.1.1.1.2.1, x.1.1.1.2.2, x.1.1.2.1.1, x.1.1.2.1.2, x.1.1.2.2.1, x.1.1.2.2.2,
      x.1.2.1.1.1, x.1.2.1.1.2, x.1.2.1.2.1, x.1.2.1.2.2, x.1.2.2.1.1, x.1.2.2.1.2, x.1.2.2.2.1, x.1.2.2.2.2,
      x.2.1.1.1.1, x.2.1.1.1.2, x.2.1.1.2.1, x.2.1.1.2.2, x.2.1.2.1.1, x.2.1.2.1.2, x.2.1.2.2.1, x.2.1.2.2.2,
      x.2.2.1.1.1, x.2.2.1.1.2, x.2.2.1.2.1, x.2.2.1.2.2, x.2.2.2.1.1, x.2.2.2.1.2, x.2.2.2.2.1, x.2.2.2.2.2⟩)
    fun r ↦ ⟨(((((r.zmm0, r.zmm1), r.zmm2, r.zmm3), (r.zmm4, r.zmm5), r.zmm6, r.zmm7),
      ((r.zmm8, r.zmm9), r.zmm10, r.zmm11), (r.zmm12, r.zmm13), r.zmm14, r.zmm15),
      (((r.zmm16, r.zmm17), r.zmm18, r.zmm19), (r.zmm20, r.zmm21), r.zmm22, r.zmm23),
      ((r.zmm24, r.zmm25), r.zmm26, r.zmm27), (r.zmm28, r.zmm29), r.zmm30, r.zmm31), rfl⟩

theorem Bdd.status : Bdd StatusFlags :=
  (Bdd.bool.four.prod Bdd.bool.two).surj (fun x ↦ ⟨x.1.1.1, x.1.1.2, x.1.2.1, x.1.2.2, x.2.1, x.2.2⟩)
    fun s ↦ ⟨(((s.cf, s.pf), s.af, s.zf), s.sf, s.of), rfl⟩

/-- **The machine has finitely many states**, in the form that a walk uses. -/
theorem state_bdd : Bdd MachineState :=
  (((((Bdd.regs.prod Bdd.zmms).prod Bdd.status).prod (Bdd.bool.prod Bdd.mem)).prod Bdd.i64).prod Bdd.i64).surj
    (fun x ↦ ⟨⟨x.1.1.1.1.1, x.1.1.1.1.2, x.1.1.1.2, x.1.1.2.1, x.1.1.2.2, x.2.toUInt64⟩, x.1.2⟩)
    fun s ↦ ⟨(((((s.data.regs, s.data.zmms), s.data.status), s.data.df, s.data.dmem), s.pc), s.data.fsBase.toInt64), rfl⟩

end

end ProverAsm.Runtime
