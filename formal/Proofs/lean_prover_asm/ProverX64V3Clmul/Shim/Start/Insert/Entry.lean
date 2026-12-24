module

public import ProverX64V3Clmul.Shim.Start.Insert.Kit

/-!
# The hint map's `insert`: the entry

`entry_at`: the caller's state at `insert`'s address is at the entry cut (`At2.entry2b`): the
frame, `out`, the header, the value and the pool, data memory, not wrapping, pairwise apart and
off the stack below the frame; the pool's words and its alignment.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable

public section

variable [Host] {k : Nat} {c : Ctx}

/-- The entry's labels. -/
abbrev labsE : List (Label × Nat) := [(poolLabel, 16)]

/-- The entry's ghosts. -/
abbrev gE (c : Ctx) : Nat → BitVec 64 := entryG c.m0 frameSize labsE

theorem gE_fixed (c : Ctx) : Fixed c.m0 frameSize (gE c) :=
  ⟨fun r ↦ (entryG_low (by cases r <;> decide)).trans (fixedG_reg _ _ r),
    (entryG_low (by decide)).trans rfl,
    by show entryG c.m0 frameSize labsE 17 + _ = _
       rw [entryG_low (by decide)]; exact BitVec.sub_add_cancel _ _⟩

theorem gE_18 (c : Ctx) : gE c 18 = poolA := by
  unfold gE entryG
  rw [dite_eq_left (by decide)]
  rfl

theorem entry_eq : entry = Cut2.entry frameSize [(Reg64.rdi.idx, 24), (Reg64.rsi.idx, 48),
    (Reg64.rcx.idx, 24)] labsE poolW 0 [3, 4] [alignFact 4 16] := rfl

/-- The entry's regions: `baseRegs`. -/
theorem entry_regions (r : Nat) : (entry.regions (gE c))[r]? = (baseRegs c)[r]? := by
  rcases Nat.lt_or_ge r 5 with h | h
  · exact base_regions cutOk_entry (gE_fixed c) (gE_18 c) h
  · rw [regions_none (by show _ ≤ r; simp [entry, Cut2.entry, Cut.entry]; omega)]
    simp [baseRegs]; omega

/-- The base regions, as numbers. -/
theorem Facts.baseNat (he : Facts c) :
    c.fr.toNat = (rspOf c.m0).toNat - 88 ∧ 88 ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
      (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S ∧ c.S ≤ (rspOf c.m0).toNat :=
  by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp
  have := he.hS
  exact ⟨r4, by show frameSize ≤ _; omega, r2, r3, r1⟩

/-- **The base regions are pairwise apart, do not wrap and are off the stack below the frame.** -/
theorem Facts.base_ok (he : Facts c) :
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (baseRegs c)[r]? = some (b, n) → b.toNat + n ≤ 2 ^ 64) ∧
    (∀ (r r' : Nat) (b b' : BitVec 64) (n n' : Nat), r ≠ r' → (baseRegs c)[r]? = some (b, n) →
      (baseRegs c)[r']? = some (b', n') → b.toNat + n ≤ b'.toNat ∨ b'.toNat + n' ≤ b.toNat) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (baseRegs c)[r]? = some (b, n) →
      ∀ i < n, ¬ Out c (b + BitVec.ofNat 64 i)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, a12, a13, a14, a15, a16, a23, a24, a25, a26, a34, a35, a36, a45,
    a46, a56⟩ := he.apart
  obtain ⟨f1, f2, f3, f4, f5⟩ := he.baseNat
  have hS := he.hS
  have hF : frameSize = 88 := rfl
  unfold NoWrap at n1 n2 n3 n4 n6
  unfold Apart at *
  rw [f4] at a14 a24 a34 a46 n4
  rw [show baseRegs c = [(c.fr, 96), (c.out, 24), (c.hdr, 48), (c.val, 24), (poolA, 16)] from rfl]
  clear a15 a25 a35 a45 a56 n5
  generalize (poolA : BitVec 64) = P at *
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      [(c.fr, 96), (c.out, 24), (c.hdr, 48), (c.val, 24), (P, 16)][r]? = some (b, n) →
      (r = 0 ∧ b = c.fr ∧ n = 96) ∨ (r = 1 ∧ b = c.out ∧ n = 24) ∨ (r = 2 ∧ b = c.hdr ∧ n = 48) ∨
        (r = 3 ∧ b = c.val ∧ n = 24) ∨ (r = 4 ∧ b = P ∧ n = 16) := by
    intro r b n h
    match r, h with
    | 0, h | 1, h | 2, h | 3, h | 4, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | _ + 5, h => simp at h
  refine ⟨fun r b n h ↦ ?_, fun r r' b b' n n' hne h h' ↦ ?_, fun r b n h i hi hout ↦ ?_⟩
  · rcases hreg r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ <;> omega
  · rcases hreg r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases hreg r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | exact absurd rfl hne | omega
  · unfold Out at hout
    have hnwS : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat + (c.S - frameSize) ≤ 2 ^ 64 := by omega
    rw [inRange_iff hnwS, f4] at hout
    rcases hreg r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] at hout <;> omega

/-- The base regions are data memory. -/
theorem Facts.base_mapped (he : Facts c) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (baseRegs c)[r]? = some (b, n) → Mapped c.m0.dmem b n := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := he.baseNat
  have hS := he.hS
  have hF : frameSize = 88 := rfl
  intro r b n h
  simp only [baseRegs] at h
  match r, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro i hi
    have hm := he.stack.2.2 (c.S - 88 + i) (by omega)
    have heq : rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S - 88 + i) =
        c.fr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), f4, f1]
      omega
    rwa [heq] at hm
  | 1, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact he.outM
  | 2, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact he.hdrM
  | 3, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact he.valM
  | _ + 5, h => simp at h
  | 4, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro i hi
    rw [he.pool.1 i (by simpa using hi)]
    rfl

/-- The entry's environment's regions. -/
theorem entry_env_regions :
    (entry.envAt k (gE c) c.m0).regions = baseRegs c :=
  List.ext_getElem? fun r ↦ entry_regions r

/-- **The entry**: the caller's state at `insert`'s address. -/
theorem entry_at (he : Facts c) :
    At2 k c.m0 frameSize (Out c) (Hp c) entry (PE c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨hnw, hap, hout⟩ := he.base_ok
  have hR : (entry.envAt k (gE c) c.m0).regions = baseRegs c := entry_env_regions
  have hb4 : (entry.envAt k (gE c) c.m0).base 4 = poolA := by
    show (((entry.envAt k (gE c) c.m0).regions[4]?).map (·.1)).getD 0 = _
    rw [hR]; rfl
  have hwf : (entry.envAt k (gE c) c.m0).WFRo :=
    ⟨fun r b n h ↦ hnw r b n (by rw [← hR]; exact h),
      fun r b n h i hi ↦ he.base_mapped r b n (by rw [← hR]; exact h) i hi,
      fun r r' b b' n n' _ hne h h' ↦ hap r r' b b' n n' hne (by rw [← hR]; exact h)
        (by rw [← hR]; exact h')⟩
  have hk : ∀ w ∈ poolW, ∀ i < w.n,
      c.m0.dmem.get? ((entry.envAt k (gE c) c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (NativeRustcX64.Sym.byteOf (w.v.eval (entry.envAt k (gE c) c.m0)) i) := by
    intro w hw i hi
    have hp := he.pool.1
    simp only [poolW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [Sym.eval] at hi ⊢
      rw [hb4, hp (0 + i) (by simp; omega)]
      interval_cases i <;> decide +revert
    · simp only [Sym.eval] at hi ⊢
      rw [hb4, hp (8 + i) (by simp; omega)]
      interval_cases i <;> decide +revert
  have hout' : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.regions (gE c))[r]? = some (b, n) →
      ∀ i < n, ¬ Out c (b + BitVec.ofNat 64 i) := fun r b n h ↦ hout r b n (by rw [← entry_regions]; exact h)
  have hbd : ∀ q ∈ [alignFact 4 16], (q.1.eval (entry.envAt k (gE c) c.m0)).toNat < q.2 := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 ((entry.envAt k (gE c) c.m0).base 4 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [hb4, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (16 - 1 : Nat) = 2 ^ 4 - 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod,
      he.pool.2]
    decide
  exact At2.entry2b (fsz := frameSize) (rest := [(Reg64.rdi.idx, 24), (Reg64.rsi.idx, 48),
    (Reg64.rcx.idx, 24)]) (labs := labsE) (lw := poolW) (ret := 0) (ro := [3, 4])
    (bd := [alignFact 4 16]) hwf hk hout' hbd rfl

end

end ProverX64V3Clmul.Shim.Start.Insert
