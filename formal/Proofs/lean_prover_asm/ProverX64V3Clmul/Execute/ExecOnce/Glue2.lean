module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps1
public import ProverX64V3Clmul.Execute.ExecOnce.Inv2
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the hint map's facts from the program's laws (part of the glue)

`HintMapAt R d a hs ctrl N`: `ProgramLaws.HintMapIn` with its control bytes' address and count named
(`hintMapAt_of`; the count `0` for an empty map). From it, with the reads `R` off what `execute_once`
writes (`ReadsOff`):

- `Entry2.of_map`: what the hint map's loop reads (`ExecOnce.Inv2`);
- `Pool.PlanJob.Hints` takes the hints themselves from it, at the same `ctrl` and `N`.

`hmFold_k` is `Plan::new`'s `hints`, the number of all hints; `hmFold_fits` bounds the bytes of
`hint_streams`' buffer, `4 k ≤ 2^63 - 4`, from fewer than `2^32` hints (`Compiled.Good.count`), for the
capacity test at 381.

`ReadsOff`'s producer: `ExecuteOncePre` gives `own` and `stack` (the program's blocks live and off the
stack, its bytes a `CallerObjs`). `res` and `vec` (the program's blocks apart from the result and the
`Vec`) have no source there, as `Entry.disj`: `execute_with`'s glue.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (HintMapIn HintIn VecIn ReadsIn fullPos bucketOf)

@[expose] public section

/-- **The bytes `R` are off what `execute_once` may write**: none the runtime's, on the call's
stack, the result's or the `Vec`'s. -/
structure ReadsOff (c : Call) (R : BitVec 64 → Prop) : Prop where
  own : ∀ q, R q → ¬ c.σ.own q
  stack : ∀ q, R q → ¬ scratchRet c.m0 (c.S + frameSize) q
  res : ∀ q, R q → ¬ InRange c.res 296 q
  vec : ∀ q, R q → ¬ InRange c.vec 24 q

/-- **The program's hint map at `a` iterates `hs`**, its `N` control bytes at `ctrl`
(`ProgramLaws.HintMapIn`). -/
structure HintMapAt (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat) : Prop where
  ctrlW : WordAt d (a + 72#64) 8 ctrl.toNat
  nmod : N % 16 = 0
  count : hs.length ≤ (fullPos d ctrl N).length
  al : hs ≠ [] → ctrl.toNat % 16 = 0
  bytes : hs ≠ [] → NoWrap ctrl N ∧ Mapped d ctrl N ∧ ReadsIn R ctrl N
  bkt : ∀ t (ht : t < hs.length),
    32 * ((fullPos d ctrl N).getD t 0 + 1) ≤ ctrl.toNat ∧
      Mapped d (bucketOf ctrl ((fullPos d ctrl N).getD t 0)) 32 ∧
      ReadsIn R (bucketOf ctrl ((fullPos d ctrl N).getD t 0)) 32 ∧
      WordAt d (bucketOf ctrl ((fullPos d ctrl N).getD t 0)) 4 hs[t].1 ∧
      VecIn R d (bucketOf ctrl ((fullPos d ctrl N).getD t 0) + 8#64) 40 (HintIn R d) hs[t].2 ∧
      ∃ v : Nat, WordAt d (bucketOf ctrl ((fullPos d ctrl N).getD t 0) + 16#64) 8 v ∧ v ≠ 0

end

public section

/-! ## The number of hints -/

/-- **The hints counted after `t` entries**: those of the first `t`. -/
theorem hmFold_k {nc : Nat} {hs : List (Nat × List RHint)} : ∀ {t : Nat}, t ≤ hs.length →
    (hmFold nc hs t).2.2 = ((hs.take t).flatMap (·.2)).length
  | 0, _ => by simp [hmFold_zero]
  | t + 1, h => by
    have ht := Nat.lt_of_succ_le h
    rw [hmFold_k_succ ht, hmFold_k (Nat.le_of_lt ht), List.take_add_one,
      List.getElem?_eq_getElem ht, Option.toList_some, List.flatMap_append, List.length_append]
    simp

/-- **`hint_streams`' buffer fits**: `4 k ≤ 2^63 - 4`, `k` all the hints. -/
theorem hmFold_fits {nc : Nat} {hs : List (Nat × List RHint)}
    (h : (hs.flatMap (·.2)).length < 2 ^ 32) : 4 * (hmFold nc hs hs.length).2.2 ≤ 2 ^ 63 - 4 := by
  rw [hmFold_k (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
  omega

/-! ## The map -/

/-- **`HintMapIn`, its control bytes named.** -/
theorem hintMapAt_of {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64}
    {hs : List (Nat × List RHint)} (h : HintMapIn R d a hs) : ∃ ctrl N, HintMapAt R d a hs ctrl N := by
  obtain ⟨ctrl, n, hc, -, h⟩ := h
  by_cases h0 : hs = []
  · subst h0
    exact ⟨ctrl, 0,
      { ctrlW := hc
        nmod := rfl
        count := by simp [fullPos]
        al := fun h ↦ absurd rfl h
        bytes := fun h ↦ absurd rfl h
        bkt := fun t ht ↦ absurd ht (Nat.not_lt_zero t) }⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h h0
    exact ⟨ctrl, n,
      { ctrlW := hc
        nmod := h2
        count := h6
        al := fun _ ↦ h1
        bytes := fun _ ↦ ⟨h3, h4, h5⟩
        bkt := h7 }⟩

/-! ## Areas -/

section
variable {c : Call} {R : BitVec 64 → Prop} {a : BitVec 64} {n : Nat}

/-- **Mapped bytes among the reads are an area of the entry.** -/
theorem ReadsOff.area (h : ReadsOff c R) (hm : Mapped c.m0.dmem a n) (hnw : NoWrap a n) (hn : 0 < n)
    (hr : ReadsIn R a n) : c.fr.Area a n :=
  ⟨hm, hnw, ProverAsm.Runtime.apart_of_bytes (by omega) hn fun i hi ↦ h.stack _ (hr i hi),
    fun i hi ↦ h.own _ (hr i hi)⟩

/-- Bytes among the reads are apart from the result. -/
theorem ReadsOff.apartRes (h : ReadsOff c R) (hn : 0 < n) (hr : ReadsIn R a n) :
    Apart a n c.res 296 :=
  ProverAsm.Runtime.Apart.symm'
    (ProverAsm.Runtime.apart_of_bytes (by decide) hn fun i hi ↦ h.res _ (hr i hi))

/-- Bytes among the reads are apart from the `Vec`. -/
theorem ReadsOff.apartVec (h : ReadsOff c R) (hn : 0 < n) (hr : ReadsIn R a n) :
    Apart a n c.vec 24 :=
  ProverAsm.Runtime.Apart.symm'
    (ProverAsm.Runtime.apart_of_bytes (by decide) hn fun i hi ↦ h.vec _ (hr i hi))

end

/-- `k > 0` bytes at offset `o` of `n` bytes that do not wrap do not wrap. -/
private theorem noWrap_off {a : BitVec 64} {n o k : Nat} (h : NoWrap a n) (hk : 0 < k)
    (ho : o + k ≤ n) : NoWrap (a + BitVec.ofNat 64 o) k := by
  unfold NoWrap at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A bucket below the control bytes does not wrap. -/
private theorem bucket_noWrap {ctrl : BitVec 64} {j : Nat} (h : 32 * (j + 1) ≤ ctrl.toNat) :
    NoWrap (bucketOf ctrl j) 32 := by
  have hx := ctrl.isLt
  unfold NoWrap bucketOf
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * (j + 1) < 2 ^ 64)]
  have e : 2 ^ 64 - 32 * (j + 1) + ctrl.toNat = ctrl.toNat - 32 * (j + 1) + 2 ^ 64 := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## The loop's facts -/

/-- **What the hint map's loop reads** (`Entry2`), from the map: with each key below the ops' length
(`Compiled.Good.pcLt`) and fewer than `2^32` entries (`ValidInput`). -/
theorem Entry2.of_map [Kraken.Labels] {c : Call} {R : BitVec 64 → Prop} {nc : Nat}
    {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} (hR : ReadsOff c R)
    (h : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hpc : ∀ e ∈ hs, e.1 < nc)
    (hl : hs.length < 2 ^ 32) : Entry2 c nc hs ctrl N where
  ctrlW := h.ctrlW
  nmod := h.nmod
  al := h.al
  count := h.count
  pcLt := hpc
  hLt := hl
  grp := fun hne G hG ↦ by
    obtain ⟨hnw, hm, hr⟩ := h.bytes hne
    have hm' : Mapped c.m0.dmem (ctrl + BitVec.ofNat 64 (16 * G)) 16 := fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm _ (by omega)
    have hr' : ReadsIn R (ctrl + BitVec.ofNat 64 (16 * G)) 16 := fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hr _ (by omega)
    exact ⟨hR.area hm' (noWrap_off hnw (by decide) hG) (by decide) hr', hR.apartRes (by decide) hr',
      hR.apartVec (by decide) hr'⟩
  bkt := fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4, ⟨v, hv, -⟩, -⟩ := h.bkt t ht
    have hw := hv.2.2.1
    rw [BitVec.add_assoc, show 8#64 + 16#64 = 24#64 by decide] at hw
    exact ⟨h1, hR.area h2 (bucket_noWrap h1) (by decide) h3, hR.apartRes (by decide) h3,
      hR.apartVec (by decide) h3, h4, hw⟩

end

#guard_axioms hintMapAt_of
#guard_axioms Entry2.of_map

end ProverX64V3Clmul.Execute.ExecOnce
