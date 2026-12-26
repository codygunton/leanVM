module

public import ProverX64V3Clmul.Trace.Append.Joins

/-!
# The link before the first table, and a dispatch's end linked (x86-64)

`AppendPre.link0`: at the prologue's end the link before the first table (`Link` after no table)
holds: the prologue writes only the frame through the return address, keeping the saved registers'
words, the parts' words and the return address.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The frame through the return address is the frame and the stack below it, or the saved
registers' words. -/
theorem low_or_upper {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hF224 : F.toNat + 224 ≤ 2 ^ 64)
    (hq : InRange (F - 8#64) 232 q) : low F S q ∨ upper F q := by
  have e := hF.fb
  have hlo := hF.lo
  rw [Runtime.inRange_iff (by omega), e] at hq
  by_cases h : q.toNat < F.toNat + 168
  · left
    unfold low
    rw [Runtime.inRange_iff (by have := hF.lowBase; omega), hF.lowBase]
    omega
  · right
    have e168 : (slot F 168).toNat = F.toNat + 168 := by rw [slot, toNat_add_ofNat _ _ (by omega)]
    unfold upper
    rw [Runtime.inRange_iff (by omega), e168]
    omega

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- **The link before the first table**, at the prologue's end `d`: memory kept, changed only in the
frame through the return address (`F - 8` to `F + 224`), the entry's saved registers and return
address in the frame (`PSaved`), the parts' words (`PWords`) and their end at `F + 128`. -/
theorem AppendPre.link0 (hpre : AppendPre rt S Sw Sd A m0) {d : DataMem} (hk : Kept m0.dmem d)
    (hso : SameOutside m0.dmem d (InRange (A.F - 8#64) 232)) (hsv : PSaved A.F m0 d)
    (hw : PWords A.F A.Q0 d) (hlast : WordAt d (slot A.F 128) 8 (A.Q0.ent A.Q0.P).toNat) :
    Link rt S 0 A m0 A.σ0 d := by
  obtain ⟨eF, hF224, hlo, hrsp0⟩ := hpre.pro.nums
  have hFF : FrameFit S A.F := (hpre.thyp .xor).frame
  have hKX : ∀ t q, (A.g t).K q → A.Kd .xor q := fun t q hq ↦ ⟨t, Nat.zero_le _, hq⟩
  have hKf : ∀ q, A.Kd .xor q → d.get? q = m0.dmem.get? q := fun q hq ↦ hso q (hpre.k_off hq).1
  have hkr : ∀ q, A.Krd .xor q → d.get? q = m0.dmem.get? q := fun q hq ↦ hKf q (hpre.kd_of_krd hq)
  -- The frame through the return address, in the entry's stack.
  have hsr : ∀ q, low A.F S q ∨ upper A.F q → scratchRet m0 (S + 224) q := fun _ hq ↦ hpre.ret_of_frame hq
  refine ⟨hk, fun tb _ q hq ↦ hKf q (hKX tb q (hpre.fpK tb q hq)),
    fun tb _ q hq ↦ (hpre.k_off (hKX tb q hq)).2, fun tb _ q hq ↦ hpre.pro.zLive q ⟨tb, Nat.zero_le _, hq⟩,
    fun tb _ b hb ↦ hpre.pro.bLive b (A.mem_Bd (Nat.zero_le _) hb),
    fun q hq ↦ ⟨hpre.pro.pre.2.2.2.1 q (hsr q hq), hpre.pro.stackLive q (hsr q hq)⟩,
    fun h2 ↦ ?_, fun h2 ↦ closed_of_agree (hpre.pool h2).closed fun q hq ↦
      hKf q (hpre.pool_kd h2 .xor (.inl ⟨h2, .inl hq⟩)), ⟨rfl, rfl⟩,
    fun h2 ↦ Woken.of_kept fun q hq ↦ hKf q (hpre.pool_kd h2 .xor (.inl ⟨h2, .inr (.inl hq)⟩)),
    fun h2 q hq ↦ hKf q (hpre.pool_kd h2 .xor (.inl ⟨h2, .inr (.inl (arr_zero h2 hq))⟩)),
    hsv, fun _ ↦ hw.pp, fun _ ↦ hlast, hw.P, fun h2 ↦ ?_, fun q hq ↦ ?_, fun q ho ↦ .inl (.inl ho),
    fun b hb _ ↦ hb, fun b hb hn ↦ absurd hb hn⟩
  · -- The pool, kept by every table.
    exact PoolAt.of_agree (hpre.pool h2).pool hk (fun q hq ↦ hKf q (hpre.pool_kd h2 .xor (.inl ⟨h2, .inl hq⟩)))
      (fun q hq ↦ hKf q (hpre.pool_kd h2 .xor (.inl ⟨h2, .inr (.inl hq)⟩)))
      fun q hq ↦ hkr q ((hpre.pub .xor).pubK q (.inl hq))
  · -- The workers' scratches, off the frame.
    have hts := hpre.scr0 h2
    have hoff := hpre.scratch h2
    refine ⟨A.lines0, TlsScratch.keep hts hk hso fun i hi q hq hin ↦ ?_, hoff,
      fun i hi q hq ↦ .inl (.inr (.inr ⟨h2, i, hi, hq⟩))⟩
    obtain ⟨h1, h2', -⟩ := hoff i hi q (.inl hq)
    rcases low_or_upper hFF hF224 hin with h | h
    · exact h1 h
    · exact h2' h
  · -- Memory changed only in the entry's stack, but its return address.
    by_cases hf : InRange (A.F - 8#64) 232 q
    · rw [Runtime.inRange_iff (by omega), eF] at hf
      by_cases hr : q.toNat < A.F.toNat + 216
      · exact absurd (.inr (.inr (.inl (by rw [KeccakGkr.scratch_iff (by omega)]; omega)))) hq
      · have e216 : (slot A.F 216).toNat = A.F.toNat + 216 := by rw [slot, toNat_add_ofNat _ _ (by omega)]
        have hin : InRange (slot A.F 216) 8 q := (Runtime.inRange_iff (by omega)).mpr (by omega)
        rw [← addr_of_sub' (slot A.F 216) q]
        exact hsv.ret _ hin
    · exact hso q hf

end

end

end ProverX64V3Clmul.Trace.Append
