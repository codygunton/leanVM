module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Calls
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Spec
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The call of `Round::add` in `prove_layer` (x86-64)

`AddData`: what the callee reads, by its contract (`AddPre`). `LRun.add`: from the callee's entry to its return. The sums are in the frame, at the kit's offset `os`; each region that the callee reads is in the frame off the sums, or a
stretch keeps it.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Statement.Commit
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers (F192At)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **What `Round::add` reads**: its arguments in registers, the `Round`, the rows' slices, the weight, its constants, the sums. -/
structure AddData [Kraken.Labels] (A : Args) (F : PowerField) (tb : ℕ → ℕ → Limbs) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (sums : Fin 8 → ℕ → ℕ) (eq : F192) (m : MachineData) : Prop where
  regs : reg m .rdi = A.rd ∧ reg m .rsi = A.sp ∧ reg m .rdx = A.rows ∧ reg m .rcx = A.ep
  round : UsizeAt m.dmem (A.rd + 32#64) A.wp.toNat ∧ UsizeAt m.dmem (A.rd + 40#64) (9 * width) ∧ UsizeAt m.dmem (A.rd + 56#64) A.cp.toNat ∧ UsizeAt m.dmem (A.rd + 64#64) (3 * width) ∧
    UsizeAt m.dmem (A.rd + 72#64) A.fp.toNat
  tabs : WordsAt m.dmem A.wp (9 * width) a ∧ WordsAt m.dmem A.cp (3 * width) c ∧ FieldAt m.dmem A.fp A.tbp F tb
  rows : ∀ i : Fin 4, UsizeAt m.dmem (A.rows + BitVec.ofNat 64 (16 * i.val)) (A.tp i).toNat ∧ UsizeAt m.dmem (A.rows + BitVec.ofNat 64 (16 * i.val + 8)) (3 * width) ∧ WordsAt m.dmem (A.tp i) (3 * width) (t i)
  eq : F192At m.dmem A.ep eq
  srcs : ∀ i < 12, (addrOf (srcLabels.getD i "")).toNat % 32 = 0 ∧ WordsAt m.dmem (addrOf (srcLabels.getD i "")) 4 fun w ↦ (srcWords.getD i []).getD w 0
  sums : WordsAt m.dmem A.sp 72 fun n ↦ sums ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)

/-- A region that the callee reads: each byte is one that a stretch keeps, or one of the frame's off the sums. -/
def ReadR [Kraken.Labels] (c : LCall) (σ : RtState) (d : DataMem) (os : Nat) (r : Region) : Prop :=
  0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → Keep c σ d q ∨ ∃ j, 16 ≤ j ∧ j < 74480 ∧ (j < os ∨ os + 576 ≤ j) ∧ q = c.l + BitVec.ofNat 64 j

end

public section

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {S : Nat} {R : MachineState → Prop}

/-- **A call of `Round::add`.** -/
theorem LRun.add (hadd : AddSpec c.rt S) (hSi : Fits c (S + addFrame)) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! roundAddLabel) {A : Args} {F : PowerField} {tb : ℕ → ℕ → Limbs} {a k : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ} {sums : Fin 8 → ℕ → ℕ} {eq : F192}
    (hD : AddData A F tb a k t sums eq st.data) {os : Nat} (hsp : A.sp = c.l + BitVec.ofNat 64 os) (ho : 16 ≤ os ∧ os + 576 ≤ 74480) (hrd : ∀ r ∈ A.reads, ReadR c σc st.data.dmem os r)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σc st'.data →
      LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16), (os, os + 576)] st.data σc st'.data →
      WordsAt st'.data.dmem (c.l + BitVec.ofNat 64 os) 72 (fun n ↦ addQuadWords F tb a k t sums eq ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hrt, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have L := h.lst he (r := 8) hr hdf
  have hfr := he.frameOk.1
  have hs := hrt.1
  have hSN : NoWrap (rspOf st.data - BitVec.ofNat 64 (S + addFrame)) (S + addFrame + 8) := by
    have a1 := hs.1
    have a2 := hs.2.1
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans a1), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt a1 (BitVec.isLt _))]
    omega
  have stkS : ∀ q, scratchRet st.data (S + addFrame) q → skipK.Stk c.dc q := fun q hq ↦ scratchRet_stk hfr hr hSi' hq
  -- The sums.
  have sIn : ∀ q, InRange A.sp 576 q → ∃ i < 576, q = c.l + BitVec.ofNat 64 (os + i) := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact ⟨i, hi, by rw [hsp, Prove.add_add_ofNat]⟩
  have hspN : (c.l + BitVec.ofNat 64 os).toNat = c.l.toNat + os := hfr.base_add (o := os) (show os < 74480 by omega)
  have hcl : c.l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  have sN : NoWrap A.sp 576 := by
    unfold NoWrap
    rw [hsp, hspN]
    omega
  have inj : ∀ {i j : Nat}, i < 74480 → j < 74480 → c.l + BitVec.ofNat 64 i = c.l + BitVec.ofNat 64 j → i = j := fun {i j} hi hj e ↦ by
    have e1 : (c.l + BitVec.ofNat 64 i).toNat = c.l.toNat + i := hfr.base_add (o := i) hi
    have e2 : (c.l + BitVec.ofNat 64 j).toNat = c.l.toNat + j := hfr.base_add (o := j) hj
    rw [e, e2] at e1
    omega
  have rApart : ∀ r ∈ A.reads, Apart A.sp 576 r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Mapped st.data.dmem r.1 r.2 := fun r hr' ↦ by
    obtain ⟨r1, r2, r3⟩ := hrd r hr'
    refine ⟨apartB (a := (A.sp, 576)) sN r2 (Nat.succ_pos _) r1 fun q h1 h2 ↦ ?_, r2, fun i hi ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := sIn q h1
      rcases r3 _ h2 with h' | ⟨j, j1, j2, j3, e⟩
      · exact h'.2.2 (hfr.frame_stack (o := os + i) (show os + i < 74480 by omega))
      · have := inj (by omega) j2 e
        omega
    · rcases r3 _ (inRange_of_lt _ hi) with h' | ⟨j, -, j2, -, e⟩
      · exact h'.1
      · rw [e]; exact (L.frameAt j2).1
  have sApart : ∀ r ∈ (A.sp, 576) :: A.reads, Apart r.1 r.2 (rspOf st.data - BitVec.ofNat 64 (S + addFrame)) (S + addFrame + 8) := fun r hr' ↦ by
    rcases List.mem_cons.mp hr' with rfl | hr'
    · refine apartB (a := (A.sp, 576)) (b := (_, _)) sN hSN (Nat.succ_pos _) (Nat.succ_pos _) fun q h1 h2 ↦ ?_
      obtain ⟨i, hi, rfl⟩ := sIn q h1
      exact L.offScratch hSi' (show 16 ≤ os + i by omega) (by omega) h2
    · obtain ⟨r1, r2, r3⟩ := hrd r hr'
      refine apartB (b := (_, _)) r2 hSN r1 (Nat.succ_pos _) fun q h1 h2 ↦ ?_
      rcases r3 q h1 with h' | ⟨j, j1, j2, -, rfl⟩
      · exact h'.2.2 (stkS q h2)
      · exact L.offScratch hSi' j1 j2 h2
  have hG := L.regGot (f := "memset") (by decide)
  have hgot : GotAt st.data (S + addFrame) [] ["memset"] := by
    refine ⟨fun l hl ↦ ?_, List.pairwise_singleton ..⟩
    rw [List.mem_singleton.mp hl]
    refine ⟨fun i hi ↦ ?_, hG.1.2.2.1, apartB (a := (gotAddr "memset", 8)) (b := (_, _)) hG.1.2.2.1 hSN (Nat.succ_pos _) (Nat.succ_pos _) fun q h1 h2 ↦ ?_, fun _ h' ↦ absurd h' List.not_mem_nil⟩
    · exact ProverAsm.Runtime.bytesAt_of_word hG.2 i hi
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h1
      exact hrt.2.2.2.2.2 "memset" (by decide) i hi h2
  have hW : ∀ q, InRange A.sp 576 q ∨ scratchRet st.data (S + addFrame) q → scratchRet c.m0 c.N q := fun q hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := sIn q hq
      exact he.stk_ret (hfr.frame_stack (o := os + i) (show os + i < 74480 by omega))
    · exact he.stk_ret (stkS q hq)
  refine Eventually.bind (Spec.apply (hadd A F tb a k t sums eq) hpc ⟨⟨hs, hdf, hcr.1, hgot, hD.regs.1, hD.regs.2.1, hD.regs.2.2.1, hD.regs.2.2.2, hD.round.1, hD.round.2.1, hD.round.2.2.1, hD.round.2.2.2.1, hD.round.2.2.2.2,
    hD.tabs.1, hD.tabs.2.1, hD.tabs.2.2, hD.rows, hD.eq, hD.srcs, hD.sums, rApart, sApart⟩, Runtime.DataOk.of_inv h.frame.2.1 fun q hq ho ↦ h.fix_off he (.inl (hW q hq)) (.inl ho)⟩)
    fun st' ⟨h1, h2, hw, hsame, hsv, hdf'⟩ ↦ ?_
  have hF : Skip.Frame c.rt σc σc (fun q ↦ InRange A.sp 576 q ∨ scratch st.data (S + addFrame) q) (fun _ ↦ False) st.data st'.data := by
    have hW' : ∀ q, InRange A.sp 576 q ∨ scratch st.data (S + addFrame) q → scratchRet c.m0 c.N q := fun q hq ↦ hW q (hq.imp_right scratch_ret)
    refine Skip.Frame.of_heap_writes h.frame.2.1 h.frame.2.2.1 h.frame.2.2.2.2.2.1 hsv.2 hsame (fun q hq ho ↦ h.fix_off he (.inl (hW' q hq)) (.inl ho)) (fun q hq ↦ h.stackMapped he (hW' q hq))
      fun l hl i hi hq ↦ (h.got_off he hl hi).1 (hW' _ hq)
  obtain ⟨a1, a2⟩ := h.after (D := fun _ ↦ False) (bl' := bl) (dr := [(0, 16), (os, os + 576)]) he hr hdf hSi hF h2 hdf' (hsv.1 .rbp rfl) (List.mem_cons_self ..) (fun q hq ↦ hq.symm.imp_right fun hq ↦ .inl (by
      obtain ⟨i, hi, rfl⟩ := sIn q hq
      exact ⟨(os, os + 576), by simp, os + i, by omega, by simp, by simp only; omega, rfl⟩)) (fun _ hq ↦ hq.elim) (fun _ hq ↦ hq.elim)
    (fun _ hb ↦ .inl hb) (fun _ hb ↦ .inl hb) (fun b hb ↦ ⟨(h.blocks b hb).1, .inl hb⟩) h.blApart
  exact cont st' h1 (fun r hr ↦ hsv.1 r hr) a1 (a2.sub fun q hq ↦ ⟨hq, id, id⟩) (hsp ▸ hw)

end

#guard_axioms LRun.add

end ProverX64V3Clmul.KeccakGkr.ProveLayer
