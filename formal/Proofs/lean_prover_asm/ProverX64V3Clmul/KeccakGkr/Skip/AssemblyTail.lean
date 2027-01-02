module

public import ProverX64V3Clmul.KeccakGkr.Skip.AssemblyFacts
public import ProverX64V3Clmul.KeccakGkr.Skip.Epilogue

/-!
# Closure1's claim, from `b43` to the return (x86-64)

`claim_tail`: from `b43`, the slot in place (full, or filled by `empty_run`), the claim's start
(`claim_start`), its tasks (`claim_loop`) and the return (`epilogue_run`). The caller's stack is
`m0`'s, the state below the entry's pushes (`belowPushes`), so that the run's writes stay below
the pushes and the return address.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

public section

variable [Host] {C : Conf} {k : Nat}

/-- **The claim, from `b43` to the return**, from Closure1's entry `m` and the caller's state `m0`
below its pushes, the runtime at `σ` after a run from `m0` with no gifts: at `b43`, RSP `F`, RDI the
claim's start, R12 the slot, R13 the task closure, RBP the pushed RBP's address, the claim's end
`stopN` at `F + 248`; the tasks' memory and the slot's blocks as `claim_loop` asks; the model's state
`mst` in the totals; the pushes and the return address in place, not the runtime's, off the run's
writes. A stop, or the return to `m`'s return address with the callee-saved registers back, the
run's effect a `Frame` writing `m0`'s stack, the box's sums and the totals, and the totals
`skipTask`'s over the claim. -/
theorem claim_tail (hp : Placed code k) {rt : Runtime} {S S' j : Nat}
    (hms : MemsetC C rt S') {WitInv : DataMem → Prop} {WitFp : BitVec 64 → Prop}
    {blocks : ℕ → ℕ → ℕ → BitVec 64} {A : TaskAddrs} {Wt : Layer.LayerWitness} {step nG : Nat}
    {ws : ℕ → Array (BitVec 64)} {gs : ℕ → ℕ → BitVec 64} {F : BitVec 64} {start stopN : Nat}
    {mst : SkipBlock × (ℕ → ℕ → BitVec 64)} {m : MachineData}
    {Has : ℕ → ℕ → Prop} (hlay : LayerHasW C S' A.wit WitInv WitFp Has blocks)
    (hhas : ∀ s < (Wt.rounds step).length, ∀ g < Wt.written, Has ((Wt.rounds step).getD s 0) g) (hwfr : WitFrame WitInv WitFp)
    (hstg : StageSpecW C k) {σ0 σ : RtState} {m0 : MachineData} {W : BitVec 64 → Prop}
    (h0 : RtPre rt S σ0 m0) {st : MachineState} (hf : Frame rt σ0 σ W (fun _ ↦ False) m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b43Offset)) (hrsp : rspOf st.data = F)
    (hj : (F - 8#64).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S)
    (hfr : ∀ p, InRange (F - 8#64) 33896 p → scratchRet m0 S p)
    (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64) (hal : F.toNat % 32 = 0)
    (hE : TaskEnv A Wt.written Wt.shape.nBlocks (Wt.rounds step).length nG
      (fun s ↦ (Wt.rounds step).getD s 0) ws gs WitInv WitFp st.data.dmem)
    (hw : TaskWrap A (Wt.rounds step).length nG)
    (hFp : ∀ p, TaskFp A (Wt.rounds step).length nG WitFp p → ¬ σ.own p ∧ ¬ scratchRet m0 S p ∧
      ¬ InRange A.box 30016 p ∧ ¬ InRange A.buf 3640 p)
    (hbx : ∀ p, InRange A.box 30112 p ∨ InRange A.buf 3640 p →
      ¬ σ.own p ∧ ¬ scratchRet m0 S p ∧ ¬ WitFp p)
    (hbW : ∀ c < 3, Apart A.box 30112 (A.wb c) 12800)
    (hcB : ∀ p, SkipConstFp p → ¬ InRange A.box 30112 p)
    (hbb : Apart A.box 30112 A.buf 3640) (hbAl : A.box.toNat % 32 = 0)
    (hbG : GotApart A.box 30112) (hbufG : GotApart A.buf 3640)
    (hbM : Mapped st.data.dmem A.box 30112) (hbufM : Mapped st.data.dmem A.buf 3640)
    (hstart : start < stopN) (hstopN : stopN ≤ (Wt.rounds step).length * Wt.written)
    (hstop64 : stopN < 2 ^ 64)
    (hrows : ∀ t < stopN, 2 * taskRow Wt.written Wt.shape.nBlocks t + 1 < nG)
    (hmw : mst.1.weights = ws) (htot : ∀ i < 65, TotAt st.data.dmem A.buf i (mst.2 i))
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 start) (hr12 : reg st.data .r12 = A.slot)
    (hr13 : reg st.data .r13 = A.fc) (hdf : st.data.df = false)
    (hstop : WordAt st.data.dmem (F + 248#64) 8 stopN)
    (hst : StackOk m 48) (hrbp : reg st.data .rbp = rspOf m - 8#64) (hsv : Saves m st.data.dmem)
    (hret : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hpush : ∀ p, InRange (rspOf m - 48#64) 56 p → ¬ σ.own p ∧ ¬ scratchRet m0 S p ∧
      ¬ InRange A.box 30016 p ∧ ¬ InRange A.buf 3640 p)
    (hpushM : Mapped st.data.dmem (rspOf m - 48#64) 56)
    (hCm : ∀ p, scratchRet m0 S p → C.Rd p ∧ C.Wr p)
    (hCb : ∀ p, InRange A.box 30112 p → C.Rd p ∧ C.Wr p) (hCt : ∀ p, InRange A.buf 3640 p → C.Rd p ∧ C.Wr p)
    (hCr : ∀ p, TaskFp A (Wt.rounds step).length nG WitFp p → C.Rd p) (hCG : ∀ p, InRange (gotAddr "memset") 8 p → C.Rd p)
    (hCp : ∀ p, InRange (rspOf m - 48#64) 56 p → C.Rd p ∧ C.Wr p) :
    Eventually C.tr (fun st' ↦
      st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧ st'.data.df = false ∧
      Frame rt σ σ (fun p ↦ scratchRet m0 S p ∨ InRange A.box 30016 p ∨ InRange A.buf 3640 p)
        (fun _ ↦ False) st.data st'.data ∧
      ∀ i < 65, TotAt st'.data.dmem A.buf i
        (((List.range' start (stopN - start)).foldl (skipTask Wt step blocks gs) mst).2 i)) st := by
  have hFr : ∀ {p : BitVec 64}, InRange (F - 8#64) 33896 p ↔
      (F - 8#64).toNat ≤ p.toNat ∧ p.toNat < (F - 8#64).toNat + 33896 := ProverX64V3Clmul.Runtime.inRange_iff hfrN
  have hF8 : (F - 8#64).toNat + 8 = F.toNat := by bv_omega
  have hFwin : ∀ {c n : Nat} {p : BitVec 64}, c + n ≤ 33888 → 0 < n →
      (InRange (F + BitVec.ofNat 64 c) n p ↔ F.toNat + c ≤ p.toNat ∧ p.toNat < F.toNat + c + n) :=
    fun h hn ↦ inRange_win (by omega) hn
  have hcF : ∀ p, SkipConstFp p → TaskFp A (Wt.rounds step).length nG WitFp p :=
    fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  have hfS : ∀ p, InRange (F - 8#64) 33896 p → ¬ TaskFp A (Wt.rounds step).length nG WitFp p :=
    fun p h hp ↦ (hFp p hp).2.1 (hfr p h)
  -- `b43`: the masks, the task closure and the slot in the frame.
  have hfrM : Mapped st.data.dmem (F - 8#64) 33896 := fun i hi ↦
    hf.stk' h0 (hfr _ (inRange_add (by decide) hi))
  obtain ⟨hl, -, -⟩ := hE.consts
  have hap : ∀ n ∈ lcpiNs, 0 < (lcpiBytes n).length →
      Apart (F - 8#64) 33896 (addrOf (lcpi n)) (lcpiBytes n).length := fun n hn hpos ↦
    apart_of_not_inRange hfrN (by decide) hpos fun i hi h ↦ hfS _ h
      (hcF _ (.inl ⟨n, hn, inRange_ofNat hi (by have := (hl n hn).2.1; unfold NoWrap at this; omega)⟩))
  refine (claim_start hp hpc hrsp hfrM hfrN hal (hl 5 (by decide)).1 (hl 5 (by decide)).2.1
    (hl 10 (by decide)).1 (hl 10 (by decide)).2.1 (hap 5 (by decide) (by decide))
    (hap 10 (by decide) (by decide)) (fun p h ↦ hCm p (hfr p h)) (fun p h ↦ hCr p (hcF p (.inl ⟨5, by decide, h⟩)))
    fun p h ↦ hCr p (hcF p (.inl ⟨10, by decide, h⟩))).bindR
    fun s0 ⟨hpc0, hrsp0, hr140, hreg0, hdf0, hk0, hso0, hfc0, hs0, hmask0⟩ ↦ ?_
  -- What `b43` writes: three words of the frame.
  let V : BitVec 64 → Prop := fun p ↦
    InRange (F + 240#64) 8 p ∨ InRange (F + 464#64) 8 p ∨ InRange (F + 3680#64) 64 p
  have hVF : ∀ p, V p → InRange (F - 8#64) 33896 p := fun p h ↦ by
    rcases h with h | h | h
    · rw [hFwin (c := 240) (by decide) (by decide)] at h; exact hFr.2 (by omega)
    · rw [hFwin (c := 464) (by decide) (by decide)] at h; exact hFr.2 (by omega)
    · rw [hFwin (c := 3680) (by decide) (by decide)] at h; exact hFr.2 (by omega)
  have hso0' : SameOutside st.data.dmem s0.data.dmem V := fun p hp ↦
    hso0 p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h))) (fun h ↦ hp (.inr (.inr h)))
  have hF0 : Frame rt σ σ V (fun _ ↦ False) st.data s0.data :=
    Frame.stack_writes h0 hf hk0 hso0' (fun p h ↦ hfr p (hVF p h)) fun _ h ↦ h.elim
  have hf0 : Frame rt σ0 σ (fun p ↦ W p ∨ V p) (fun _ ↦ False) m0 s0.data :=
    (hf.trans hF0).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id
  have hE0 := hE.congr hw hwfr fun p hp _ ↦ hso0' p fun h ↦ hfS p (hVF p h) hp
  have hFl : Frame rt σ σ (fun p ↦ scratchRet m0 S p ∨ InRange A.box 30016 p ∨
      InRange A.buf 3640 p) (fun _ ↦ False) s0.data s0.data :=
    ⟨fun _ _ h ↦ h, hf0.2.1, hf0.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, hf0.2.2.2.2.2.1, ⟨rfl, rfl⟩,
      HoleKept.refl _⟩
  have hbx' : ∀ {p : BitVec 64}, InRange A.box 30112 p ∨ InRange A.buf 3640 p → ¬ V p :=
    fun h hv ↦ (hbx _ h).2.1 (hfr _ (hVF _ hv))
  have hF248 : WordAt s0.data.dmem (F + 248#64) 8 (BitVec.ofNat 64 stopN).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstop64]
    refine hstop.of_agree fun i hi ↦ hso0' _ fun h ↦ ?_
    have hp : (F + 248#64 + BitVec.ofNat 64 i).toNat = F.toNat + 248 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)]
    rcases h with h | h | h
    · rw [hFwin (c := 240) (by decide) (by decide)] at h; omega
    · rw [hFwin (c := 464) (by decide) (by decide)] at h; omega
    · rw [hFwin (c := 3680) (by decide) (by decide)] at h; omega
  have hr12' := hreg0 .r12 (by decide) (by decide)
  have hr13' := hreg0 .r13 (by decide) (by decide)
  refine (claim_loop hp hms hlay hhas hwfr hstg h0 hf0 hj hS hfr hfrN hal hE0 hw hFp hbx hbW hcB
    hbb hbAl hbG hbufG (fun i hi ↦ hk0 _ (hbM i hi)) (fun i hi ↦ hk0 _ (hbufM i hi)) hstopN hstop64
    hrows hCm hCb hCt hCr hCG (stopN - start - 1) start s0 mst (by omega) hmw hpc0 hrsp0
    (by rw [hreg0 .rdi (by decide) (by decide), hrdi]) (by rw [hr12', hr12])
    (by rw [hr13', hr13]) hr140 (by rw [hreg0 .rbp (by decide) (by decide), hrbp])
    (hdf0.trans hdf) hFl
    (fun i hi t ht ↦ (htot i hi t ht).of_agree fun y hy ↦ hso0' _ (hbx' (.inr
      (inRange_off (by omega) (by decide)))))
    (by rw [← hr13]; exact hfc0) hF248 (by rw [← hr12]; exact hs0) hmask0).bindR fun s1 h1 ↦ ?_
  obtain ⟨hpc1, hrsp1, hrbp1, hdf1, hF1, htot1⟩ := h1
  rw [show stopN - start - 1 + 1 = stopN - start by omega] at htot1
  -- The return: the pushes and the return address kept.
  have hF01 := hF0.trans hF1
  have hpk : ∀ p, InRange (rspOf m - 48#64) 56 p → s1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ by
      obtain ⟨ho, hs, hb, hu⟩ := hpush p hp
      refine hF01.get_eq ho (fun h ↦ ?_) (fun h ↦ h.elim id id) (by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        exact hpushM i hi)
      rcases h with h | h | h | h
      · exact hs (hfr _ (hVF _ h))
      · exact hs h
      · exact hb h
      · exact hu h
  have hN48 : 48 ≤ (rspOf m).toNat := hst.1
  have hsv1 : Saves m s1.data.dmem := hsv.of_same hN48 fun p hp ↦ hpk p (by
    unfold InRange at hp ⊢; omega)
  have hret1 : ∀ i < 8, s1.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hpk _ (by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by have := hst.2.1; bv_omega)]
      have := hst.2.1
      have : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := by
        rw [toNat_add_ofNat _ _ (by omega)]
      bv_omega)]
    exact hret i hi
  have hM1 : Mapped s1.data.dmem (rspOf m - 48#64) 56 := fun i hi ↦
    hF01.kept_at (hpushM i hi) (hpush _ (inRange_add (by decide) hi)).1 (by simp)
  refine (epilogue_run hp hst hpc1 hrbp1 hsv1 hM1 hret1 hCp).monoR
    fun s2 ⟨hpc2, hrsp2, hd2, hcs2, hdf2⟩ ↦ ⟨hpc2, hrsp2, hcs2, hdf2.trans hdf1, ?_,
      fun i hi t ht ↦ (htot1 i hi t ht).of_agree fun _ _ ↦ by rw [hd2]⟩
  · refine (hF01.congr hd2).mono (fun p h ↦ ?_) fun _ h ↦ h.elim id id
    rcases h with h | h
    · exact .inl (hfr _ (hVF _ h))
    · exact h

end

end ProverX64V3Clmul.KeccakGkr.Skip
