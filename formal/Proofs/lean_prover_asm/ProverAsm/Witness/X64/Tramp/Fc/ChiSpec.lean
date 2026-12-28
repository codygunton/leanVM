module

public import ProverAsm.Witness.X64.Tramp.Fc.IotaPiece
public import ProverAsm.Witness.X64.Tramp.Fc.LinearPiece
public meta import ProverAsm.Witness.X64.Tramp.Fc.ChiWalks

/-!
# `from_committed`'s χ and ι meet `FcChiSpec`

`fcChi_spec`: `from_committed`'s trampoline placed at `k` meets `FcChiSpec k`. From directive
`774` with `FcChiPre`: χ's prologue (`fwP`: RAX the state plus 32 and RCX `u` plus 32 from the
frame's words `224` and `128`, the swap loops' frame pointers), χ's loops (`fc_head_step`,
`fc_chi_loop`), ι's entry (`fwE`: RBX the state from the frame's word `40`) and ι's loop
(`fc_iota_loop`), to `853` with the state `iota r (chi u st)`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Model.KeccakGkr.Witness (Buf)
open ProverAsm.Witness.X64.Tramp (bufOf BufIs stateBytes frameWord TableOff)
open LeanVM.Parameters (keccakRC)
open ProverAsm.Statement.Keccak (rcLabel rcBytes)

public section

/-- χ on the words of `U`, word by word. -/
theorem chi_chiWord (U st : Buf) {k : Nat} (hk : k < 12800) :
    ProverAsm.Model.KeccakGkr.Witness.chi U st k = chiWord U k := by
  have := ProverAsm.Model.KeccakGkr.Witness.chi_at U st (j := k / 8) (w := k % 8) (by omega)
    (by omega)
  rw [show 8 * (k / 8) + k % 8 = k by omega] at this
  rw [this, chiWord]

/-- A mapped buffer's words, as `bufOf` reads them. -/
theorem wordBytes_bufOf {d : DataMem} {a : BitVec 64} {k : Nat}
    (h : Mapped d (a + BitVec.ofNat 64 (8 * k)) 8) :
    WordBytes d (a + BitVec.ofNat 64 (8 * k)) (bufOf d a k).toBitVec := by
  have hw := wordBytes_wordOf h
  rw [bufOf_of_wordBytes hw, UInt64.toBitVec_ofBitVec]
  exact hw

section
variable [Host] {rt : ProverAsm.Runtime.Runtime} {k : Nat}

/-- **χ and ι** (`774 → 853`). -/
theorem fcChi_spec (hp : Placed fcCode k) : FcChiSpec rt k := by
  intro Rd Wr m hacc hpre
  have hist := hacc.state; have hiu := hacc.u; have hif := hacc.frame
  simp only [FcChiPre, StU, stateBytes] at hpre
  generalize hst : fcPtr m 40 = st at hpre
  generalize hu : fcPtr m 24 = u at hpre
  generalize hr : (reg m .r14).toNat = r at hpre
  obtain ⟨hF, hr1, hr24, h224, h128, ⟨hstM, hstNw, huM, huNw, hap, hFB⟩, hrct, hdf⟩ := hpre
  rw [hst] at hist; rw [hu] at hiu
  generalize hf : rspOf m = f at hFB hif
  have hFmap : Mapped m.dmem f fcFrameBytes := hf ▸ hF.2.1
  have hFnwf : NoWrap f fcFrameBytes := hf ▸ hF.2.2
  have hFnw : f.toNat + 1408 ≤ 2 ^ 64 := hFnwf
  have hstNw' : st.toNat + 102400 ≤ 2 ^ 64 := hstNw
  have huNw' : u.toNat + 102400 ≤ 2 ^ 64 := huNw
  -- The frame's bytes are apart from the state and `u`.
  have hin : ∀ i < 1408, FcFrameAndBelow m 0 (f + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold FcFrameAndBelow
    rw [hf, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Nat.zero_add]
    exact inRange_off hFnwf hi
  have hapSt : Apart st 102400 f fcFrameBytes :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hFnwf hstNw fun i hi h ↦
      (hFB _ (hin i hi)).1 h)
  have hapU : Apart u 102400 f fcFrameBytes :=
    apart_symm (apart_of_not_inRange (by decide) (by decide) hFnwf huNw fun i hi h ↦
      (hFB _ (hin i hi)).2 h)
  have hnotF : ∀ o, o + 8 ≤ 1408 → ∀ t < 8, ¬ InRange st 102400 (f + BitVec.ofNat 64 o + BitVec.ofNat 64 t) :=
    fun o ho t ht h ↦ (hFB _ (by rw [addr_add]; exact hin _ (by omega))).1 h
  have hfw : ∀ o, o + 8 ≤ 1408 → WordBytes m.dmem (f + BitVec.ofNat 64 o) (BitVec.ofNat 64 (frameWord m o)) :=
    fun o ho ↦ by rw [← hf]; exact fc_frame_bytes hF (by unfold fcFrameBytes; omega)
  /- 1. χ's prologue. -/
  let pEnv : Env := cpT.env m [(f, fcFrameBytes)] fun j ↦ if j = 24 then st + 32#64 else u + 32#64
  have hwfP : pEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hFmap, hFnwf⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (fc_one_region rfl hne hb hb').elim
  have hmP : Match pEnv cpT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, cpT]) (fun p hp ↦ ?_) (by simp [cpT]) (by simp [cpT])
      (by simp [cpT]) (fun w hw i hi ↦ ?_) (by simp [cpT])
    · simp only [cpT, List.mem_singleton] at hp
      subst hp
      show rspOf m = f + BitVec.ofInt 64 0
      rw [hf]; simp
    · simp only [cpT, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · show m.dmem.get? (f + BitVec.ofNat 64 (224 + i)) = some (byteOf (st + 32#64) i)
        rw [← addr_add]
        refine (hfw 224 (by decide) i hi).trans ?_
        rw [h224, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show m.dmem.get? (f + BitVec.ofNat 64 (128 + i)) = some (byteOf (u + 32#64) i)
        rw [← addr_add]
        refine (hfw 128 (by decide) i hi).trans ?_
        rw [h128, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨pax, pcx, pdx, psp, p9, p10, p11, p12, p13, p15, pmem, pkeep⟩ := fwP_facts
  refine walk_thenRun hp fwP hwfP (.of ⟨ProverAsm.Runtime.roIn (show 0 ∈ [0] by decide) hif, trivial⟩) ⟨trivial, trivial⟩ rfl hmP ⟨fun s1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hsame1 : ∀ p, s1.data.dmem.get? p = m.dmem.get? p := fun p ↦
    hm1.sameOutside_within hwfP (lim := []) (by simp [writesWithin, pmem]) p (by simp)
  have hk1 : Kept m.dmem s1.data.dmem := hm1.kept_ro hwfP
  have hsp1 : rspOf s1.data = f := by
    rw [rspOf, hm1.regs _ _ psp]
    show f + BitVec.ofInt 64 0 = f
    simp
  let U : Buf := bufOf m.dmem u
  have hU : ∀ j < 12800, WordBytes s1.data.dmem (u + BitVec.ofNat 64 (8 * j)) (U j).toBitVec :=
    fun j hj ↦ (wordBytes_bufOf fun i hi ↦ by rw [addr_add]; exact huM _ (by omega)).congr
      fun t _ ↦ hsame1 _
  have h128w : WordBytes s1.data.dmem (f + 128#64) (u + 32#64) := fun t ht ↦ by
    rw [hsame1]
    have := hfw 128 (by decide) t ht
    rwa [h128, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hframe1 : FcFrame s1.data st u f :=
    ⟨hsp1, h128w, fun i hi ↦ hk1 _ (hFmap i hi), hFnwf, hapSt, hapU⟩
  have hhead : FcHeadOk s1.data st u f U 0 := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, hframe1,
      ⟨fun i hi ↦ hk1 _ (hstM i hi), hstNw, huNw, hap, hU, fun j hj ↦ absurd hj (by omega)⟩⟩
    · exact hm1.regs .rax _ pax
    · exact hm1.regs .rcx _ pcx
    · exact hm1.regs .rdx _ pdx
    · exact hm1.regs .r9 _ p9
    · exact hm1.regs .r10 _ p10
  have hkeep1 : ∀ r ∈ [Reg64.rbx, .rbp, .r14], reg s1.data r = reg m r := fun r hr ↦
    hm1.regs r _ (pkeep r hr)
  have hdf1 : s1.data.df = false := hm1.df.trans hdf
  have hptr : ∀ o : Int, (Sym.ptr 0 o).eval pEnv = f + BitVec.ofInt 64 o := fun o ↦ by
    show pEnv.base 0 + _ = _
    rw [Env.base_eq (env := pEnv) (b := f) (n := fcFrameBytes) rfl]
  have h15 : reg s1.data .r15 = f + BitVec.ofInt 64 992 := (hm1.regs _ _ p15).trans (hptr _)
  have h12 : reg s1.data .r12 = f + BitVec.ofInt 64 928 := (hm1.regs _ _ p12).trans (hptr _)
  have h13 : reg s1.data .r13 = f + BitVec.ofInt 64 896 := (hm1.regs _ _ p13).trans (hptr _)
  /- 2. χ. -/
  obtain ⟨d1, pc1⟩ := s1
  simp only [Stop.Ok] at hpc1
  subst hpc1
  refine (toRun (fc_head_step hp hhead hiu hif)).bindR fun s2 ⟨hpc2, hin2, hf2⟩ ↦ ?_
  obtain ⟨d2, pc2⟩ := s2
  simp only at hpc2
  subst hpc2
  refine (toRun (fc_chi_loop hp 1599 (by omega) hin2 hist hiu hif)).bindR fun s3 ⟨hpc3, hchi3, hfr3, hf3⟩ ↦ ?_
  have hf13 := hf2.trans hf3
  obtain ⟨d3, pc3⟩ := s3
  simp only at hpc3
  subst hpc3
  have hchiK : ∀ r, r ∉ fcChiRegs → r ≠ .rbx → reg d3 r = reg d1 r := hf13.2.1
  /- 3. ι's entry: RBX the state. -/
  let eEnv : Env := ieT.env d3 [(f, fcFrameBytes)] fun _ ↦ st
  have hwfE : eEnv.WFRo :=
    Tpl.wf_of (fun e he ↦ by
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨hfr3.map, hfr3.nw⟩)
      fun _ _ _ _ _ _ _ hne hb hb' ↦ (fc_one_region rfl hne hb hb').elim
  have hmE : Match eEnv ieT.S d3 := by
    refine Tpl.match_of (by simp [RegionsOk, ieT]) (fun p hp ↦ ?_) (by simp [ieT]) (by simp [ieT])
      (by simp [ieT]) (fun w hw i hi ↦ ?_) (by simp [ieT])
    · simp only [ieT, List.mem_singleton] at hp
      subst hp
      show rspOf d3 = f + BitVec.ofInt 64 0
      rw [hfr3.rsp]; simp
    · simp only [ieT, List.mem_singleton] at hw
      subst hw
      show d3.dmem.get? (f + BitVec.ofNat 64 (40 + i)) = some (byteOf st i)
      rw [← addr_add, hf13.1 _ (hnotF 40 (by decide) i hi), hsame1]
      refine (hfw 40 (by decide) i hi).trans ?_
      rw [← hst]
      rfl
  obtain ⟨eax, ecx, ebx, esp, emem, ekeep⟩ := fwE_facts
  refine walk_thenRun hp fwE hwfE (.of ⟨ProverAsm.Runtime.roIn (show 0 ∈ [0] by decide) hif, trivial⟩) ⟨trivial, trivial⟩ rfl hmE ⟨fun s4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hsame4 : ∀ p, s4.data.dmem.get? p = d3.dmem.get? p := fun p ↦
    hm4.sameOutside_within hwfE (lim := []) (by simp [writesWithin, emem]) p (by simp)
  have hkE : ∀ r ∈ fcEntryKept, reg s4.data r = reg d3 r := fun r hr ↦ hm4.regs r _ (ekeep r hr)
  have hS4 : SameOutside m.dmem s4.data.dmem (InRange st 102400) := fun p hp' ↦ by
    rw [hsame4, hf13.1 p hp', hsame1]
  have hk4 : Kept m.dmem s4.data.dmem := fun p hp' ↦ by
    rw [hsame4]
    exact hf13.2.2.1 _ (hk1 p hp')
  /- 4. ι's loop. -/
  let C : Buf := ProverAsm.Model.KeccakGkr.Witness.chi U (bufOf m.dmem st)
  obtain ⟨hrby, hrnw, hral, hrnot⟩ := hrct
  have hrcl : rcBytes.length = 192 := by decide +kernel
  have hrAddr : rcWordAddr r = (Kraken.label! rcLabel).toBitVec + BitVec.ofNat 64 (8 * (r - 1)) := rfl
  have hrnw' : (Kraken.label! rcLabel).toBitVec.toNat + 192 ≤ 2 ^ 64 := by
    have := hrnw
    unfold NoWrap at this
    rwa [hrcl] at this
  have hrNw : NoWrap (rcWordAddr r) 8 := by
    unfold NoWrap
    rw [hrAddr, toNat_add_ofNat _ _ (by omega)]
    omega
  have hrcAddr : ∀ i, rcWordAddr r + BitVec.ofNat 64 i =
      (Kraken.label! rcLabel).toBitVec + BitVec.ofNat 64 (8 * (r - 1) + i) := fun i ↦ by
    rw [hrAddr, addr_add]
  have hr14 : reg m .r14 = BitVec.ofNat 64 r := by rw [← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hio : FcIotaOk s4.data st r 0 C := by
    refine ⟨by decide, hr1, hr24, hm4.regs .rax _ eax, hm4.regs .rcx _ ecx, ?_, hm4.regs .rbx _ ebx,
      ?_, fun t ht ↦ ?_, hrNw, fun i hi ↦ hk4 _ (hstM i hi), hstNw,
      apart_symm (apart_of_not_inRange (by decide) (by decide) hrNw hstNw fun i hi h ↦
        hrnot (8 * (r - 1) + i) (by rw [hrcl]; omega) (by rwa [hrcAddr] at h)), fun j hj ↦ ?_⟩
    · rw [hkE .r14 (by simp [fcEntryKept]), hchiK .r14 (by simp [fcChiRegs]) (by decide),
        hkeep1 .r14 (by simp), hr14]
    · rw [hkE .r11 (by simp [fcEntryKept]), hchiK .r11 (by simp [fcChiRegs]) (by decide)]
      exact hm1.regs .r11 _ p11
    · have hi : 8 * (r - 1) + t < rcBytes.length := by rw [hrcl]; omega
      rw [hrcAddr, hS4 _ (hrnot _ hi), hrby _ hi]
      exact congrArg some (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
        (rcBytes_word (by omega) ht)))
    · have e : iotaPart r 0 C j = chiWord U j := by
        simp only [iotaPart, Nat.not_lt_zero, false_and, ↓reduceIte]
        exact chi_chiWord _ _ hj
      rw [e]
      exact (hchi3.done j hj).congr fun t _ ↦ hsame4 _
  obtain ⟨d4, pc4⟩ := s4
  simp only [Stop.Ok] at hpc4
  subst hpc4
  refine (toRun (fc_iota_loop hp 64 (a := 0) (by omega) hio hist fun i hi ↦ hacc.rc _ (by
    rw [hrcAddr]; exact ProverAsm.Runtime.inRange_ofNat (by rw [hrcl]; omega) (by rw [hrcl]; decide)))).monoR fun s5 ⟨hpc5, hio5, hf5⟩ ↦
    .inl ⟨hpc5, ?_⟩
  have hkeep5 : ∀ r, r ∉ fcIotaRegs → r ∈ fcEntryKept → r ∉ fcChiRegs → r ≠ .rbx →
      reg s5.data r = reg d1 r := fun r h1 h2 h3 h4 ↦
    ((hf5.2.1 r h1).trans (hkE r h2)).trans (hchiK r h3 h4)
  have hsp4 : rspOf d4 = f := by
    rw [rspOf, hm4.regs _ _ esp]
    show f + BitVec.ofInt 64 0 = f
    simp
  have hsp5 : rspOf s5.data = f := (hf5.2.1 .rsp (by simp [fcIotaRegs])).trans hsp4
  simp only [FcChiPost]
  rw [hst, hu, hr]
  refine ⟨by rw [hsp5, hf], ?_, ?_, hio5.rbx, ⟨?_, ?_, ?_⟩, ?_, fun j hj ↦ wordAt_of_wordBytes ?_,
    fun p hp' ↦ (hf5.1 p hp').trans (hS4 p hp'), fun p hp' ↦ hf5.2.2.1 _ (hk4 p hp')⟩
  · rw [hkeep5 .rbp (by simp [fcIotaRegs]) (by simp [fcEntryKept]) (by simp [fcChiRegs]) (by decide)]
    exact hkeep1 .rbp (by simp)
  · rw [hio5.r14, hr14]
  · rw [hkeep5 .r15 (by simp [fcIotaRegs]) (by simp [fcEntryKept]) (by simp [fcChiRegs]) (by decide),
      h15, hsp5]
    rfl
  · rw [hkeep5 .r12 (by simp [fcIotaRegs]) (by simp [fcEntryKept]) (by simp [fcChiRegs]) (by decide),
      h12, hsp5]
    rfl
  · rw [hkeep5 .r13 (by simp [fcIotaRegs]) (by simp [fcEntryKept]) (by simp [fcChiRegs]) (by decide),
      h13, hsp5]
    rfl
  · rw [hf5.2.2.2]
    exact hm4.df.trans (hf13.2.2.2.trans hdf1)
  · rw [← iotaPart_64]
    exact hio5.words j hj

end

end

end ProverAsm.Witness.X64.Tramp.Fc
