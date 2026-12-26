module

public import ProverX64V3Clmul.Hints.Dlog.Ends
public import ProverX64V3Clmul.Hints.Find.Spec
public import ProverX64V3Clmul.Hints.IndexNew

/-!
# `bounded_dlog`'s entry and the table's initialization

`to_b1`: from the entry with `DlogPre`, `b0` pushes five registers and reads `TABLE`'s `Once` word.
Complete (`0`, the table built), on to `b1`; else `b18` calls `OnceLock::initialize`
(`TableInitSpec`), which builds it, and `b19` restores the arguments, on to `b1`. Either way at `b1`
(`Mid`): the table built at `h`, the run's effect from the entry a `Frame` on its stack and the
table's memory, the pushes in place, the lookup's bytes kept, `out` off the table.
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Hints.FindProof (run_block load_eq_wordOf tableMem_off_stack not_both
  add_sub_toNat)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **At `b1`**, from the entry `m0` with `S` bytes of stack: the arguments in place, the table
built at `h`, the run's effect a `Frame` on the stack and the table's memory, the pushes, the
lookup's bytes, and `out` off the table. -/
structure Mid [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ σ1 : RtState) (tb : Option GPowHdr)
    (h : GPowHdr) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b1Offset)
  rsp : reg st.data .rsp = rspOf m0 - 40#64
  rdi : reg st.data .rdi = reg m0 .rdi
  rsi : reg st.data .rsi = reg m0 .rsi
  rdx : reg st.data .rdx = reg m0 .rdx
  r13 : reg st.data .r13 = reg m0 .r13
  df : st.data.df = false
  frame : Frame rt σ σ1 (scratch m0 S) (TableMem (some h)) m0 st.data
  tab : DlogTableAt σ1 st.data.dmem (some h)
  step : TableStep tb (some h)
  swap : LiveSwap σ σ1 [] (tableNew tb (some h))
  handed : HandedAll S σ σ1 m0 st.data (tableNew tb (some h))
  pushed : DPushed m0 st.data.dmem
  lookup : BytesAt st.data.dmem (addrOf lookupL) Field.Inv.spillBytes
  outOff : ∀ p, InRange (reg m0 .rdi) 32 p → ¬ TableMem (some h) p
  hole : HoleKept m0 st.data

end

public section

/-- The table's new blocks: none of their bytes was mapped and not the runtime's at the entry. -/
theorem not_tableNew {S : Nat} {σ σ1 : RtState} {m0 m : MachineData} {h : GPowHdr}
    (hh : HandedAll S σ σ1 m0 m (tableNew none (some h))) {p : BitVec 64} (hown : ¬ σ.own p)
    (hmap : (m0.dmem.get? p).isSome = true) : ¬ InRegions (h.blocks babyTable) p := by
  rintro ⟨b, hb, hin⟩
  obtain ⟨-, -, hall⟩ := hh b hb
  have := (hall _ hin).1
  rw [add_sub_toNat] at this
  rcases this with h' | h' | h'
  · exact hown h'
  · exact not_isNone_of_isSome hmap h'
  · exact h'

/-- `HandedAll` at a later state that keeps the mapped bytes. -/
theorem HandedAll.kept {S : Nat} {σ σ' : RtState} {m m1 m2 : MachineData} {bs : List Region}
    (h : HandedAll S σ σ' m m1 bs) (hk : Kept m1.dmem m2.dmem) : HandedAll S σ σ' m m2 bs :=
  fun b hb ↦ ⟨fun i hi ↦ hk _ ((h b hb).1 i hi), (h b hb).2.1, (h b hb).2.2⟩

variable [Host] {k : Nat}

/-- **From the entry to `b1`**, through `OnceLock::initialize` when the table is not built. -/
theorem to_b1 (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Sd : Nat}
    (hinit : TableInitSpec rt Sd) {σ : RtState} {tb : Option GPowHdr} {m0 : MachineData}
    {R : MachineState → Prop} (hpre : DlogPre rt (Sd + initFrame) σ tb m0)
    (hstop : ∀ st, AtAllocFailure st → R st)
    (cont : ∀ st σ1 h, Mid k rt (Sd + initFrame + dlogFrame) σ σ1 tb h m0 st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Kraken.label! boundedDlogLabel⟩ := by
  obtain ⟨hrt, hdf, h16, hcs, ⟨-, homap, hdis, hnown, -⟩, hofft, htab, htoff, hvt, hvoff, hct,
    htboff⟩ := hpre
  set S := Sd + initFrame + dlogFrame with hSdef
  have hS : S = Sd + 96 := rfl
  obtain ⟨⟨hT, htop, hmap⟩, -, -, hsown0, -, -⟩ := id hrt
  set E := rspOf m0 with hE
  set r0 := E.toNat with hr0
  have hr0' : (rspOf m0).toNat = r0 := rfl
  have hif : initFrame = 48 := rfl
  have hdlf : dlogFrame = 48 := rfl
  set out := reg m0 .rdi with hout
  have hstkN : (E - BitVec.ofNat 64 S).toNat = r0 - S := KeccakGkr.toNat_sub_of_le hT
  have h48 : (stackBelow m0 48).toNat = r0 - 48 :=
    KeccakGkr.toNat_sub_of_le (r := E) (S := 48) (by rw [← hr0]; omega)
  have h40 : (E - 40#64).toNat = r0 - 40 := KeccakGkr.toNat_sub_of_le (S := 40) (by omega)
  have hsr : ∀ p, scratchRet m0 S p ↔ r0 - S ≤ p.toNat ∧ p.toNat < r0 + 8 :=
    fun p ↦ scratchRet_iff hT htop
  have hsc : ∀ p, scratch m0 S p ↔ r0 - S ≤ p.toNat ∧ p.toNat < r0 := fun p ↦ scratch_iff hT
  have hsmap : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    have := hmap (p.toNat - (r0 - S)) (by rw [hsr] at hp; omega)
    rwa [show E - BitVec.ofNat 64 S + BitVec.ofNat 64 (p.toNat - (r0 - S)) = p from
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [hstkN]; rw [hsr] at hp; omega), hstkN]
        rw [hsr] at hp; omega)] at this
  have hfrmap0 : Mapped m0.dmem (stackBelow m0 48) 56 := fun i hi ↦ hsmap _ (by
    rw [hsr, toNat_add_of_lt (by rw [h48]; omega), h48]; omega)
  have hfrnw : NoWrap (stackBelow m0 48) 56 := by unfold NoWrap; rw [h48]; omega
  -- `out`: off the stack.
  have honw : NoWrap out 32 := hdis.1 (out, 32) (by simp)
  have hoS : ∀ p, InRange out 32 p → ¬ scratchRet m0 S p := fun p hp hs ↦ by
    have hap := List.rel_of_pairwise_cons hdis.2 (List.mem_singleton_self (out, 32))
    unfold Apart stackRegion at hap
    rw [hstkN] at hap
    unfold NoWrap at honw
    rw [inRange_num rfl honw] at hp
    rw [hsr] at hs
    simp only at hap
    omega
  -- `TABLE`, the constants and the vtable's word: off the stack.
  set T := addrOf tableLabel with hTdef
  have hTN : (addrOf tableLabel).toNat = T.toNat := rfl
  have hTo : ∀ p, TableMem tb p → ¬ scratchRet m0 S p := tableMem_off_stack hrt.1 htab htoff htboff
  have hcS : ∀ p, ConstByte p → ¬ scratchRet m0 S p := by
    obtain ⟨hl, -, hfa⟩ := hcs
    rintro p (⟨l, hlm, hin⟩ | hin) hs <;> rw [hsr] at hs
    · obtain ⟨-, -, hnw, hap, -⟩ := hl l hlm
      unfold Apart at hap; unfold NoWrap at hnw
      rw [hstkN] at hap
      rw [inRange_num rfl hnw] at hin
      omega
    · obtain ⟨hnw, hap, -⟩ := hfa
      unfold Apart at hap; unfold NoWrap at hnw
      rw [hstkN] at hap
      rw [inRange_num rfl hnw] at hin
      omega
  have hvS : ∀ p, InRange (addrOf vtableLabel + 32#64) 8 p → ¬ scratchRet m0 S p := fun p hp hs ↦ by
    obtain ⟨hnw, hap, -⟩ := hvoff
    unfold Apart at hap; unfold NoWrap at hnw
    rw [hstkN] at hap
    rw [inRange_num rfl hnw] at hp
    rw [hsr] at hs
    omega
  -- The lookup's bytes, its 16 bytes mapped and not the runtime's.
  have hlkm : lookupL ∈ lookupLabels := by simp [lookupLabels, lookupL]
  obtain ⟨hlk0, -, hlkA⟩ := hcs.1 lookupL hlkm
  have hlkC : ∀ i < 16, ConstByte (addrOf lookupL + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl ⟨lookupL, hlkm, inRange_off0 hi⟩
  -- `b0`.
  set env0 := frameEnv m0 m0 48 [(T, tableBytes)] with henv0
  obtain ⟨hTmap, hTnw, -, -, htw⟩ := id htab
  have hwf0 : env0.WF := by
    refine Env.wf_of ⟨⟨hfrmap0, hfrnw⟩, ⟨hTmap, hTnw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    have hap : Apart T tableBytes (E - BitVec.ofNat 64 S) (S + 8) := htoff
    unfold Apart at hap ⊢
    rw [hstkN] at hap
    show (stackBelow m0 48).toNat + (48 + 8) ≤ T.toNat ∨ T.toNat + tableBytes ≤ (stackBelow m0 48).toNat
    rw [h48]
    omega
  have hm0 : Match env0 entryS m0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf m0 = stackBelow m0 48 + BitVec.ofInt 64 48
    rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, stackBelow, BitVec.sub_add_cancel]
  have hentry : Kraken.label! boundedDlogLabel = Host.addrOf (k + b0Offset) := by
    rw [show boundedDlogLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  rw [hentry]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 pE.out st.data ∧
      PcOk env0 pE.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 pE.run hwf0
    (fun _ h ↦ by rw [pE_exit] at h; cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  obtain ⟨hrsp1, hkeep1⟩ := pE_regs
  rw [pE_exit] at hpc1
  have hb0 : env0.regions[0]? = some (stackBelow m0 48, 56) := rfl
  have hk01 : Kept m0.dmem st1.data.dmem := hm1.kept hwf0
  have hs01 : SameOutside m0.dmem st1.data.dmem (InRange (E - 40#64) 40) := by
    intro q hq
    refine hm1.get?_mem0 hwf0 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [pE_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 48 := by
      rcases hw' with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hwr.1, hb0] at hbs
    cases hbs
    rw [inRange_num h40 (by omega)]
    rw [h48] at h1 h2
    omega
  have hW01 : ∀ p, InRange (E - 40#64) 40 p → scratchRet m0 S p := fun p hp ↦ by
    rw [inRange_num h40 (by omega)] at hp; rw [hsr]; omega
  have hpush : ∀ o (v : Reg64), o + 8 ≤ 56 →
      (∀ i < 8, findWrite 0 (o + i) pE.out.mem = some (.reg v, i)) →
      WordAt st1.data.dmem (stackBelow m0 48 + BitVec.ofNat 64 o) 8 (reg m0 v).toNat :=
    fun o v ho hw ↦ wordAt_of_byteOf (hm1.bytesAt_write hb0 ho hw)
  have hpu1 : DPushed m0 st1.data.dmem :=
    ⟨hpush 8 .rbx (by decide) (by rw [pE_mem]; decide),
      hpush 16 .r12 (by decide) (by rw [pE_mem]; decide),
      hpush 24 .r14 (by decide) (by rw [pE_mem]; decide),
      hpush 32 .r15 (by decide) (by rw [pE_mem]; decide),
      hpush 40 .rbp (by decide) (by rw [pE_mem]; decide),
      fun j hj ↦ hs01 _ fun hin ↦ by
        rw [inRange_num h40 (by omega), toNat_add_of_lt (by omega)] at hin
        omega⟩
  have r1 : ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .rdi, .r13], reg st1.data r = reg m0 r :=
    fun r hr ↦ hm1.regs r _ (hkeep1 r hr)
  have e_rsp1 : reg st1.data .rsp = E - 40#64 := by
    rw [show reg st1.data .rsp = st1.data.regs.get64 .rsp from rfl, hm1.regs _ _ hrsp1]
    show stackBelow m0 48 + BitVec.ofInt 64 8 = E - 40#64
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, stackBelow]
    bv_omega
  have hF01 : Frame rt σ σ (InRange (E - 40#64) 40) (fun _ ↦ False) m0 st1.data :=
    Frame.of_writes hrt hk01 hs01 hW01
  -- The `Once` word decides.
  have hword : ∀ w, WordAt m0.dmem (T + BitVec.ofNat 64 onceOff) 4 w →
      env0.load 1 656 4 = BitVec.ofNat 64 w := fun w hw ↦ by
    rw [load_eq_wordOf]
    exact congrArg _ hw.2
  cases tb with
  | some h =>
    obtain ⟨hw0, -⟩ := htw
    have hc : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 1 656 4) (.load 1 656 4)) (.lit 0))).eval
        env0 = false := by
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hword 0 hw0]
      decide
    simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hpcb1 : st1.pc = Host.addrOf (k + b1Offset) := by rw [hpc1, Nat.add_assoc, b0_next]
    -- The table's memory: off the stack.
    have hTS : ∀ p, TableMem (some h) p → ¬ InRange (E - 40#64) 40 p := fun p hp hin ↦
      hTo p hp (hW01 p hin)
    refine cont st1 σ h ⟨hpcb1, e_rsp1, r1 .rdi (by simp), r1 .rsi (by simp), r1 .rdx (by simp),
      r1 .r13 (by simp), hdf1.trans hdf, hF01.mono (fun p hp ↦ ?_) fun _ h ↦ h.elim,
      DlogTableAt.of_agree htab hk01 fun p hp ↦ hs01 p (hTS p hp), fun _ ↦ rfl,
      fun b ↦ by simp [tableNew], fun b hb ↦ by simp [tableNew] at hb, hpu1,
      BytesAt.of_agree hlk0 fun i hi ↦ hs01 _ fun hin ↦ hcS _ (hlkC i (by
        simpa [Field.Inv.spillBytes] using hi)) (hW01 _ hin), ?_, holeKept_of_writes hrt hs01 hW01⟩
    · rw [inRange_num h40 (by omega)] at hp; rw [hsc]; omega
    · intro p hp ht
      obtain ⟨hTap, hbap⟩ := hofft (out, 32) (List.mem_singleton_self _)
      rcases ht with ht | ⟨g, hg, hb⟩
      · exact not_both hTap honw hTnw hp ht
      · have e := Option.some.inj hg
        subst e
        obtain ⟨b, hbm, hbin⟩ := hb
        obtain ⟨-, -, -, -, -, hbuilt⟩ := htab
        exact not_both (hbap h rfl b hbm) honw (hbuilt.2.2.1 b hbm).2.2 hp hbin
  | none =>
    have hc : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 1 656 4) (.load 1 656 4)) (.lit 0))).eval
        env0 = true := by
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hword 3 htw]
      decide
    simp only [PcOk, hc, ↓reduceIte] at hpc1
    have hpc18 : st1.pc = Host.addrOf (k + b18Offset) := by
      rw [hpc1, hp.label label_1_at, label_1_eq]
    -- `b18`: the arguments saved, the call.
    set ret18 := (Host.addrOf (k + b18Offset + b18.length)).toBitVec with hret18
    set env18 := Env.ofMachine st1.data [(stackBelow m0 48, 56)] (fun _ ↦ 0) ret18 with henv18
    have hwf18 : env18.WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hk01 _ (hfrmap0 i hi), hfrnw⟩, trivial⟩
        (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    have hm18 : Match env18 stkS st1.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show reg st1.data .rsp = stackBelow m0 48 + BitVec.ofInt 64 8
      rw [e_rsp1, show BitVec.ofInt 64 8 = 8#64 from rfl, stackBelow]
      bv_omega
    refine run_block hdk (b18_in_code.trans hp.1 (List.cons_ne_nil _ _)) p18.run hwf18
      (fun _ _ ↦ rfl) hpc18 hm18 fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [p18_exit] at hpc2
    obtain ⟨hpc2, hret2⟩ := hpc2
    obtain ⟨hrsp2, hrbx2, hr142, hr152, hr132⟩ := p18_regs
    have e_rsp2 : rspOf st2.data = E - BitVec.ofNat 64 48 := by
      rw [show rspOf st2.data = st2.data.regs.get64 .rsp from rfl, hm2.regs _ _ hrsp2]
      show stackBelow m0 48 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    have hrsp2N : (rspOf st2.data).toNat = r0 - 48 := by rw [e_rsp2]; exact h48
    have hk12 : Kept st1.data.dmem st2.data.dmem := hm2.kept hwf18
    have hs12 : SameOutside st1.data.dmem st2.data.dmem (InRange (stackBelow m0 48) 8) := by
      intro q hq
      refine hm2.get?_mem0 hwf18 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
      rw [p18_mem, List.mem_singleton] at hw'
      subst hw'
      cases hbs
      rw [inRange_num h48 (by omega)]
      rw [h48] at h1 h2
      simp only at h1 h2
      omega
    have hk02 : Kept m0.dmem st2.data.dmem := fun p hp ↦ hk12 p (hk01 p hp)
    have hs02 : SameOutside m0.dmem st2.data.dmem (InRange (E - BitVec.ofNat 64 48) 48) := by
      intro q hq
      rw [inRange_num (show (E - BitVec.ofNat 64 48).toNat = r0 - 48 from h48) (by omega)] at hq
      refine (hs12 q fun h ↦ hq ?_).trans (hs01 q fun h ↦ hq ?_)
      · rw [inRange_num h48 (by omega)] at h; omega
      · rw [inRange_num h40 (by omega)] at h; omega
    have hW02 : ∀ p, InRange (E - BitVec.ofNat 64 48) 48 p → scratchRet m0 S p := fun p hp ↦ by
      rw [inRange_num (show (E - BitVec.ofNat 64 48).toNat = r0 - 48 from h48) (by omega)] at hp
      rw [hsr]; omega
    have hag02 : ∀ p, ¬ scratchRet m0 S p → st2.data.dmem.get? p = m0.dmem.get? p :=
      fun p hp ↦ hs02 p fun h ↦ hp (hW02 p h)
    -- `OnceLock::initialize`'s precondition.
    have hstk2N : (rspOf st2.data - BitVec.ofNat 64 (Sd + initFrame)).toNat = r0 - S := by
      rw [KeccakGkr.toNat_sub_of_le (by rw [hrsp2N]; omega), hrsp2N]; omega
    have hpre2 : RtPre rt (Sd + initFrame) σ st2.data ∧ st2.data.df = false ∧
        (rspOf st2.data).toNat % 16 = 8 ∧ HintsConsts σ st2.data (Sd + initFrame) ∧
        DlogTableAt σ st2.data.dmem none ∧ TableOffStack st2.data (Sd + initFrame) ∧
        VtableAt st2.data.dmem ∧ VtableOffStack σ st2.data (Sd + initFrame) ∧ ConstsOffTable := by
      refine ⟨RtPre.of_push (j := 48) hrt e_rsp2 hk02 hs02, by rw [hdf2, hdf1, hdf],
        by rw [hrsp2N]; omega,
        HintsConsts.of_agree hcs hk02 (fun p hp ↦ hag02 p (hcS p hp)) hT
          (by rw [hrsp2N]; omega) (by rw [hrsp2N]; omega) (by rw [hrsp2N]; omega),
        DlogTableAt.of_agree htab hk02 fun p hp ↦ hag02 p (hTo p hp), ?_,
        ⟨hvt.1.of_agree fun i hi ↦ hag02 _ (hvS _ (inRange_off0 hi)), hvt.2⟩,
        ConstArea.of_stack hvoff hT (by rw [hrsp2N]; omega) (by rw [hrsp2N]; omega)
          (by rw [hrsp2N]; omega), hct⟩
      have hap : Apart T tableBytes (E - BitVec.ofNat 64 S) (S + 8) := htoff
      show Apart _ _ _ _
      unfold Apart at hap ⊢; rw [hstkN] at hap; rw [hstk2N]; omega
    have hlab : Kraken.label! initL = Kraken.label! tableInitLabel := rfl
    rw [hlab] at hpc2
    refine Init.eventually_at hpc2 (Eventually.bind (hinit σ none st2.data hpre2) fun st3 h3 ↦ ?_)
    rcases h3 with ⟨hpc3, hrsp3, hdf3, σ1, h, hrp, htab3, hstep3, hswap3, hhand3, hhk23⟩ | hstop3
    swap
    · exact .done _ (hstop _ hstop3)
    have hsv23 := hrp.1
    have hF23 := Frame.of_post hrp
    -- The new blocks: none of them on the entry's stack, nor at a mapped byte not the runtime's.
    have hhand03 : HandedAll S σ σ1 m0 st3.data (tableNew none (some h)) := by
      intro b hb
      obtain ⟨hmapb, hnw, hall⟩ := hhand3 b hb
      refine ⟨hmapb, hnw, fun i hi ↦ ?_⟩
      obtain ⟨h1, h2, -⟩ := hall i hi
      have h1' : σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone = true := by
        rcases h1 with h | h | h
        · exact .inl h
        · exact .inr (isNone_of_kept hk02 h)
        · exact h.elim
      refine ⟨h1'.elim .inl fun h ↦ .inr (.inl h), h2, fun hs ↦ ?_⟩
      rcases h1' with h | h
      · exact hsown0 _ hs h
      · exact not_isNone_of_isSome (hsmap _ hs) h
    have hnew : ∀ p, ¬ σ.own p → (m0.dmem.get? p).isSome = true → ¬ InRegions (h.blocks babyTable) p :=
      fun p ho hm ↦ not_tableNew hhand03 ho hm
    have hgS : ∀ p, scratchRet m0 S p → ¬ TableMem (some h) p := by
      rintro p hs (ht | ⟨g, hg, ht⟩)
      · exact hTo p (.inl ht) hs
      · cases hg
        exact hnew p (hsown0 p hs) (hsmap p hs) ht
    -- `b19`: the arguments back, on to `b1`.
    have hrsp3' : rspOf st3.data = E - 40#64 := by
      rw [hrsp3, e_rsp2]; bv_omega
    have hk23 : Kept st2.data.dmem st3.data.dmem := hsv23.2
    have hk03 : Kept m0.dmem st3.data.dmem := fun p hp ↦ hk23 p (hk02 p hp)
    -- The frame's bytes from `E - 40`: not written by the call.
    have hag3 : ∀ p, r0 - 40 ≤ p.toNat → p.toNat < r0 + 8 →
        st3.data.dmem.get? p = st2.data.dmem.get? p := fun p h1 h2 ↦ by
      have hs : scratchRet m0 S p := by rw [hsr]; omega
      refine hrp.2.2.2.1 p fun h ↦ ?_
      rcases h with h | h | h | h
      · exact hsown0 p hs h
      · rw [scratch_iff (by rw [hrsp2N]; omega), hrsp2N] at h; omega
      · exact hgS p hs h
      · exact not_isNone_of_isSome (hk02 p (hsmap p hs)) h
    have hpc19 : st3.pc = Host.addrOf (k + b19Offset) := by
      rw [hpc3, hret2, Nat.add_assoc, b18_next]
    set env19 := Env.ofMachine st3.data [(stackBelow m0 48, 56)] with henv19
    have hwf19 : env19.WF :=
      Env.wf_of ⟨⟨fun i hi ↦ hk03 _ (hfrmap0 i hi), hfrnw⟩, trivial⟩
        (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    have hm19 : Match env19 stkS st3.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show rspOf st3.data = stackBelow m0 48 + BitVec.ofInt 64 8
      rw [hrsp3', show BitVec.ofInt 64 8 = 8#64 from rfl, stackBelow]
      bv_omega
    refine run_block hdk (b19_in_code.trans hp.1 (List.cons_ne_nil _ _)) p19.run hwf19
      (fun _ h ↦ by rw [p19_exit] at h; cases h) hpc19 hm19 fun st4 hm4 hpc4 hdf4 ↦ ?_
    rw [p19_exit] at hpc4
    simp only [PcOk] at hpc4
    obtain ⟨hrsp4, hrdi4, hrdx4, hrsi4, hr134⟩ := p19_regs
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf19 p19_mem
    have r2 : ∀ r v, p18.out.reg r = some v → reg st2.data r = v.eval env18 :=
      fun r v hv ↦ hm2.regs r v hv
    have hsv : ∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r := fun r hr ↦ hsv23.1 r hr
    -- The run's effect from the entry.
    have hF02 : Frame rt σ σ (InRange (E - BitVec.ofNat 64 48) 48) (fun _ ↦ False) m0 st2.data :=
      Frame.of_writes hrt hk02 hs02 hW02
    have hF : Frame rt σ σ1 (scratch m0 S) (TableMem (some h)) m0 st4.data := by
      refine ((hF02.trans hF23).mono (fun p hp ↦ ?_) fun p hp ↦ ?_).congr hd4
      · rcases hp with hp | hp
        · rw [inRange_num (show (E - BitVec.ofNat 64 48).toNat = r0 - 48 from h48) (by omega)] at hp
          rw [hsc]; omega
        · rw [scratch_iff (by rw [hrsp2N]; omega), hrsp2N] at hp; rw [hsc]; omega
      · rcases hp with hp | hp
        · exact hp.elim
        · exact hp
    have hpu4 : DPushed m0 st4.data.dmem := by
      have hag : ∀ p, r0 - 40 ≤ p.toNat → p.toNat < r0 + 8 → st4.data.dmem.get? p = st1.data.dmem.get? p :=
        fun p h1 h2 ↦ by
          rw [hd4, hag3 p h1 h2]
          exact hs12 p fun h ↦ by rw [inRange_num h48 (by omega)] at h; omega
      have hw : ∀ o v, 8 ≤ o → o + 8 ≤ 48 →
          WordAt st1.data.dmem (stackBelow m0 48 + BitVec.ofNat 64 o) 8 v →
          WordAt st4.data.dmem (stackBelow m0 48 + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦
        hw.of_agree fun i hi ↦ hag _
          (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h48]; omega), h48]; omega),
            toNat_add_of_lt (by rw [h48]; omega), h48]; omega)
          (by rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h48]; omega), h48]; omega),
            toNat_add_of_lt (by rw [h48]; omega), h48]; omega)
      exact ⟨hw 8 _ (by decide) (by decide) hpu1.rbx, hw 16 _ (by decide) (by decide) hpu1.r12,
        hw 24 _ (by decide) (by decide) hpu1.r14, hw 32 _ (by decide) (by decide) hpu1.r15,
        hw 40 _ (by decide) (by decide) hpu1.rbp, fun j hj ↦ by
          rw [hag _ (by rw [toNat_add_of_lt (by omega)]; omega)
            (by rw [toNat_add_of_lt (by omega)]; omega)]
          exact hpu1.ret j hj⟩
    -- The lookup's bytes and `out`: not the table's.
    have hlkT : ∀ i < 16, ¬ TableMem (some h) (addrOf lookupL + BitVec.ofNat 64 i) := by
      intro i hi ht
      obtain ⟨hnw, -, hown⟩ := hlkA
      rcases ht with ht | ⟨g, hg, ht⟩
      · exact not_both (hct.1 lookupL hlkm) hnw hTnw (inRange_off0 hi) ht
      · cases hg
        exact hnew _ (hown i hi) (by rw [hlk0 i (by simp [Field.Inv.spillBytes]; omega)]; rfl) ht
    refine cont st4 σ1 h ⟨by rw [hpc4, hp.label label_2_at, label_2_eq], ?_, ?_, ?_, ?_, ?_,
      hdf4.trans hdf3, hF, hd4 ▸ htab3, fun h ↦ by simp at h, hswap3, HandedAll.kept hhand03 (by rw [hd4]; exact fun _ h ↦ h),
      hpu4, fun i hi ↦ ?_, ?_, fun p hp hn ↦ by
        rw [hd4]; exact ((holeKept_of_writes hrt hs02 hW02).trans hhk23) p hp hn⟩
    · show st4.data.regs.get64 .rsp = _
      rw [hm4.regs _ _ hrsp4]
      show stackBelow m0 48 + BitVec.ofInt 64 8 = E - 40#64
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl, stackBelow]
      bv_omega
    · show st4.data.regs.get64 .rdi = _
      rw [hm4.regs _ _ hrdi4]
      exact (hsv .rbx rfl).trans ((r2 _ _ hrbx2).trans (r1 .rdi (by simp)))
    · show st4.data.regs.get64 .rsi = _
      rw [hm4.regs _ _ hrsi4]
      exact (hsv .r15 rfl).trans ((r2 _ _ hr152).trans (r1 .rsi (by simp)))
    · show st4.data.regs.get64 .rdx = _
      rw [hm4.regs _ _ hrdx4]
      exact (hsv .r14 rfl).trans ((r2 _ _ hr142).trans (r1 .rdx (by simp)))
    · show st4.data.regs.get64 .r13 = _
      rw [hm4.regs _ _ hr134]
      exact (hsv .r13 rfl).trans ((r2 _ _ hr132).trans (r1 .r13 (by simp)))
    · have hi' : i < 16 := by simpa [Field.Inv.spillBytes] using hi
      rw [hF.get_eq (hlkA.2.2 i hi') (fun hs ↦ hcS _ (hlkC i hi') (by
          rw [hsc] at hs; rw [hsr]; omega)) (hlkT i hi')
        (by rw [hlk0 i hi]; rfl)]
      exact hlk0 i hi
    · intro p hp ht
      obtain ⟨hTap, -⟩ := hofft (out, 32) (List.mem_singleton_self _)
      rcases ht with ht | ⟨g, hg, ht⟩
      · exact not_both hTap honw hTnw hp ht
      · cases hg
        refine hnew p (hnown p ⟨_, List.mem_singleton_self _, hp⟩) ?_ ht
        have := homap _ hp
        rwa [add_sub_toNat] at this

end

end ProverX64V3Clmul.Hints.DlogProof
