module

public import ProverX64V3Clmul.Execute.SegDrop.Scan

/-!
# `drop_glue::<Segment>` (x86-64): the links' scan's steps

`b10` to `b15`, as `drop_glue::<Mem>`'s (`ExecOnce.MemDrop.Steps`): `Cx.b10`, `Cx.bucket`, `Cx.groups`,
`Cx.head`, and `Cx.scan`, from the head to `b16`.
-/

namespace ProverX64V3Clmul.Execute.SegDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list Cover
  Done)
open ProverX64V3Clmul.Execute.SegmentsSegmentSegment
open ProverX64V3Clmul.Execute.SegWalk (SegHdrs)
open ProverX64V3Clmul.Execute.SegRun (linkBucket seedBlock)
open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits fullBits_lt CtrlAt notGrpS mergeGrpS notGrp_low16
  mergeGrp_low16 iter_ctz ctz32_apply)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (mF mF_ok mF_cover savedAt ME eval_ptr8 got nS NE nS_reg
  gS bucketKey bucketKey_eq bkS bcS
  init_reg' kept_of xor_cond and16_cond ctzShl shl5 sub_sub_ofNat align16 cmp_eq_nat eq_ofNat add_ofNat0
  sub6 cs6 within_self eq0 and_self_eq0 sub1_toNat sub1_eq0 toNat_ofNat_of_wordAt lit_add loc_word lview lb
  tblk shape_of ctrlOff32 block_eq block_zero take_flatMap_prefix take_succ_flatMap It vblock_ne vblock_zero
  addr_add)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.HashTable (RawTable)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {sg : SegHdrs}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState} {lvh : Nat → VecHdr}

section
variable (C : Cx k rt S Sf σ sg m0 mp) (L : LF sg C.a m0.dmem lvh)
include C L

/-- **`b10`**: the bucket's bit cleared, one full bucket fewer: the head with the next bucket, or
`b16` after the last. -/
theorem Cx.b10 {G j0 v b : Nat} {R : MachineState → Prop}
    (T : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh (v + 1)) st)
    (it : It (lview sg.x.links) G j0 v) (hjb : j0 ≤ b) (hb : b < 16)
    (hfirst : ∀ j', j0 ≤ j' → j' < b → (fullBits (lview sg.x.links) G).testBit j' = false)
    (hnth : (lview sg.x.links).fullList[v]? = some (16 * G + b))
    (r12 : st.data.regs.get64 .r12 = sg.x.linkCtrl - BitVec.ofNat 64 (512 * G))
    (r13 : st.data.regs.get64 .r13 = sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1)))
    (r14 : (BinOp.apply .and .W32 (st.data.regs.get64 .r14)
      (BinOp.apply .sub .W32 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1))).toNat % 2 ^ 16 =
        fullBits (lview sg.x.links) G >>> (b + 1) <<< (b + 1))
    (r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 ((lview sg.x.links).fullList.length - v))
    (rbp : st.data.regs.get64 .rbp = (Kraken.label! "free").toBitVec)
    (rbx : st.data.regs.get64 .rbx = C.a)
    (loc : wordOf st.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask)
    (pc : st.pc = Host.addrOf (k + b10Offset))
    (next : ∀ st', Sc C lvh G (b + 1) (v + 1) b11Offset st' → Eventually (step1 Host.exe) R st')
    (done : ∀ st', Dn C st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hlen := C.len_lt L
  have hv := it.more
  obtain ⟨hr14, hr15, hkp⟩ := q10_regs
  refine T.test C.hdk (b10_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q10_exit ▸ q10.run)
    (Env.wf_nil _) (match_nil st.data 0) rfl q10_mem
    ⟨(hkp .rsp (by simp)).trans (nS_reg .rsp).symm, rfl⟩ pc
    fun st' T' hm' hd' hpc' ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .rbp], st'.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of (match_nil st.data 0) hm' (nS_reg r) (hkp r hr)
  have hc : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval (NE st.data) =
      decide ((lview sg.x.links).fullList.length - v = 1) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [r15, sub1_eq0 (by omega) (by omega)]
  have e15 : st'.data.regs.get64 .r15 = BitVec.ofNat 64 ((lview sg.x.links).fullList.length - (v + 1)) := by
    rw [hm'.regs _ _ hr15]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
    rw [r15]
    apply BitVec.eq_of_toNat_eq
    rw [sub1_toNat (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hloc : wordOf st'.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask := by
    rw [hd']; exact loc
  rw [hc] at hpc'
  by_cases hl : (lview sg.x.links).fullList.length - v = 1
  · simp only [hl, decide_true, ↓reduceIte, C.hp.label label_14_at, label_14_eq] at hpc'
    rw [lvDone_all L (show (lview sg.x.links).fullList.length ≤ v + 1 by omega)] at T'
    exact done st' ⟨T', (kp .rbx (by simp)).trans rbx, hloc, hpc'⟩
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b10_next] at hpc'
    refine next st' ⟨T', it.after hjb hb hfirst hnth (by omega), (kp .r12 (by simp)).trans r12,
      (kp .r13 (by simp)).trans r13, ?_, e15, (kp .rbp (by simp)).trans rbp,
      (kp .rbx (by simp)).trans rbx, hloc, hpc'⟩
    rw [hm'.regs _ _ hr14]
    exact r14

/-- **A full bucket** (`b13`): its `Vec`'s buffer freed if its capacity is not `0` (`b14`, `b15`),
then `b10`. -/
theorem Cx.bucket (h0 : sg.x.links.mask ≠ 0) {G j0 v : Nat} {R : MachineState → Prop}
    (B : Sc C lvh G j0 v b13Offset st) (hnz : (st.data.regs.get64 .r14).toNat % 2 ^ 16 ≠ 0)
    (next : ∀ j st', Sc C lvh G j (v + 1) b11Offset st' → Eventually (step1 Host.exe) R st')
    (done : ∀ st', Dn C st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hjb, hb16, hbit, hfirst, hblsr⟩ := iter_ctz B.r14 hnz
  generalize hbdef : ((st.data.regs.get64 .r14).setWidth 32).ctz.toNat = b at hjb hb16 hbit hfirst hblsr
  obtain ⟨hnth, hil, hif⟩ := B.it.cur hjb hb16 hbit hfirst
  have hmem := (C.tb L h0).1
  obtain ⟨ht, hw⟩ := C.bkt_within L h0 hil
  have area := C.V.area_blk (B.T.kept C.P) hmem hw (by decide)
  have hwf : (Env.ofMachine st.data [(linkBucket sg.x.linkCtrl (16 * G + b) + 8#64, 16)] (fun _ ↦ 0) 0).WF :=
    wf_of_list (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact area.1)
      (List.pairwise_singleton _ _)
  have hM : Match (Env.ofMachine st.data [(linkBucket sg.x.linkCtrl (16 * G + b) + 8#64, 16)] (fun _ ↦ 0) 0)
      bkS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
      ⟨C.bucketKey_eval L h0 hb16 hil B.r12 hbdef, trivial⟩
  have hwords := C.vec_words L h0 hil hif B.T
  have hc : (SBool.cmp .eq .W64 (.load 0 0 8) (.lit 0)).eval
      (Env.ofMachine st.data [(linkBucket sg.x.linkCtrl (16 * G + b) + 8#64, 16)] (fun _ ↦ 0) 0) =
      decide ((lvh (16 * G + b)).cap.toNat = 0) := by
    show CmpOp.apply .eq .W64 ((Env.ofMachine st.data [(linkBucket sg.x.linkCtrl (16 * G + b) + 8#64, 16)]
      (fun _ ↦ 0) 0).load 0 0 8) (BitVec.ofNat 64 0) = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show CmpOp.apply .eq .W64 (BitVec.ofNat 64 (wordOf st.data.dmem
      (linkBucket sg.x.linkCtrl (16 * G + b) + 8#64 + BitVec.ofNat 64 0) 8)) (BitVec.ofNat 64 0) = _
    rw [add_ofNat0, hwords.1, BitVec.ofNat_toNat, BitVec.setWidth_eq, eq0]
  have hkp12 : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], bkS.reg r = some (.reg r) :=
    fun r _ ↦ init_reg' [16] [] [] [(bucketKey, 0, 24)] r
  refine B.T.test C.hdk (b13_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q13_exit ▸ q13.run) hwf hM rfl
    q13_mem ⟨(q13_regs.2 .rsp (by simp)).trans (hkp12 .rsp (by simp)).symm, by rw [hkp12 .rsp (by simp)]; rfl⟩
    B.pc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have kp1 : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp],
      st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of hM hm1 (hkp12 r hr) (q13_regs.2 r hr)
  have hloc1 : wordOf st1.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask := by
    rw [hd1]; exact B.loc
  -- From `b10` on, with the bucket's `Vec` given back.
  have to9 : ∀ st9, Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh (v + 1)) st9 →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], st9.data.regs.get64 r = st.data.regs.get64 r) →
      wordOf st9.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask →
      st9.pc = Host.addrOf (k + b10Offset) → Eventually (step1 Host.exe) R st9 :=
    fun st9 T9 k9 l9 p9 ↦ C.b10 L T9 B.it hjb hb16 hfirst hnth
      ((k9 .r12 (by simp)).trans B.r12) ((k9 .r13 (by simp)).trans B.r13)
      (by rw [k9 .r14 (by simp)]; exact hblsr) ((k9 .r15 (by simp)).trans B.r15)
      ((k9 .rbp (by simp)).trans B.rbp) ((k9 .rbx (by simp)).trans B.rbx) l9 p9
      (next (b + 1)) done
  rw [hc] at hpc1
  by_cases hcap : (lvh (16 * G + b)).cap.toNat = 0
  · simp only [hcap, decide_true, ↓reduceIte, C.hp.label label_13_at, label_13_eq] at hpc1
    have hlb : lb lvh (16 * G + b) = [] := by
      simp only [lb, VecHdr.block, show (lvh (16 * G + b)).cap = 0 from BitVec.eq_of_toNat_eq hcap,
        ↓reduceIte]
    have T1' : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh (v + 1)) st1 := by
      rw [lvDone_succ hnth, hlb, List.append_nil]; exact T1
    exact to9 st1 T1' (fun r hr ↦ kp1 r (sub6 hr)) hloc1 hpc1
  simp only [hcap, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b13_next] at hpc1
  -- `b14`: the `Vec`'s buffer freed.
  obtain ⟨bk, hbk⟩ : ∃ bk : Blk, bk = ((lvh (16 * G + b)).ptr, 4 * (lvh (16 * G + b)).cap.toNat) :=
    ⟨_, rfl⟩
  have hlb : lb lvh (16 * G + b) = [bk] := by
    rw [hbk]
    simp only [lb, VecHdr.block, show (lvh (16 * G + b)).cap ≠ 0 from fun h ↦ hcap (by rw [h]; rfl),
      ↓reduceIte]
  have e : (preL sg ++ lvDone sg lvh v) ++ [bk] = preL sg ++ lvDone sg lvh (v + 1) := by
    rw [lvDone_succ hnth, hlb, List.append_assoc]
  have hpfx : (preL sg ++ lvDone sg lvh v) ++ bk :: [] <+: segD sg := by
    have h1 : lvDone sg lvh (v + 1) <+: sg.lv := by rw [L.lv]; exact take_flatMap_prefix _ _ _
    rw [e, segD_links]
    exact ((List.prefix_append_right_inj _).mpr h1).trans (List.prefix_append _ _)
  have area1 := C.V.area_blk (T1.kept C.P) hmem hw (by decide)
  have hwf2 : (ME m0 st1.data [(linkBucket sg.x.linkCtrl (16 * G + b) + 8#64, 16)]
      (Host.addrOf (k + b14Offset + b14.length)).toBitVec).WF :=
    wf_of_list (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact C.frmOk T1
        · rw [List.mem_singleton] at hx; subst hx; exact area1.1)
      (List.pairwise_pair.mpr area1.2)
  have hrax : st1.data.regs.get64 .rax = linkBucket sg.x.linkCtrl (16 * G + b) + 8#64 + BitVec.ofInt 64 24 := by
    rw [hm1.regs _ _ q13_regs.1]
    exact C.bucketKey_eval L h0 hb16 hil B.r12 hbdef
  have hM2 : Match (ME m0 st1.data [(linkBucket sg.x.linkCtrl (16 * G + b) + 8#64, 16)]
      (Host.addrOf (k + b14Offset + b14.length)).toBitVec) bcS st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨T1.rsp.trans (eval_ptr8 _ _ _ _).symm, ((kp1 .rbp (by simp)).trans B.rbp).trans rfl, trivial⟩
      trivial trivial ⟨hrax, trivial⟩
  have hdv : (Sym.load 1 8 8).eval (ME m0 st1.data [(linkBucket sg.x.linkCtrl (16 * G + b) + 8#64, 16)]
      (Host.addrOf (k + b14Offset + b14.length)).toBitVec) = bk.1 := by
    show (ME m0 st1.data _ _).load 1 8 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf st1.data.dmem (linkBucket sg.x.linkCtrl (16 * G + b) + 8#64 + BitVec.ofNat 64 8) 8) = _
    rw [hd1, hwords.2, BitVec.ofNat_toNat, BitVec.setWidth_eq, hbk]
  refine Shim.Drop.Tail.call C.V C.P C.hdk C.hSf C.hfree T1
    (b14_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q14_exit ▸ q14.run) hwf2 rfl hM2 rfl rfl q14_mem
    q14_regs.1 q14_keeps q14_regs.2 hdv hpc1 hpfx fun st3 T3 hpc3 hsv3 hl3 ↦ ?_
  rw [Nat.add_assoc, b14_next] at hpc3
  have hloc3 : wordOf st3.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask := by
    rw [loc_word C.V hl3 (le_refl 8) (by decide)]; exact hloc1
  have kp3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], st3.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ (hsv3.1 r (cs6 hr)).trans (kp1 r (sub6 hr))
  rw [e] at T3
  -- `b15`: on to `b10`.
  refine T3.jump C.hdk (b15_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q15_exit ▸ q15.run)
    (Env.wf_nil _) (match_nil st3.data 0) rfl q15_mem
    ⟨(q15_regs .rsp (by simp)).trans (nS_reg .rsp).symm, rfl⟩ hpc3
    fun st4 T4 hm4 hd4 hpc4 ↦ ?_
  rw [C.hp.label label_13_at, label_13_eq] at hpc4
  exact to9 st4 T4 (fun r hr ↦ (kept_of (match_nil st3.data 0) hm4 (nS_reg r) (q15_regs r (sub6 hr))).trans
    (kp3 r hr)) (by rw [hd4]; exact hloc3) hpc4


/-- **`b12`**: past groups without a full bucket from `j0`, to the next group's first full bucket
(`b13`), by induction on the groups left. -/
theorem Cx.groups (h0 : sg.x.links.mask ≠ 0) {R : MachineState → Prop} {v : Nat}
    (bk : ∀ G' st', Sc C lvh G' 0 v b13Offset st' → (st'.data.regs.get64 .r14).toNat % 2 ^ 16 ≠ 0 →
      Eventually (step1 Host.exe) R st') :
    ∀ fuel G j0 st, sg.x.links.mask + 1 - 16 * G ≤ fuel → Sc C lvh G j0 v b12Offset st →
      fullBits (lview sg.x.links) G >>> j0 <<< j0 = 0 → Eventually (step1 Host.exe) R st := by
  intro fuel
  induction fuel with
  | zero =>
    intro G j0 st hf B _
    have : 16 * G ≤ sg.x.links.mask := B.it.grp
    omega
  | succ fuel ih =>
  intro G j0 st hf B hz
  obtain ⟨hwh0, it'⟩ := B.it.next L.shape hz
  have hwh : 16 * (G + 1) + 16 ≤ sg.x.links.mask + 1 := hwh0
  have hf' : sg.x.links.mask + 1 - 16 * (G + 1) ≤ fuel := by omega
  obtain ⟨ht, hw⟩ := C.grp_within L h0 (G' := G + 1) (by omega)
  have hmem := (C.tb L h0).1
  have area := C.V.area_blk (B.T.kept C.P) hmem hw (by decide)
  have hwf : (Env.ofMachine st.data [(sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1)), 16)] (fun _ ↦ 0) 0).WF :=
    wf_of_list (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact area.1)
      (List.pairwise_singleton _ _)
  have hal : (sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1))).toNat % 16 = 0 := by
    rw [ht]; have := L.align; omega
  have hM : Match (Env.ofMachine st.data [(sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1)), 16)] (fun _ ↦ 0) 0)
      gS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial ⟨align16 hal, trivial⟩
      ⟨B.r13.trans (BitVec.add_zero _).symm, trivial⟩
  have hctrl : CtrlAt (Env.ofMachine st.data [(sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1)), 16)] (fun _ ↦ 0) 0)
      0 (lview sg.x.links) (16 * (G + 1)) :=
    fun j hj ↦ C.grp_bytes L h0 (G' := G + 1) (by omega) B.T hj
  have hlow := mergeGrp_low16 L.shape (G := G + 1) (show 16 * (G + 1) ≤ sg.x.links.mask by omega) hctrl
  have hkg : ∀ r ∈ [Reg64.rsp, .rbx, .r15, .rbp], gS.reg r = some (.reg r) :=
    fun r _ ↦ init_reg' [16] [] [alignFact 0 16] [(.reg .r13, 0, 0)] r
  obtain ⟨h12, h13, h14, hkp⟩ := q12_regs
  refine B.T.test C.hdk (b12_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q12_exit ▸ q12.run) hwf hM rfl
    q12_mem ⟨(hkp .rsp (by simp)).trans (hkg .rsp (by simp)).symm, rfl⟩ B.pc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r15, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of hM hm1 (hkg r hr) (hkp r hr)
  have hc : (SBool.cmp .eq .W16 (.bin .xor .W16 (movmskB 16 [.load 0 0 8, .load 0 8 8])
      (.lit 18446744073709551615)) (.lit 0)).eval
      (Env.ofMachine st.data [(sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1)), 16)] (fun _ ↦ 0) 0) =
      decide (fullBits (lview sg.x.links) (G + 1) = 0) := by
    show CmpOp.apply .eq .W16 (BinOp.apply .xor .W16 ((movmskB 16 [.load 0 0 8, .load 0 8 8]).eval
      (Env.ofMachine st.data [(sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1)), 16)] (fun _ ↦ 0) 0))
      (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 0) = _
    rw [xor_cond]
    exact congrArg (fun z ↦ decide (z = 0)) hlow
  have e14 : (st1.data.regs.get64 .r14).toNat % 2 ^ 16 = fullBits (lview sg.x.links) (G + 1) := by
    rw [hm1.regs _ _ h14]; exact hlow
  have e12 : st1.data.regs.get64 .r12 = sg.x.linkCtrl - BitVec.ofNat 64 (512 * (G + 1)) := by
    rw [hm1.regs _ _ h12]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551104) (st.data.regs.get64 .r12) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (18446744073709551104 : Nat) = 2 ^ 64 - 512 by norm_num, lit_add (by decide) (by decide), B.r12,
      sub_sub_ofNat, show 512 * G + 512 = 512 * (G + 1) by ring]
  have e13 : st1.data.regs.get64 .r13 = sg.x.linkCtrl + BitVec.ofNat 64 (16 * (G + 1 + 1)) := by
    rw [hm1.regs _ _ h13]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r13) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [B.r13, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (G + 1) + 16 = 16 * (G + 1 + 1) by ring]
  have hloc1 : wordOf st1.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask := by
    rw [hd1]; exact B.loc
  have S1 : ∀ o, st1.pc = Host.addrOf (k + o) → Sc C lvh (G + 1) 0 v o st1 := fun o hp ↦
    ⟨T1, it', e12, e13, by rw [e14, Nat.shiftRight_zero, Nat.shiftLeft_zero], (kp .r15 (by simp)).trans B.r15,
      (kp .rbp (by simp)).trans B.rbp, (kp .rbx (by simp)).trans B.rbx, hloc1, hp⟩
  rw [hc] at hpc1
  by_cases hz' : fullBits (lview sg.x.links) (G + 1) = 0
  · simp only [hz', decide_true, ↓reduceIte, C.hp.label label_10_at, label_10_eq] at hpc1
    exact ih (G + 1) 0 st1 hf' (S1 _ hpc1) (by rw [hz']; rfl)
  · simp only [hz', decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b12_next] at hpc1
    exact bk (G + 1) st1 (S1 _ hpc1) (by rw [e14]; exact hz')

/-- **The head** (`b11`): on to the bucket if the group has a full bucket from `j0` left, else past
the groups without one. -/
theorem Cx.head (h0 : sg.x.links.mask ≠ 0) {G j0 v : Nat} {R : MachineState → Prop}
    (B : Sc C lvh G j0 v b11Offset st)
    (bk : ∀ G' j' st', Sc C lvh G' j' v b13Offset st' → (st'.data.regs.get64 .r14).toNat % 2 ^ 16 ≠ 0 →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine B.T.test C.hdk (b11_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q11_exit ▸ q11.run)
    (Env.wf_nil _) (match_nil st.data 0) rfl q11_mem ⟨(q11_regs .rsp (by simp)).trans (nS_reg .rsp).symm, rfl⟩
    B.pc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp],
      st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of (match_nil st.data 0) hm1 (nS_reg r) (q11_regs r hr)
  have S1 : ∀ o, st1.pc = Host.addrOf (k + o) → Sc C lvh G j0 v o st1 := fun o hp ↦
    ⟨T1, B.it, (kp .r12 (by simp)).trans B.r12, (kp .r13 (by simp)).trans B.r13,
      by rw [kp .r14 (by simp)]; exact B.r14, (kp .r15 (by simp)).trans B.r15,
      (kp .rbp (by simp)).trans B.rbp, (kp .rbx (by simp)).trans B.rbx, by rw [hd1]; exact B.loc, hp⟩
  have hc : (SBool.not (.cmp .eq .W16 (.bin .and .W16 (.reg .r14) (.reg .r14)) (.lit 0))).eval (NE st.data) =
      !decide ((st.data.regs.get64 .r14).toNat % 2 ^ 16 = 0) := and16_cond _
  rw [hc] at hpc1
  by_cases hz : (st.data.regs.get64 .r14).toNat % 2 ^ 16 = 0
  · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
      b11_next] at hpc1
    exact C.groups L h0 (fun G' st' B' hnz ↦ bk G' 0 st' B' hnz) _ G j0 st1 le_rfl (S1 _ hpc1)
      (by rw [← B.r14]; exact hz)
  · simp only [hz, decide_false, Bool.not_false, ↓reduceIte, C.hp.label label_11_at, label_11_eq] at hpc1
    exact bk G j0 st1 (S1 _ hpc1) (by rw [kp .r14 (by simp)]; exact hz)

/-- **The scan**, from the head to `b16`, by induction on the full buckets left. -/
theorem Cx.scan (h0 : sg.x.links.mask ≠ 0) {R : MachineState → Prop}
    (done : ∀ st', Dn C st' → Eventually (step1 Host.exe) R st') :
    ∀ fuel v G j0 st, (lview sg.x.links).fullList.length - v = fuel → Sc C lvh G j0 v b11Offset st →
      Eventually (step1 Host.exe) R st := by
  intro fuel
  induction fuel with
  | zero => intro v G j0 st hf B; have := B.it.more; omega
  | succ fuel ih =>
    intro v G j0 st hf B
    exact C.head L h0 B fun G' j' st' B' hnz ↦ C.bucket L h0 B' hnz
      (fun j st'' B'' ↦ ih (v + 1) G' j st'' (by omega) B'') done

end

end

end ProverX64V3Clmul.Execute.SegDrop
