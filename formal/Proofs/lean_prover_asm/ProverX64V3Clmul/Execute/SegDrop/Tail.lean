module

public import ProverX64V3Clmul.Execute.SegDrop.Steps

/-!
# `drop_glue::<Segment>` (x86-64): the `Vec`s' frees and the links' entry and end

- `Cx.vfree`: a test of a `Vec`'s capacity in the segment and a call of `free` on its buffer unless
  it is `0` (`b18` to `b23`);
- `Cx.links`: from `b6`, the links' table: none (the empty table), or its full buckets' `Vec`s
  (`Cx.scan`) and its block (`b16`, `b17`), to `b18`.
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
variable (C : Cx k rt S Sf σ sg m0 mp)
include C

/-- **A `Vec`'s free** (`bt`, `bc`): the test of its capacity at the segment's word `off` (`bt`, to
`lbl` when `0`), the call of `free` on its buffer at `off + 8` (`bc`); its block given back, RBX
kept. -/
theorem Cx.vfree {off : Nat} (hoff : off + 16 ≤ segSz) {bt bc : List Directive} {kt kc : Nat}
    {St Sc' : SState} {lbl : Label} {R : MachineState → Prop} {h : VecHdr} {size n : Nat}
    (hkt : bt.IsInfixAt Host.prog kt)
    (hxt : exec bt tS = some (St, .cond (.cmp .eq .W64 (.load 1 off 8) (.lit 0)) lbl))
    (hmt : St.mem = []) (hrt : St.reg .rsp = some (.ptr 0 8)) (hbt : St.reg .rbx = some (.ptr 1 0))
    (hnx : kt + bt.length = kc) (hkc : bc.IsInfixAt Host.prog kc) (hxc : exec bc tS = some (Sc', .call "free"))
    (hmc : Sc'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrc : Sc'.reg .rsp = some (.ptr 0 0))
    (hkpc : keeps tS Sc' = true) (hdc : Sc'.reg .rdi = some (.load 1 (off + 8) 8))
    (hlbl : Kraken.label! lbl = Host.addrOf (kc + bc.length))
    (hv : VecHdrAt m0.dmem (C.a + BitVec.ofNat 64 off) h n)
    (hp : d ++ h.block size <+: segD sg)
    (T : Tail mF rt S σ (segD sg) m0 mp d st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf kt)
    (cont : ∀ st', Tail mF rt S σ (segD sg) m0 mp (d ++ h.block size) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (kc + bc.length) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine T.test C.hdk hkt hxt (C.wfT T 0) (C.mT T rbx 0) rfl hmt ⟨hrt.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩
    pc fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have rbx1 : st1.data.regs.get64 .rbx = C.a := by
    rw [hm1.regs _ _ hbt]; exact BitVec.add_zero _
  have hcap : (TE m0 st.data C.a 0).load 1 off 8 = BitVec.ofNat 64 h.cap.toNat :=
    C.tload T 0 (by omega) hv.1
  have hc : (SBool.cmp .eq .W64 (.load 1 off 8) (.lit 0)).eval (TE m0 st.data C.a 0) =
      decide (h.cap.toNat = 0) := by
    show CmpOp.apply .eq .W64 ((TE m0 st.data C.a 0).load 1 off 8) (BitVec.ofNat 64 0) = _
    rw [hcap, BitVec.ofNat_toNat, BitVec.setWidth_eq, eq0]
  rw [hc] at hpc1
  by_cases h0 : h.cap.toNat = 0
  · simp only [h0, decide_true, ↓reduceIte, hlbl] at hpc1
    refine cont st1 ?_ rbx1 hpc1
    rw [vblock_zero h0, List.append_nil]
    exact T1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, hnx] at hpc1
  rw [vblock_ne h0] at hp
  rw [vblock_ne h0] at cont
  have hdv : (Sym.load 1 (off + 8) 8).eval (TE m0 st1.data C.a (Host.addrOf (kc + bc.length)).toBitVec) =
      (h.ptr, size * h.cap.toNat).1 := by
    show (TE m0 st1.data C.a _).load 1 (off + 8) 8 = h.ptr
    rw [C.tload T1 _ (by omega) (v := h.ptr.toNat) ?_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := hv.2.1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  refine Shim.Drop.Tail.call C.V C.P C.hdk C.hSf C.hfree T1 hkc hxc (C.wfT T1 _) rfl (C.mT T1 rbx1 _) rfl rfl
    hmc hrc hkpc hdc hdv hpc1 (r := []) hp fun st3 T3 hpc3 hsv3 _ ↦ ?_
  exact cont st3 T3 ((hsv3.1 .rbx rfl).trans rbx1) hpc3

end

/-- The blocks given back before the unwritten reads' buffer. -/
abbrev preR (sg : SegHdrs) : List Region :=
  preL sg ++ sg.lv ++ HashTable.block 32 sg.x.linkCtrl sg.x.links.mask

section
variable (C : Cx k rt S Sf σ sg m0 mp) (L : LF sg C.a m0.dmem lvh)
include C L

/-- The empty table has no full bucket. -/
theorem Cx.full_nil (h0 : sg.x.links.mask = 0) : (lview sg.x.links).fullList = [] := by
  have he := L.empty h0 0 (by decide)
  simp only [RawTable.fullList, lview, h0]
  simp [RawTable.Full, he, HashTable.ctrlEmpty]

/-- **The links' table's end** (`b16`, `b17`): its block freed, to `b18`. -/
theorem Cx.tbl_end (h0 : sg.x.links.mask ≠ 0) {R : MachineState → Prop} (D : Dn C st)
    (cont : ∀ st', Tail mF rt S σ (segD sg) m0 mp (preR sg) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b18Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hmem, he, hnw⟩ := C.tb L h0
  have hml := C.mask_lt L
  -- The table's block is smaller than the address space: it is apart from the segment.
  have hsz : 33 * (sg.x.links.mask + 1) + 16 < 2 ^ 64 := by
    have hap := C.V.blk_obj hmem (C.pos _ hmem) C.mem_obj (show 0 < 208 by decide)
    unfold NoWrap at hnw
    simp only [tblk, Apart, segSz] at hap hnw
    have := C.a.isLt
    have := (tblk sg.x.linkCtrl sg.x.links.mask).1.isLt
    simp only [tblk] at this
    omega
  have hl0 : (TE m0 st.data C.a 0).load 0 8 8 = BitVec.ofNat 64 sg.x.links.mask := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) D.loc
  have hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load 0 8 8) (.lit 5)) (.load 0 8 8))
      (.lit 18446744073709551567)).eval (TE m0 st.data C.a 0) = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64
      ((TE m0 st.data C.a 0).load 0 8 8) (BitVec.ofNat 64 5)) ((TE m0 st.data C.a 0).load 0 8 8))
      (BitVec.ofNat 64 18446744073709551567) = false
    rw [hl0, shl5 _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, cmp_eq_nat (by omega) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  refine D.T.test C.hdk (b16_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q16_exit ▸ q16.run) (C.wfT D.T 0)
    (C.mT D.T D.rbx 0) rfl q16_mem ⟨q16_regs.1.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩ D.pc
    fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  rw [hc] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b16_next] at hpc1
  have rbx1 : st1.data.regs.get64 .rbx = C.a := by
    rw [hm1.regs _ _ q16_rbx]; exact BitVec.add_zero _
  have rax1 : st1.data.regs.get64 .rax = BitVec.ofNat 64 (32 * sg.x.links.mask) := by
    rw [hm1.regs _ _ q16_regs.2]
    show BinOp.apply .shl .W64 ((TE m0 st.data C.a 0).load 0 8 8) (BitVec.ofNat 64 5) = _
    rw [hl0, shl5 _ (by omega)]
  have hdv : (Sym.bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.load 1 152 8) (.reg .rax))).eval
      (TE m0 st1.data C.a (Host.addrOf (k + b17Offset + b17.length)).toBitVec) = (tblk sg.x.linkCtrl sg.x.links.mask).1 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64
      ((TE m0 st1.data C.a _).load 1 152 8) (st1.data.regs.get64 .rax)) = _
    rw [C.tload T1 _ (by decide) L.ctrlW, rax1]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show (18446744073709551584 : Nat) = 2 ^ 64 - 32 by norm_num, lit_add (by decide) (by decide),
      sub_sub_ofNat, tblk, show 32 * sg.x.links.mask + 32 = 32 * (sg.x.links.mask + 1) by ring]
  have hp : (preL sg ++ sg.lv) ++ tblk sg.x.linkCtrl sg.x.links.mask :: (postL sg) <+:
      segD sg := by
    rw [segD_links, block_eq h0]
    simp
  refine Shim.Drop.Tail.call C.V C.P C.hdk C.hSf C.hfree T1 (b17_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q17_exit ▸ q17.run) (C.wfT T1 _) rfl (C.mT T1 rbx1 _) rfl rfl q17_mem q17_regs.1 q17_keeps q17_regs.2 hdv
    hpc1 hp fun st3 T3 hpc3 hsv3 _ ↦ ?_
  rw [Nat.add_assoc, b17_next] at hpc3
  refine cont st3 (by rw [preR, block_eq h0]; exact T3) ((hsv3.1 .rbx rfl).trans rbx1) hpc3

end


section
variable (C : Cx k rt S Sf σ sg m0 mp)
include C

/-- **The links' table** (`b6` to `b17`), from `b6` with the pages and the page table's buffer
given back: to `b18`. -/
theorem Cx.links {R : MachineState → Prop}
    (T : Tail mF rt S σ (segD sg) m0 mp (preL sg) st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf (k + b6Offset))
    (cont : ∀ st', Tail mF rt S σ (segD sg) m0 mp (preR sg) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b18Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨lvh, L⟩ := C.full.links
  have hml := C.mask_lt L
  have hlen := C.len_lt L
  -- `b6`: the mask; `0` (the empty table) on to `b18`.
  have hcm : (TE m0 st.data C.a 0).load 1 160 8 = BitVec.ofNat 64 sg.x.links.mask := C.tload T 0 (by decide) L.maskW
  have hc6 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 160 8) (.load 1 160 8)) (.lit 0)).eval
      (TE m0 st.data C.a 0) = decide (sg.x.links.mask = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((TE m0 st.data C.a 0).load 1 160 8)
      ((TE m0 st.data C.a 0).load 1 160 8)) (BitVec.ofNat 64 0) = _
    rw [hcm, and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml]
  refine T.test C.hdk (b6_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q6_exit ▸ q6.run) (C.wfT T 0)
    (C.mT T rbx 0) rfl q6_mem ⟨q6_regs.1.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩ pc
    fun st6 T6 hm6 hd6 hpc6 ↦ ?_
  have rbx6 : st6.data.regs.get64 .rbx = C.a := by rw [hm6.regs _ _ q6_rbx]; exact BitVec.add_zero _
  have rax6 : st6.data.regs.get64 .rax = BitVec.ofNat 64 sg.x.links.mask := by rw [hm6.regs _ _ q6_regs.2]; exact hcm
  rw [hc6] at hpc6
  by_cases h0 : sg.x.links.mask = 0
  · simp only [h0, decide_true, ↓reduceIte, C.hp.label label_16_at, label_16_eq] at hpc6
    refine cont st6 ?_ rbx6 hpc6
    rw [preR, h0, block_zero, L.lv, C.full_nil L h0]
    simpa using T6
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b6_next] at hpc6
  -- `b7`: the mask kept in the frame's local; the items; none on to `b16`.
  have hci : (TE m0 st6.data C.a 0).load 1 176 8 = BitVec.ofNat 64 sg.x.links.items := C.tload T6 0 (by decide) L.itemsW
  have hil : sg.x.links.items < 2 ^ 64 := by rw [L.items]; exact hlen
  refine T6.write C.V C.P C.hdk (b7_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q7_exit ▸ q7.run)
    (fun _ h ↦ by cases h) (C.wfT T6 0) (C.mT T6 rbx6 0) rfl rfl
    (by rw [q7_mem]; intro w hw; rw [List.mem_singleton] at hw; subst hw; decide)
    ⟨q7_regs.1.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩ hpc6 fun st7 T7 hm7 hl7 hpc7 ↦ ?_
  have rbx7 : st7.data.regs.get64 .rbx = C.a := by rw [hm7.regs _ _ q7_rbx]; exact BitVec.add_zero _
  have r157 : st7.data.regs.get64 .r15 = BitVec.ofNat 64 sg.x.links.items := by rw [hm7.regs _ _ q7_regs.2]; exact hci
  have loc7 : wordOf st7.data.dmem (stackBelow m0 (mF.P + 8) + BitVec.ofNat 64 8) 8 = sg.x.links.mask := by
    rw [Shim.Drop.loc_written hm7 rfl (by decide) q7_find]
    show (st6.data.regs.get64 .rax).toNat = _
    rw [rax6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml]
  have hc7 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 176 8) (.load 1 176 8)) (.lit 0)).eval
      (TE m0 st6.data C.a 0) = decide (sg.x.links.items = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((TE m0 st6.data C.a 0).load 1 176 8)
      ((TE m0 st6.data C.a 0).load 1 176 8)) (BitVec.ofNat 64 0) = _
    rw [hci, and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hil]
  simp only [PcOk, hc7] at hpc7
  have toEnd : ∀ st', Dn C st' → Eventually (step1 Host.exe) R st' :=
    fun st' D ↦ C.tbl_end L h0 D cont
  by_cases hi0 : sg.x.links.items = 0
  · simp only [hi0, decide_true, ↓reduceIte, C.hp.label label_14_at, label_14_eq] at hpc7
    refine toEnd st7 ⟨?_, rbx7, loc7, hpc7⟩
    rw [← lvDone_all L (v := 0) (by rw [← L.items, hi0])]
    simpa [lvDone] using T7
  simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b7_next] at hpc7
  -- `b8`: the first group, on to the head.
  obtain ⟨ht, hw⟩ := C.grp_within L h0 (G' := 0) (by omega)
  rw [Nat.mul_zero, BitVec.add_zero] at ht hw
  have hmem := (C.tb L h0).1
  have hk7 := T7.kept C.P
  have aG := C.V.area_blk hk7 hmem hw (by decide)
  have hwf : (ME m0 st7.data [(C.a, segSz), got, (sg.x.linkCtrl, 16)] 0).WF := by
    have hf := C.frmOk T7
    have ha := C.memArea T7
    have hg := C.gotArea T7
    refine wf_of_list (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hf, ha.1, hg.1, aG.1]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨ha.2, hg.2, aG.2⟩, ⟨C.mem_got, C.V.apart_ob C.mem_obj hmem within_self hw (by decide) (by decide)⟩,
        apart_symm (C.V.apart_bg hmem hw (by decide))⟩
  have hctrl : (ME m0 st7.data [(C.a, segSz), got, (sg.x.linkCtrl, 16)] 0).load 1 152 8 = sg.x.linkCtrl := by
    rw [C.mload T7 rfl rfl (by decide) L.ctrlW, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hM : Match (ME m0 st7.data [(C.a, segSz), got, (sg.x.linkCtrl, 16)] 0) g0S st7.data := by
    have h0' : Match (ME m0 st7.data [(C.a, segSz), got, (sg.x.linkCtrl, 16)] 0)
        (init [72, 208, 8, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [alignFact 3 16]
          [(.label "free@GOTPCREL", 2, 0), (.load 1 152 8, 3, 0)]) st7.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
        ⟨T7.rsp.trans (eval_ptr8 _ _ _ _).symm, rbx7.trans (BitVec.add_zero _).symm, trivial⟩ trivial
        ⟨align16 (by show sg.x.linkCtrl.toNat % 16 = 0; exact L.align), trivial⟩
        ⟨(BitVec.add_zero _).symm, hctrl.trans (BitVec.add_zero _).symm, trivial⟩
    exact h0'.withKnownBytes fun j hj ↦ by
      simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      exact C.got_byte T7 hj
  have hT7 : Tail mF rt S σ (segD sg) m0 mp (preL sg ++ lvDone sg lvh 0) st7 := by
    simpa [lvDone] using T7
  have hCt : CtrlAt (ME m0 st7.data [(C.a, segSz), got, (sg.x.linkCtrl, 16)] 0) 3 (lview sg.x.links) (16 * 0) :=
    fun j hj ↦ by
      have := C.grp_bytes L h0 (G' := 0) (by omega) hT7 hj
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this
  have hlow := notGrp_low16 L.shape (G := 0) (by omega) hCt
  obtain ⟨h12, h13, h14, h15, hbp⟩ := q8_regs.2
  refine T7.jump C.hdk (b8_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q8_exit ▸ q8.run) hwf hM rfl q8_mem
    ⟨q8_regs.1.trans (by decide), by decide⟩ hpc7 fun st8 T8 hm8 hd8 hpc8 ↦ ?_
  rw [C.hp.label label_9_at, label_9_eq] at hpc8
  have hpos : 0 < (lview sg.x.links).fullList.length := by rw [← L.items]; omega
  refine C.scan L h0 (fun st' D ↦ toEnd st' D) _ 0 0 0 st8 rfl ⟨by simpa [lvDone] using T8, It.start hpos, ?_, ?_, ?_,
    ?_, ?_, ?_, by rw [hd8]; exact loc7, hpc8⟩
  · rw [hm8.regs _ _ h12, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; exact hctrl
  · rw [hm8.regs _ _ h13]
    show BinOp.apply .add .W64 ((ME m0 st7.data [(C.a, segSz), got, (sg.x.linkCtrl, 16)] 0).load 1 152 8)
      (BitVec.ofNat 64 16) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hctrl]
  · rw [hm8.regs _ _ h14, Nat.shiftRight_zero, Nat.shiftLeft_zero]; exact hlow
  · rw [hm8.regs _ _ h15, Nat.sub_zero, ← L.items]; exact r157
  · rw [hm8.regs _ _ hbp]; rfl
  · rw [hm8.regs _ _ q8_keep]; exact BitVec.add_zero _

end

end

end ProverX64V3Clmul.Execute.SegDrop
