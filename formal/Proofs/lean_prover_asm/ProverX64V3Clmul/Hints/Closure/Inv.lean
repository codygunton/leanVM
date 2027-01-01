module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Closure.Loop

/-!
# `TABLE`'s closure: the giant step

After the loop the local `GPow` holds `babyTable` (`babyTable_eq`).

- `cpEnv`: the frame and `memcpy`'s GOT slot, the environment of `b3` and `b6` (`cpyS`).
- `keep_slot`: the slot's word stays where memory changes only in the locals and `TABLE`.
- `inv_step`: `b3` (`memcpy` of the `GPow` to the frame's `680`, `c.cpy`), `b4` (`2047` strides
  at least), `b5` (`strides[2047] · first[63]` of the copy, `g^(2^17 - 1)`, times `g`, then
  `F64::inv`): before `b6` with the giant step in RAX (`AtB6`).
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim apart_of_pred load_word
  align_eval not_inRange_of_apart)
open ProverX64V3Clmul.Hints (apart_symm apart_of_notIn)

/-! ## `memcpy` from the frame -/

public section

variable [Host] {c : CCall}

/-- A runtime GOT slot is apart from the frame. -/
theorem got_apart (C : CCtx c) {l : Label} (hl : l ∈ runtimeSyms) :
    Apart c.base 1384 (gotAddr l) 8 := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  have hgnw := (C.rtpre.2.2.2.2.1.1 l hl).2.1
  unfold NoWrap at hgnw
  exact apart_of_notIn (by decide) (by decide) (by unfold NoWrap; omega) fun i hi hin ↦
    C.rtpre.2.2.2.2.2 l hl i hi (by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
      rw [C.stk_iff]
      omega)

/-- The environment of `b3` and `b6`: the frame, `memcpy`'s GOT slot. -/
abbrev cpEnv (c : CCall) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(c.base, 1384), (gotAddr "memcpy", 8)] (fun _ ↦ 0) ret

theorem cpEnv_wf (C : CCtx c) {σ : RtState} {B : List Region} {d : MachineData}
    (cr : CCarry c σ B d) (ret : BitVec 64) : (cpEnv c d ret).WF := by
  have hfw := frEnv_wf C cr ret
  have hg := cr.fr.2.2.2.2.2.1.1 "memcpy" NewProof.memcpy_rt
  refine Env.wf_of ⟨⟨hfw.mapped 0 _ _ rfl, hfw.noWrap 0 _ _ rfl⟩, ⟨hg.1.1, hg.2.1⟩, trivial⟩
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact got_apart C NewProof.memcpy_rt)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))

theorem cpEnv_match {σ : RtState} {B : List Region} {d : MachineData} (cr : CCarry c σ B d)
    (hr : rspOf d = c.base + 8#64) (ret : BitVec 64) : Match (cpEnv c d ret) cpyS d := by
  have hb := match_ofMachine (m := d) (regions := [(c.base, 1384), (gotAddr "memcpy", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [1384, 8]) (known := [(.rsp, .ptr 0 8)])
    (labels := []) (bounds := []) (aliases := [(.label "memcpy@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
    ⟨hr.trans (ptr_eval (rs := [(gotAddr "memcpy", 8)]) 8).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hb.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcpy")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    using IndexNewProof.got_byte cr.fr.2.2.2.2.2.1 NewProof.memcpy_rt hi

/-- The slot and `TABLE` are apart. -/
theorem slot_tab (C : CCtx c) : Apart c.slot 8 c.tab tableBytes :=
  List.rel_of_pairwise_cons (List.pairwise_cons.mp C.disj0.2).2 List.mem_cons_self

/-- The stack and `TABLE` are apart. -/
theorem stk_tab (C : CCtx c) :
    Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 c.tab tableBytes :=
  List.rel_of_pairwise_cons C.disj0.2 (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **The slot's word stays** where memory changes only in the locals and `TABLE`. -/
theorem keep_slot (C : CCtx c) {d d' : DataMem}
    (hag : ∀ q, ¬ (InLoc c q ∨ InRange c.tab tableBytes q) → d'.get? q = d.get? q)
    (hs : WordAt d c.slot 8 0) : WordAt d' c.slot 8 0 :=
  hs.of_agree fun _ hi ↦ hag _ fun hq ↦ hq.elim
    (fun hl ↦ C.g_not_stk (.inl (inRange_off0 hi))
      (ExtendProof.scratchRet_of_scratch (C.loc_scratch hl)))
    (not_inRange_of_apart C.slot_noWrap C.tab_noWrap (slot_tab C) (inRange_off0 hi))

/-- A byte of the frame's range from `o` is a local, below the pushes. -/
theorem loc_of_frame (C : CCtx c) {o n : Nat} (hon : o + n ≤ 1328) {q : BitVec 64}
    (hq : InRange (c.base + BitVec.ofNat 64 o) n q) : InLoc c q := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  rw [add_off, C.inLoc_iff, (frame_byte C (j := o + i) (by omega)).2]
  omega

/-- A byte of a callee's stack below the frame's base is a local. -/
theorem loc_of_scratch (C : CCtx c) {d : MachineData} (hr : rspOf d = c.base) {q : BitVec 64}
    (hq : scratch d c.S q) : InLoc c q := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  rw [scratch_iff (by rw [hr]; omega), hr] at hq
  rw [C.inLoc_iff]
  omega

end

/-! ## The giant step -/

public section

variable [Host] {k : Nat} {c : CCall}

/-- `F64::inv` under the plain steps confined to its stack and tables. -/
@[expose] def InvAcc : Prop := ∀ Rd Wr : BitVec 64 → Prop,
  Cfg.SpecR (step1Acc Rd Wr Host.exe) (Kraken.label! invSym) (fun m ↦ Field.Inv.InvPre m ∧ Field.Inv.InvIn Rd Wr m) Field.Inv.InvPost

/-- **Before `b6`**: the table copied to the frame's `680` (`c.cpy`), the giant step in RAX. -/
structure AtB6 (k : Nat) (c : CCall) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b6Offset)
  rsp : rspOf st.data = c.base + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = c.tab
  slot0 : WordAt st.data.dmem c.slot 8 0
  carry : ∃ σ h, CCarry c σ (h.blocks babyTable) st.data ∧ GPowAt st.data.dmem c.cpy h babyTable
  giant : FindProof.kOf (reg st.data .rax) = giantStep

omit [Host] in
/-- `g^(2^17 - 1)`, the product of the last stride and the last first power. -/
theorem pow_last (t : GPow) (h1 : 2047 < t.strides.size) (h2 : 63 < t.first.size) :
    t.pow (2 ^ 17 - 1) = t.strides[2047] * t.first[63] := by
  rw [GPow.pow, stride_eq, show (2 ^ 17 - 1) / 64 = 2047 from rfl, show (2 ^ 17 - 1) % 64 = 63 from rfl,
    getElem!_pos t.strides 2047 h1, getElem!_pos t.first 63 h2]

/-- **From `b3` to `b6`**: the copy, the check, the giant step and its inverse. -/
theorem inv_step (hp : Placed code k) (C : CCtx c) (hinv : InvAcc) {st : MachineState}
    (H : LAt k c 131072 b3Offset st) :
    Eventually c.run.tr (fun st' ↦ AllocAbort st' ∨ AtB6 k c st') st := by
  obtain ⟨hpc, hr, hdf, L, -, -, hsl, σ, h, cr, hg⟩ := H
  obtain ⟨hinvT, hcovT⟩ := tAt_inv 131072 le_rfl
  rw [← babyTable_eq] at cr hg hinvT hcovT
  have h2047 := strides_gt hcovT
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have hcpyN : c.cpy.toNat = c.base.toNat + 680 := (frame_byte C (by decide)).2
  have hlocN : c.loc.toNat = c.base.toNat + 32 := (frame_byte C (by decide)).2
  have hfrm : ∀ o < 1384, scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 o) :=
    fun o ho ↦ (frame_byte C ho).1.1
  -- `b3`: `memcpy(cpy, loc, 648)`.
  let ret3 := (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have hwf3 := cpEnv_wf C cr ret3
  refine run_blkRo C.ok.toOk [1] (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) q3_ro hwf3 rfl
    (.cons (C.frIn (by decide)) (.cons (C.ok.has_got NewProof.memcpy_rt (by decide) (by decide)) .nil)) (fun _ _ ↦ rfl) hpc
    (cpEnv_match cr hr ret3) fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q3_exit] at hpc1
  obtain ⟨hrsp1, hrdi1, hrsi1, hrdx1, hk1⟩ := q3_regs
  obtain ⟨cr1, ag1⟩ := blk_step C cr hm1 hwf3 rfl rfl (hi := 8) (by decide) fun w hw ↦ by
    rw [q3_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by decide⟩
  have ersp1 : rspOf st1.data = c.base :=
    (hm1.regs _ _ hrsp1).trans ((ptr_eval (rs := [(gotAddr "memcpy", 8)]) 0).trans
      (LogMissProof.add_zero' _))
  have hag1 : ∀ q, ¬ (InLoc c q ∨ InRange c.tab tableBytes q) →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ ag1 q fun ⟨h1, h2⟩ ↦
    hq (.inl (by rw [C.inLoc_iff]; omega))
  have hg1 : GPowAt st1.data.dmem c.loc h babyTable := hg.of_agree fun q hq ↦ ag1 q fun ⟨h1, h2⟩ ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      have hi' : i < 648 := hi
      rw [add_off, (frame_byte C (j := 32 + i) (by omega)).2] at h1 h2
      omega
    · exact cr.blk_not_stk C hq (by rw [C.stk_iff]; omega)
  have er141 : reg st1.data .r14 = c.tab := (hm1.regs _ _ (hk1 .r14 (by simp))).trans L.r14
  refine memcpy_call C cr1 (hno := fun i hi ↦ cr1.stk_not_own C (by rw [add_off]; exact hfrm _ (by omega))) ersp1 (hdf1.trans hdf) (dst := c.cpy) (src := c.loc) (n := 648)
    ((hm1.regs _ _ hrdi1).trans (ptr_eval (rs := [(gotAddr "memcpy", 8)]) 680))
    ((hm1.regs _ _ hrsi1).trans (ptr_eval (rs := [(gotAddr "memcpy", 8)]) 32))
    (by rw [show reg st1.data .rdx = _ from hm1.regs _ _ hrdx1]; rfl)
    (fun i hi ↦ cr1.stk_mapped C (by rw [add_off]; exact hfrm _ (by omega)))
    (fun i hi ↦ cr1.stk_mapped C (by rw [add_off]; exact hfrm _ (by omega)))
    (by unfold NoWrap; rw [hcpyN]; omega) (by unfold NoWrap; rw [hlocN]; omega)
    (by unfold Apart; rw [hcpyN, hlocN]; omega) (by unfold Apart; rw [hcpyN]; omega)
    (fun q hq ↦ (C.fr_mine (o := 32) (n := 648) (by decide) q hq _).1)
    (fun q hq ↦ (C.fr_mine (o := 680) (n := 648) (by decide) q hq _).2) (.inl (by rw [hcpyN]; omega)) hpc1 fun st2 hpc2 hrsp2 hdf2 hsv2 hk2 hcp2 hso2 ↦ ?_
  have hag2 : ∀ q, ¬ (InLoc c q ∨ InRange c.tab tableBytes q) →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦
    hso2 q (fun h ↦ hq (.inl (loc_of_frame C (o := 680) (by decide) h)))
      (fun h ↦ hq (.inl (loc_of_scratch C ersp1 h)))
  have cr2 : CCarry c σ (h.blocks babyTable) st2.data :=
    cr1.write C hk2 fun q hq ↦ hso2 q (fun h' ↦ hq (.inl (loc_of_frame C (o := 680) (by decide) h')))
      (fun h' ↦ hq (.inl (loc_of_scratch C ersp1 h')))
  have hblk2 : ∀ q, InRegions (h.blocks babyTable) q →
      ¬ InRange c.cpy 648 q ∧ ¬ scratch st1.data c.S q := fun q hq ↦
    ⟨fun hin ↦ cr1.blk_not_stk C hq (ExtendProof.scratchRet_of_scratch
        (C.loc_scratch (loc_of_frame C (o := 680) (by decide) hin))),
      fun hs ↦ cr1.blk_not_stk C hq (ExtendProof.scratchRet_of_scratch
        (C.loc_scratch (loc_of_scratch C ersp1 hs)))⟩
  have hgc2 : GPowAt st2.data.dmem c.cpy h babyTable :=
    NewProof.GPowAt.of_copy hg1 hcp2 fun q hq ↦ hso2 q (hblk2 q hq).1 (hblk2 q hq).2
  have hsl2 := keep_slot C hag2 (keep_slot C hag1 hsl)
  have er142 : reg st2.data .r14 = c.tab := (hsv2 .r14 rfl).trans er141
  -- `b4`: at least `2047` strides.
  have w696 : WordAt st2.data.dmem (c.base + BitVec.ofNat 64 696) 8 babyTable.strides.size := by
    simpa only [CCall.cpy, add_off] using hgc2.1.2.2.1
  have hsz : babyTable.strides.size < 2 ^ 64 := Nat.lt_of_le_of_lt hgc2.1.2.2.2 h.cap.isLt
  refine run_fr C cr2 (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) q4.run
    (fun _ h ↦ by rw [q4_exit] at h; cases h) (by rw [hpc2, Nat.add_assoc, b3_next]) hrsp2 q4_mem
    fun st3 hpc3 hr3 hd3 hdf3 ↦ ?_
  obtain ⟨hrsp3, hk3⟩ := q4_regs
  rw [q4_exit] at hpc3
  have hc4 : ((SBool.cmp .ult .W64 (.load 0 696 8) (.lit 2047)).or
      (SBool.cmp .eq .W64 (.load 0 696 8) (.lit 2047))).eval (frEnv c st2.data 0) = false := by
    show (CmpOp.apply .ult .W64 ((frEnv c st2.data 0).load 0 696 8) (BitVec.ofNat 64 2047) ||
      CmpOp.apply .eq .W64 ((frEnv c st2.data 0).load 0 696 8) (BitVec.ofNat 64 2047)) = false
    rw [ld0 w696, ult_ofNat hsz (by decide), eq_ofNat hsz (by decide)]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [PcOk, hc4, Bool.false_eq_true, ↓reduceIte] at hpc3
  have er3 : rspOf st3.data = c.base + 8#64 := (hr3 _ _ hrsp3).trans (ptr_eval (rs := []) 8)
  have er143 : reg st3.data .r14 = c.tab := (hr3 _ _ (hk3 .r14 (by simp))).trans er142
  have cr3 := cr2.congr C hd3
  have hgc3 : GPowAt st3.data.dmem c.cpy h babyTable := by rw [hd3]; exact hgc2
  have hsl3 : WordAt st3.data.dmem c.slot 8 0 := by rw [hd3]; exact hsl2
  -- `b5`: `g^(2^17 - 1) · g`, its inverse.
  have hlm : lookupLabel ∈ lookupLabels := by simp [lookupLabels, lookupLabel]
  have hal := (C.consts.1 lookupLabel hlm).2.1
  have hLnw : NoWrap (addrOf lookupLabel) 16 := (C.consts.1 lookupLabel hlm).2.2.1
  have hlk := cr3.lookup C hlm
  have hsb : (h.strides, 8 * h.cap.toNat) ∈ h.blocks babyTable := by simp [GPowHdr.blocks]
  have hsnw' : NoWrap h.strides (8 * h.cap.toNat) := (cr.live _ hsb).2.2
  have hcap : babyTable.strides.size ≤ h.cap.toNat := hgc2.1.2.2.2
  have hLnw' := hLnw
  unfold NoWrap at hsnw' hLnw'
  have hsw : WordAt st3.data.dmem (h.strides + BitVec.ofNat 64 (8 * 2047)) 8
      (babyTable.strides[2047]'h2047).lane.toNat := hgc3.2.2.1 2047 h2047
  have h63 : 63 < babyTable.first.size := by rw [hgc2.2.2.2.2.2.1]; decide
  have w1320 : WordAt st3.data.dmem (c.base + BitVec.ofNat 64 1320) 8
      (babyTable.first[63]'h63).lane.toNat := by
    have := hgc3.2.2.2.2.2.2 63 h63
    rwa [show c.cpy + BitVec.ofNat 64 (firstOff + 8 * 63) = c.base + BitVec.ofNat 64 1320 from
      add_off _ _ _] at this
  have w688 : WordAt st3.data.dmem (c.base + BitVec.ofNat 64 688) 8 h.strides.toNat := by
    simpa only [CCall.cpy, add_off] using hgc3.1.2.1
  have hsj : (h.strides + BitVec.ofNat 64 (8 * 2047)).toNat = h.strides.toNat + 8 * 2047 :=
    toNat_add_of_lt (by omega)
  have hefr : ∀ o < 8, Fresh0 c (h.strides + BitVec.ofNat 64 (8 * 2047) + BitVec.ofNat 64 o) :=
    fun o ho ↦ by rw [add_off]; exact cr.fresh _ hsb _ (by dsimp only; omega)
  have hlkC : ∀ o < 16, ConstByte (addrOf lookupLabel + BitVec.ofNat 64 o) :=
    fun o ho ↦ .inl ⟨lookupLabel, hlm, inRange_off0 ho⟩
  let ret5 := (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  set env := Env.ofMachine st3.data [(c.base, 1384), (addrOf lookupLabel, 16),
    (h.strides + BitVec.ofNat 64 (8 * 2047), 8)] (fun _ ↦ 0) ret5 with henv
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun o ho ↦ cr3.stk_mapped C (hfrm o ho),
        by show c.base.toNat + 1384 ≤ 2 ^ 64; omega⟩,
      ⟨fun o ho ↦ by
        show (st3.data.dmem.get? (addrOf lookupLabel + BitVec.ofNat 64 o)).isSome
        rw [hlk o (by simp [Field.Inv.spillBytes]; omega)]; rfl, hLnw⟩,
      ⟨hsw.1, by show (h.strides + BitVec.ofNat 64 (8 * 2047)).toNat + 8 ≤ 2 ^ 64; rw [hsj]; omega⟩,
      trivial⟩ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact apart_symm (apart_of_pred (P := fun q ↦ scratchRet c.m0 c.N q) (by simp) (by simp)
          hLnw (fun o ho hq ↦ (C.const_solid (hlkC o ho)).2.2 hq) hfrm)
      · exact apart_of_pred (P := Fresh0 c) (by simp) (by simp)
          (by show c.base.toNat + 1384 ≤ 2 ^ 64; omega) (fun o ho ↦ C.stk_not_fresh (hfrm o ho)) hefr
    · intro e he
      rw [List.mem_singleton] at he
      subst he
      exact apart_of_pred (P := Fresh0 c) (by simp) (by simp) hLnw
        (fun o ho hq ↦ C.const_not_fresh (hlkC o ho) hq) hefr
  have hm : Match env gsS st3.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨er3.trans rfl, trivial⟩ ⟨rfl, trivial⟩
      ⟨align_eval hal, trivial⟩ ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (env.load 0 688 8) (BitVec.ofNat 64 16376) =
      h.strides + BitVec.ofNat 64 (8 * 2047) + BitVec.ofInt 64 0
    rw [ld0 w688, BitVec.ofNat_toNat, BitVec.setWidth_eq, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine run_blkRo C.ok.toOk [1] (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) q5_ro hwf rfl
    (.cons (C.frIn (by decide)) (.cons (C.lkIn hlm (by decide)) (.cons (cr3.blkIn C hsb (by omega)) .nil))) (fun _ _ ↦ rfl)
    (by rw [hpc3, Nat.add_assoc, b4_next]) hm fun st4 hm4 hpc4 hdf4 ↦ ?_
  rw [q5_exit] at hpc4
  obtain ⟨hrsp4, hrdi4, hk4⟩ := q5_regs
  obtain ⟨cr4, ag4⟩ := blk_step C cr3 hm4 hwf rfl rfl (hi := 8) (by decide) fun w hw ↦ by
    rw [q5_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by decide⟩
  have ersp4 : rspOf st4.data = c.base :=
    (hm4.regs _ _ hrsp4).trans ((ptr_eval (rs := [(addrOf lookupLabel, 16),
      (h.strides + BitVec.ofNat 64 (8 * 2047), 8)]) 0).trans (LogMissProof.add_zero' _))
  have l2 : env.load 2 0 8 = (babyTable.strides[2047]'h2047).lane.toBitVec := by
    rw [show env.load 2 0 8 = _ from
        load_word (env := env) (r := 2) (off := 0) (by rw [LogMissProof.add_zero']; exact hsw),
      ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l1320 : env.load 0 1320 8 = (babyTable.first[63]'h63).lane.toBitVec := by
    rw [ld0 w1320, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hgps : gpS.eval env = ProverAsm.FieldE.mul64 (babyTable.strides[2047]'h2047).lane.toBitVec
      (babyTable.first[63]'h63).lane.toBitVec := by
    show (ExtendProof.mulTG [.load 1 0 8, .load 1 8 8] (.load 2 0 8) (.load 0 1320 8)
      (.lit 27)).eval env = _
    rw [ExtendProof.eval_mulTG env (ExtendProof.vecOk_spill env (r := 1) hlk) _ _ _ rfl]
    show ProverAsm.FieldE.mul64 (env.load 2 0 8) (env.load 0 1320 8) = _
    rw [l2, l1320]
  have erdi4 : reg st4.data .rdi = Pool.GPowers.mulByG (gpS.eval env) :=
    (hm4.regs _ _ hrdi4).trans (Pool.GPowers.eval_stepS env _)
  have hspl : Field.Inv.spillLabel ∈ lookupLabels := by simp [lookupLabels]
  have hcs := cr4.consts C ersp4
  have hinvS : Field.Inv.invStack = 184 := rfl
  have hsbN : (stackBelow st4.data Field.Inv.invStack).toNat = c.base.toNat - 184 := by
    rw [stackBelow_toNat (by rw [ersp4, hinvS]; omega), ersp4, hinvS]
  have hrS : (rspOf st4.data - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [ersp4]; omega), ersp4]
  have hpre : Field.Inv.InvPre st4.data := by
    unfold Field.Inv.InvPre
    refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono (cr4.rtPre C ersp4).1 (by rw [hinvS]; omega),
      by rw [ersp4, hb]; have := C.align; omega, hcs.2.1.1, hcs.2.2.1, ?_, (hcs.1 _ hspl).1,
      (hcs.1 _ hspl).2.1, (hcs.1 _ hspl).2.2.1, ?_⟩
    · have ha := hcs.2.2.2.1
      unfold Apart at ha ⊢
      rw [hrS] at ha
      rw [hsbN, hinvS]
      omega
    · have ha := (hcs.1 _ hspl).2.2.2.1
      unfold Apart at ha ⊢
      rw [hrS] at ha
      rw [hsbN, hinvS]
      omega
  have hin4 : Field.Inv.InvIn (c.run.Rd st4.data.dmem) (c.run.Wr st4.data.dmem) st4.data := by
    refine ⟨fun i hi ↦ C.ok.stk _ _ (C.stk _ ?_), fun i hi ↦ C.rd _ (.inr (.inl (inRange_off0 hi))) _,
      fun i hi ↦ C.rd _ (.inl ⟨_, hspl, inRange_off0 hi⟩) _⟩
    rw [hinvS] at hi hsbN ⊢
    rw [C.stk_iff, toNat_add_of_lt (by omega), hsbN]
    omega
  refine Cfg.call_thenR (P := fun m ↦ Field.Inv.InvPre m ∧ Field.Inv.InvIn (c.run.Rd m.dmem) (c.run.Wr m.dmem) m) hpc4
    (fun m hm ↦ C.ok.run ⟨m, _⟩ _ (hinv _ _ m hm)) ⟨hpre, hin4⟩ fun st5 hpc5 hrsp5 hpost ↦ ?_
  have hag5 : ∀ q, ¬ (c.base.toNat - 184 ≤ q.toNat ∧ q.toNat < c.base.toNat) →
      st5.data.dmem.get? q = st4.data.dmem.get? q := fun q hq ↦ hpost.2.1 q fun hin ↦ hq (by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsbN, hinvS]; omega), hsbN, hinvS] at hin
    omega)
  have hag45 : ∀ q, ¬ (c.base.toNat - 184 ≤ q.toNat ∧ q.toNat < c.base.toNat + 8) →
      st5.data.dmem.get? q = st3.data.dmem.get? q := fun q hq ↦
    (hag5 q fun ⟨h1, h2⟩ ↦ hq ⟨h1, by omega⟩).trans (ag4 q fun ⟨h1, h2⟩ ↦ hq ⟨by omega, h2⟩)
  have cr5 := cr4.write C hpost.2.2.1.2 fun q hq ↦ hag5 q fun ⟨h1, h2⟩ ↦
    hq (.inl (by rw [C.inLoc_iff]; omega))
  have hgc5 : GPowAt st5.data.dmem c.cpy h babyTable := hgc3.of_agree fun p hp ↦ hag45 p
    fun ⟨h1, h2⟩ ↦ hp.elim
      (fun hq ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_elim hq
        have hi' : i < 648 := hi
        rw [add_off, (frame_byte C (j := 680 + i) (by omega)).2] at h1 h2
        omega)
      (fun hq ↦ cr.blk_not_stk C hq (by rw [C.stk_iff]; omega))
  have hsl5 : WordAt st5.data.dmem c.slot 8 0 :=
    keep_slot C (fun q hq ↦ hag45 q fun ⟨h1, h2⟩ ↦ hq (.inl (by rw [C.inLoc_iff]; omega))) hsl3
  have er145 : reg st5.data .r14 = c.tab :=
    (hpost.2.2.1.1 .r14 rfl).trans ((hm4.regs _ _ (hk4 .r14 (by simp))).trans er143)
  have hk : FindProof.kOf (reg st5.data .rax) = giantStep := by
    rw [show FindProof.kOf (reg st5.data .rax) = ProverAsm.FieldE.kOf (reg st5.data .rax) from rfl,
      Field.Inv.InvPost.kOf_rax hpost, erdi4, Pool.GPowers.mulByG_eq_fieldE,
      ProverAsm.FieldE.kOf_mulByG, hgps, ProverAsm.FieldE.kOf_mul64, ProverAsm.FieldE.kOf_lane,
      ProverAsm.FieldE.kOf_lane, giantStep_def, mulByG_eq, pow_last _ h2047 h63]
    rfl
  exact .done _ (.inr ⟨by rw [hpc5, Nat.add_assoc, b5_next], by rw [hrsp5, ersp4],
    hpost.2.2.2.trans (hdf4.trans (hdf3.trans hdf2)), er145, hsl5, ⟨σ, h, cr5, hgc5⟩, hk⟩)

end

end ProverX64V3Clmul.Hints.ClosureProof
