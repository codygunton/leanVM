module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkPush
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkGrow
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Mem::spread` (x86-64): a stored cell pushed when it was linked

`linked_step`: from the end of the cell's store (`180`, `AtLinked`), `wLinked`: not linked, to the
next cell (`140`); linked with room in the stack, the push (`137`, `push_step`); with the stack full,
`grow_one` of its `RawVecInner` (`GrowOneAbortFor`, `SInv.grown`, back at `188`), `wGrew` writes
the new pointer to the frame's `16`, then the push.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' toNat_add_of_lt toNat_sub_of_le
  scratch_iff)
open ProverX64V3Clmul.Execute.SegWalk (errBytes not_own_of_live)
open ProverAsm.Statement.RawVec (RawVecAt GrowOnePreFor)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {c : SCtx} {k : Nat}

omit [Host] in
/-- A `Vec`'s block list: none or one block. -/
theorem VecHdr.block_cases (h : VecHdr) (n : Nat) : h.block n = [] ∨ ∃ o, h.block n = [o] := by
  unfold VecHdr.block
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- **A stored cell, pushed when it was linked**: from `180`, at the next cell (`140`) with the
cell pushed when it was linked, or a stop. -/
theorem linked_step (hP : c.Pre) (hp : Placed code k)
    (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 c.rt c.S) (x : Mem GPow) (todo : List Nat) (p : Nat)
    (ps0 : List Nat) (lk : Bool) (st : MachineState) (hlen : todo.length < 2 ^ 60) (h : AtLinked c k x todo p ps0 lk st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtNext c k x (if lk then p :: todo else todo) p ps0 st' ∨ AllocAbort st') st := by
  obtain ⟨hpc, s, th, mh, ps, i, rfl, hrest, E, h14, hal⟩ := h
  have hF0 := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hfb : frameBytes = 360 := rfl
  have hFnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  let env := senv c.F c.ma c.vp st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 188)).toBitVec
  have hwf : env.WFRo := E.inv.wf0 hP
  have hm : Match env plainS st.data :=
    match_body trivial trivial E.regs.1 E.regs.2.1 E.regs.2.2 trivial trivial
  have hcapv : (Sym.load 0 32 8).eval env = th.cap := eval_load8 E.stack.1.1.1
  have hnotL : notL.eval env = !lk := by
    show (!CmpOp.apply .eq .W8 (reg st.data .rax) (BitVec.ofNat 64 1)) = _
    rw [hal]
  have hlenc := E.stack.1.2.1
  have hcap63 := E.stack.1.2.2.1
  have hnotF : notFull.eval env = decide (todo.length ≠ th.cap.toNat) := by
    show (!CmpOp.apply .eq .W64 (reg st.data .rbp) ((Sym.load 0 32 8).eval env)) = _
    rw [hcapv, E.rbp]
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    by_cases he : todo.length = th.cap.toNat
    · rw [he, BitVec.ofNat_toNat, BitVec.setWidth_eq]; simp
    · have hne : BitVec.ofNat 64 todo.length ≠ th.cap := fun h' ↦ he (by
        rw [← h', toNat_ofNat_of_lt (by omega)])
      simp [hne, he]
  obtain ⟨hb0, hk0, hmem0⟩ := wLinked_S0
  obtain ⟨hb1, hrax1, hk1, hmem1⟩ := wLinked_S1
  obtain ⟨hcall2, hrdi2, hk2⟩ := wLinked_S2
  refine walk_then hp wLinked_eq hwf ⟨trivial, trivial, rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- Not linked: the next cell.
    have h1 : notL.eval env = true := hc.1
    rw [hnotL] at h1
    have hlk : lk = false := by simpa using h1
    subst hlk
    exact .done _ (.inl ⟨hpc1, s, th, mh, ps, i, rfl, hrest,
      E.leaf0 hP hwf hm1 hb0 hmem0 (keepsAll_sub hk0 (by simp))⟩)
  · -- Linked, room in the stack: the push.
    have h1 : notL.eval env = false := hc.2.1
    have h2 : notFull.eval env = true := hc.1
    rw [hnotL] at h1
    rw [hnotF] at h2
    have hlk : lk = true := by simpa using h1
    subst hlk
    have hroom : todo.length < th.cap.toNat := by
      have : todo.length ≠ th.cap.toNat := by simpa using h2
      omega
    have E1 := E.leaf0 hP hwf hm1 hb1 hmem1 (keepsAll_sub hk1 (by simp))
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hmem1
    refine (push_step hP hp _ todo p ps0 st1 ⟨hpc1, s, th, mh, ps, i, rfl, hrest, E1,
      (leaf_keep hm1 hk1 (by simp)).trans h14,
      (hm1.regs .rax _ hrax1).trans (eval_load8 E.stack.2), hroom⟩).mono fun st' h' ↦ ?_
    simpa using h'
  -- Linked, the stack full: `grow_one`.
  have h1 : notL.eval env = false := hc.2.1
  have h2 : notFull.eval env = false := hc.1
  rw [hnotL] at h1
  rw [hnotF] at h2
  have hlk : lk = true := by simpa using h1
  subst hlk
  have hfull : todo.length = th.cap.toNat := by simpa using h2
  obtain ⟨I1, hrsp1, hr121, hr151, hA1, hT1⟩ := E.callLeaf hP hwf hm1 hcall2
  have hsub := hP.sub_frame hrsp1
  have hrdi : reg st1.data .rdi = c.F + 32#64 := (hm1.regs .rdi _ hrdi2).trans (by
    show env.base 0 + BitVec.ofInt 64 32 = _
    rw [senv_base0]; rfl)
  have hrpre := I1.rtPre_frame hP hrsp1
  have hSle : c.S ≤ (rspOf st1.data).toNat := by rw [hrsp1]; omega
  -- The `RawVecInner`'s bytes: the frame's, of the call's stack.
  have hF32 : ∀ q, InRange (c.F + 32#64) 16 q → scratchRet c.m0 c.T q := fun q hq ↦
    scratchRet_of_scratch (hP.frame_scratch (o := 32) (by decide) hq)
  have hF32N : (c.F + 32#64).toNat = c.F.toNat + 32 := toNat_add_of_lt (by omega)
  have hnw32 : NoWrap (c.F + 32#64) 16 := by unfold NoWrap; rw [hF32N]; omega
  have hraw1 : RawVecAt st1.data.dmem (c.F + 32#64) th := by
    have e40 : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    have h40 := E.stack.1.1.2
    rw [e40] at h40
    refine ⟨hA1.word (o := 32) (by decide) (by decide) E.stack.1.1.1, ?_⟩
    rw [e40]
    exact hA1.word (o := 40) (by decide) (by decide) h40
  have hthB : ∀ b ∈ th.block 4, b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) := fun b hb ↦
    List.mem_append_right _ (List.mem_append_left _ hb)
  -- The stack's region at the call, apart from the stack's block.
  have hsrN : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = c.F.toNat - c.S := by
    rw [toNat_sub_of_le hSle, hrsp1]
  have hstk_th : ∀ b ∈ th.block 4, Apart (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8) b.1 b.2 :=
    fun b hb ↦ apart_symm (apart_of_notIn (I1.bheld.pos b (hthB b hb)) (by omega)
      (I1.bheld.live b (hthB b hb)).2.2 fun j hj hin ↦
        src_not_stack (hsub.1 _ (SegWalk.inRange_of_lt _ hj)) (I1.src hP (hthB b hb) hin))
  have hpre : GrowOnePreFor 4 c.rt c.S s.σ th st1.data := by
    rw [GrowOnePreFor, hrdi]
    refine ⟨(by call_rule I1.df), hrpre, hraw1, hcap63, fun b hb ↦ I1.bheld.live b (hthB b hb), ⟨fun r hr ↦ ?_,
      List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨hstk_th, ?_⟩⟩⟩,
      fun q ⟨r, hr, hq⟩ ↦ ?_, fun l hl j hj hin ↦ ?_⟩
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact hnw32
      · exact Calib.frame_noWrap hrpre.1
      · exact (I1.bheld.live r (hthB r hr)).2.2
    · rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart stackRegion
        rw [hsrN, hF32N]
        omega
      · exact apart_symm' (apart_sub_right (o := 32) (k := 16)
          (apart_symm' (I1.off_held hP (hthB r hr)).2.2.1) hP.base.frameNw (by decide) (by decide))
    · rcases VecHdr.block_cases th 4 with h0 | ⟨o, h0⟩ <;> rw [h0]
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
    · rw [List.mem_singleton.mp hr] at hq
      exact (I1.stack_off hP (hF32 q hq)).1
    · exact hP.1.rt.2.2.2.2.2 l hl j hj (hF32 _ hin)
  refine call_leafS (env := env) (Stp := AllocAbort) hpc1 (hgo s.σ th)
    ⟨hpre, by unfold GrowFits; omega⟩
    (fun st2 hpc2 hrsp2 hQ ↦ ?_) fun st' h ↦ .done _ (.inr h)
  obtain ⟨σ', h', hrp, hraw2, hcap', h63', -, -, hbytes, hlive, hmv, hno, -, -, hdf2⟩ := hQ
  rw [hrdi] at hrp hraw2 hno
  have hcap'0 : h'.cap ≠ 0 := fun h0 ↦ by
    have : h'.cap.toNat = 0 := by rw [h0]; rfl
    omega
  have hblk' : h'.block 4 = [(h'.ptr, 4 * h'.cap.toNat)] := VecHdr.block_of_ne hcap'0
  rw [hblk'] at hlive hmv
  have I2 := I1.grown hP hrsp1 (VecHdr.block_cases th 4) hrp (by rw [hlive]; rfl)
    (by
      rcases hmv with h' | h'
      · exact .inl (by rw [← h']; exact List.mem_singleton_self _)
      · exact .inr (h' _ (List.mem_singleton_self _)))
    hno (by dsimp only; omega) hdf2
  have I2' : SInv c { s with σ := σ' } (h'.block 4 ++ mh.block 4) st2.data := by
    rw [hblk']; exact I2
  -- What the call keeps: the frame but the `RawVecInner`, and the moved `Vec`'s block.
  have hfr : Frame c.rt s.σ σ' (scratch st1.data c.S) _ st1.data st2.data := Frame.of_postRel hrp fun _ ↦ .inr
  have callF : ∀ o, 8 ≤ o → o < frameBytes → (o < 32 ∨ 48 ≤ o) →
      st2.data.dmem.get? (c.F + BitVec.ofNat 64 o) = st1.data.dmem.get? (c.F + BitVec.ofNat 64 o) := by
    intro o h8 ho hno'
    have hq : InRange c.F frameBytes (c.F + BitVec.ofNat 64 o) := SegWalk.inRange_of_lt _ ho
    have hqN : (c.F + BitVec.ofNat 64 o).toNat = c.F.toNat + o := toNat_add_of_lt (by omega)
    have hsr := hP.frame_in hq
    refine hfr.get_eq (I1.stack_off hP hsr).1 (fun hs ↦ ?_) (fun hg ↦ ?_)
      ((I1.base hP).frame o ho)
    · rw [scratch_iff hSle, hqN, hrsp1] at hs; omega
    · rcases hg with hg | ⟨b, hb, hqb⟩
      · rw [Sym.inRange_iff (by omega), hqN, hF32N] at hg; omega
      · exact src_not_stack hsr (I1.src hP (hthB b hb) hqb)
  have fword : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ frameBytes → (o + n ≤ 32 ∨ 48 ≤ o) →
      WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) n v →
      WordAt st2.data.dmem (c.F + BitVec.ofNat 64 o) n v := fun h8 hon hlo hw ↦
    WordAt.of_agree hw fun j hj ↦ by
      rw [addr_add]; exact callF _ (by omega) (by omega) (by omega)
  have hmhC : ∀ q, InRegions (mh.block 4) q → st2.data.dmem.get? q = st1.data.dmem.get? q := by
    rintro q ⟨b, hb, hqb⟩
    have hbT : b ∈ th.block 4 ++ mh.block 4 := List.mem_append_right _ hb
    have hbB : b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) := List.mem_append_right _ hbT
    have hsrc := I1.src hP hbB hqb
    have hoffb := I1.off_held hP hbB
    refine hfr.get_eq (not_own_of_live I1.step.frame.2.2.1 (I1.tmpLive b hbT).1 hqb) (fun hs ↦ src_not_stack
      (hsub.1 _ (scratchRet_of_scratch hs)) hsrc) (fun hg ↦ ?_) (isSome_of_mapped' hoffb.1 hqb)
    rcases hg with hg | ⟨b', hb', hqb'⟩
    · exact src_not_stack (hF32 q hg) hsrc
    · have hap := (List.pairwise_append.mp I1.tmpApart).2.2 b' hb' b hb
      exact not_inRange_of_apart' (I1.off_held hP (hthB b' hb')).2.1 hoffb.2.1 hap hqb' hqb
  -- Back at `188`: `wGrew` writes the new pointer to the frame's `16`.
  have hsv := hrp.1
  have hrsp2' : rspOf st2.data = c.F + 8#64 := by rw [hrsp2, hrsp1]
  have hr122 : reg st2.data .r12 = c.ma := (hsv.1 .r12 rfl).trans hr121
  have hr152 : reg st2.data .r15 = c.vp := (hsv.1 .r15 rfl).trans hr151
  have hkr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], calleeSaved r = true →
      reg st2.data r = reg st.data r := fun r hr hc ↦
    (hsv.1 r hc).trans (leaf_keep hm1 hk2 hr)
  let env3 := senv c.F c.ma c.vp st2.data [] []
  have hwf3 : env3.WFRo := I2'.wf0 hP
  have hm3 : Match env3 plainS st2.data := match_body trivial trivial hrsp2' hr122 hr152 trivial trivial
  obtain ⟨hb3, hrax3, hk3, hmem3⟩ := wGrew_S0
  have hraw2' : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 40) 8 h'.ptr.toNat := by
    have := hraw2.2
    rwa [show c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl] at this
  have hptr3 : (Sym.load 0 40 8).eval env3 = h'.ptr := eval_load8 hraw2'
  refine walk_then hp wGrew_eq hwf3 (by simp [AllOf, Stop.RetOk]) hpc2 hm3
    ⟨fun st3 ⟨hm4, _, hpc3⟩ ↦ ?_, trivial⟩
  have hw16 : ∀ w ∈ wGrew.S0.mem, w.r = 0 ∧ w.off = 16 ∧ w.n = 8 := fun w hw ↦ by
    rw [hmem3, List.mem_singleton] at hw; subst hw; exact ⟨rfl, rfl, rfl⟩
  have I3 : SInv c { s with σ := σ' } (h'.block 4 ++ mh.block 4) st3.data :=
    I2'.leaf hP hwf3 rfl rfl hm4 (fun w hw ↦ .inl ⟨(hw16 w hw).1, by
      rw [(hw16 w hw).2.1, (hw16 w hw).2.2]; decide⟩) (hm4.df.trans hdf2)
  have gword : ∀ {o n v : Nat}, o + n ≤ frameBytes → (o + n ≤ 16 ∨ 24 ≤ o) →
      WordAt st2.data.dmem (c.F + BitVec.ofNat 64 o) n v →
      WordAt st3.data.dmem (c.F + BitVec.ofNat 64 o) n v := fun hon ho hw ↦
    word_kept (r := 0) hm4 rfl hon (fun w hw' _ ↦ by
      rw [(hw16 w hw').2.1, (hw16 w hw').2.2]; omega) hw
  have offF : ∀ q, ¬ InRange c.F frameBytes q → st3.data.dmem.get? q = st2.data.dmem.get? q :=
    fun q hq ↦ leaf_off_frame hm4 hwf3 rfl (fun w hw ↦ ⟨(hw16 w hw).1, by
      rw [(hw16 w hw).2.1, (hw16 w hw).2.2]; decide⟩) hq
  -- The frame's bytes the three steps keep.
  have B3 : ∀ o, 8 ≤ o → o < frameBytes → (o < 16 ∨ (24 ≤ o ∧ o < 32) ∨ 48 ≤ o) →
      st3.data.dmem.get? (c.F + BitVec.ofNat 64 o) = st.data.dmem.get? (c.F + BitVec.ofNat 64 o) := by
    intro o h8 ho hlo
    have h23 : st3.data.dmem.get? (c.F + BitVec.ofNat 64 o) =
        st2.data.dmem.get? (c.F + BitVec.ofNat 64 o) := by
      rw [hm4.mem 0 c.F frameBytes rfl o ho, memByte, findWrite_none fun w hw _ ↦ by
        rw [(hw16 w hw).2.1, (hw16 w hw).2.2]; omega]
      rfl
    rw [h23, callF o h8 ho (by omega), hA1 o h8 ho]
  have W3 : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ frameBytes →
      (o + n ≤ 16 ∨ (24 ≤ o ∧ o + n ≤ 32) ∨ 48 ≤ o) →
      WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) n v →
      WordAt st3.data.dmem (c.F + BitVec.ofNat 64 o) n v := fun h8 hon ho hw ↦
    WordAt.of_agree hw fun j hj ↦ by rw [addr_add]; exact B3 _ (by omega) (by omega) (by omega)
  -- The stack, in the new block.
  have hnewB : (h'.ptr, 4 * h'.cap.toNat) ∈ h'.block 4 := by rw [hblk']; exact List.mem_singleton_self _
  have hnwN : NoWrap h'.ptr (4 * h'.cap.toNat) :=
    (I3.off_held hP (List.mem_append_right _ (List.mem_append_left _ hnewB))).2.1
  have hapN : Apart c.F frameBytes h'.ptr (4 * h'.cap.toNat) :=
    (I3.off_held hP (List.mem_append_right _ (List.mem_append_left _ hnewB))).2.2.1
  have hstk3 : TodoAt c h' todo st3.data.dmem := by
    have e40 : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    refine ⟨⟨⟨gword (o := 32) (by decide) (by decide) hraw2.1, by
        rw [e40]; exact gword (by decide) (by decide) hraw2'⟩, by omega, h63', fun j hj ↦ ?_⟩, ?_⟩
    · -- The old word `j`, moved by `grow_one`.
      have hw0 := E.stack.1.2.2.2 j hj
      have hw1 : WordAt st1.data.dmem (th.ptr + BitVec.ofNat 64 (4 * j)) 4
          (todo.reverse[j]'(by simpa using hj)) :=
        vec_word hj hlenc (fun q hq ↦ hT1 q (by
          obtain ⟨b, hb, hqb⟩ := hq; exact ⟨b, List.mem_append_left _ hb, hqb⟩)) hw0
      refine WordAt.moved hw1 fun t ht ↦ ?_
      rw [offF _ fun hin ↦ not_inRange_of_apart' hP.base.frameNw hnwN hapN hin (by
        rw [addr_add]; exact SegWalk.inRange_of_lt _ (by omega))]
      have hjl : 4 * j + t < (NativeRustcX64.bytesOf st1.data.dmem th.ptr (4 * th.cap.toNat)).length := by
        unfold NativeRustcX64.bytesOf; rw [List.length_map, List.length_range]; omega
      have hb := hbytes (4 * j + t) hjl
      unfold NativeRustcX64.bytesOf at hb
      rw [addr_add, hb, addr_add]
      have hmap := hw1.1 t ht
      rw [addr_add] at hmap
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmap
      simp only [Std.ExtHashMap.get?_eq_getElem?] at hv ⊢
      simp [hv]
    · have := word_written (r := 0) hm4 rfl (o := 16) (by decide) (v := .load 0 40 8) fun j hj ↦ by
        rw [hmem3]; simp [findWrite]; omega
      rwa [hptr3] at this
  have hmh3 : ∀ q, InRegions (mh.block 4) q → st3.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := hq
    have hbB : b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) :=
      List.mem_append_right _ (List.mem_append_right _ hb)
    rw [offF _ fun hin ↦ not_inRange_of_apart' hP.base.frameNw (I1.off_held hP hbB).2.1
      (I1.off_held hP hbB).2.2.1 hin hqb, hmhC q ⟨b, hb, hqb⟩,
      hT1 q ⟨b, List.mem_append_right _ hb, hqb⟩]
  have hkr3 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], calleeSaved r = true →
      reg st3.data r = reg st.data r := fun r hr hc ↦
    (leaf_keep hm4 hk3 (by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)).trans
      (hkr r hr hc)
  have E3 : Elem c { s with σ := σ' } h' todo mh ps i st3.data :=
    E.rebuild I3 (body_leaf hm4 hb3) ((hkr3 .rbp (by simp) rfl).trans E.rbp)
      (W3 (by decide) (by decide) (by decide) E.out)
      ⟨W3 (o := 96) (by decide) (by decide) (by decide) E.v.1,
        W3 (o := 88) (by decide) (by decide) (by decide) E.v.2.1,
        W3 (o := 80) (by decide) (by decide) (by decide) E.v.2.2⟩
      ⟨fun j hj ↦ W3 (by omega) (by unfold frameBytes; omega) (by omega) (E.saved.1 j hj),
        fun j hj ↦ (B3 (352 + j) (by omega) (by unfold frameBytes; omega) (by omega)).trans
          (E.saved.2 j hj)⟩
      (W3 (by decide) (by decide) (by decide) E.cap) (W3 (by decide) (by decide) (by decide) E.ptr)
      hstk3 E.cells hmh3 (hkr3 .rbx (by simp) rfl) (hkr3 .r13 (by simp) rfl)
  have hroom : todo.length < h'.cap.toNat := by omega
  refine (push_step hP hp _ todo p ps0 st3 ⟨hpc3, _, h', mh, ps, i, rfl, hrest, E3,
    (hkr3 .r14 (by simp) rfl).trans h14, (hm4.regs .rax _ hrax3).trans hptr3, hroom⟩).mono
    fun st' h' ↦ ?_
  simpa using h'

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
