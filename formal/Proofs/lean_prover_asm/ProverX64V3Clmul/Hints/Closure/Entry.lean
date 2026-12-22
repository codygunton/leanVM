module

public import ProverX64V3Clmul.Hints.Closure.Calls

/-!
# `TABLE`'s closure: the entry

- `LAt`: a state in the loop after the exponents below `j`: RSP at the locals, `27` at RSP `0`, the
  slot `0`, the local `GPow` holding `tAt j` in the blocks handed out.
- `CCarry.agree_g`: the slot and `TABLE` kept across a call that does not give them.
- `blk_step`: a block that writes only the locals below `hi`.
- `entry_step`: `b0` (the pushes, the slot taken; `unwrap_failed` on `0`), `b1` (`GPow::new`),
  `b2` (the loop's constants): at the loop's head `b11` with `j = 0`, or a stop.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim not_inRange_of_apart apart_of_pred
  run_blk wordAt_write load_word callS_then alignAt_eval)
open ProverX64V3Clmul.Hints.NewProof (handed_mono)

@[expose] public section

/-- The registers along the loop: the `GPow` in RBX, the mix's multiplier in RBP, the `index` in
R12, `TABLE` in R14. -/
structure LRegs [Kraken.Labels] (c : CCall) (d : MachineData) : Prop where
  rbx : reg d .rbx = c.loc
  rbp : reg d .rbp = FindProof.mixMul
  r12 : reg d .r12 = c.idx
  r14 : reg d .r14 = c.tab

variable [Host]

/-- **In the loop** at the block at offset `o`, the exponents below `j` announced. -/
structure LAt (k : Nat) (c : CCall) (j o : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  rsp : rspOf st.data = c.base + 8#64
  df : st.data.df = false
  regs : LRegs c st.data
  w27 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 8) 8 27
  slot0 : WordAt st.data.dmem c.slot 8 0
  carry : ∃ σ h, CCarry c σ (h.blocks (tAt j)) st.data ∧ GPowAt st.data.dmem c.loc h (tAt j)

end

public section

variable [Kraken.Labels] {c : CCall}

namespace CCarry

variable {σ : RtState} {B : List Region} {d : MachineData}

/-- **The slot and `TABLE` kept across a call** from the frame's base that does not give them. -/
theorem agree_g (C : CCtx c) (cr : CCarry c σ B d) (hr : rspOf d = c.base) {σ' : RtState}
    {d' : MachineData} {G : BitVec 64 → Prop} (hpost : RtPost c.rt c.S σ σ' G d d') {q : BitVec 64}
    (hq : Gc c q) (hG : ¬ G q) : d'.dmem.get? q = d.dmem.get? q := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1376 := by rw [hr, hb]
  refine hpost.2.2.2.1 q fun h ↦ ?_
  rcases h with h | h | h | h
  · exact cr.g_not_own C hq h
  · rw [scratch_iff (by omega), hrd] at h
    exact C.g_not_stk hq (by rw [C.stk_iff]; omega)
  · exact hG h
  · rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact not_isNone_of_isSome (cr.fr.1 _ (C.heap.2.1 i hi)) h
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      exact not_isNone_of_isSome
        (cr.fr.1 _ (C.tab_map i (by simp only [giantOff, tableBytes] at hi ⊢; omega))) h

end CCarry

/-- **A block that writes only the locals below `hi`** (region 0 the frame): the run keeps what it
kept, memory changed only there. -/
theorem blk_step (C : CCtx c) {σ : RtState} {B : List Region} {d : MachineData}
    (cr : CCarry c σ B d) {env : Env} {S : SState} {d' : MachineData} (hm : Match env S d')
    (hwf : env.WF) (hm0 : env.mem0 = d.dmem) (hb0 : env.regions[0]? = some (c.base, 1384))
    {hi : Nat} (hhi : hi ≤ 1328) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ hi) :
    CCarry c σ B d' ∧ ∀ q, ¬ (c.base.toNat ≤ q.toNat ∧ q.toNat < c.base.toNat + hi) →
      d'.dmem.get? q = d.dmem.get? q := by
  have hag : ∀ q, ¬ (c.base.toNat ≤ q.toNat ∧ q.toNat < c.base.toNat + hi) →
      d'.dmem.get? q = d.dmem.get? q := fun q hq ↦ by
    rw [← hm0]
    refine hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hbw, e1, e2⟩ ↦ ?_
    obtain ⟨hr, hn⟩ := hw w hw'
    rw [hr, hb0] at hbw
    cases hbw
    exact hq ⟨by omega, by omega⟩
  have hb := C.base_toNat; have := C.T; have := C.top; have := c.N_eq
  refine ⟨cr.write C (fun q h ↦ ?_) fun q hq ↦ hag q fun h ↦ hq (.inl ?_), hag⟩
  · have := hm.kept hwf q
    rw [hm0] at this
    exact this h
  · rw [C.inLoc_iff]; omega

theorem ptr_eval {d : MachineData} {rs : List (BitVec 64 × Nat)} {v : Nat → BitVec 64}
    {ret : BitVec 64} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (Env.ofMachine d ((c.base, 1384) :: rs) v ret) =
      c.base + BitVec.ofNat 64 o := by
  show c.base + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

theorem base_align (C : CCtx c) {o : Nat} (ho : o % 16 = 8) (ho' : o < 1384) :
    (c.base + BitVec.ofNat 64 o).toNat % 16 = 0 := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat; have := c.N_eq; have := C.align
  rw [(frame_byte C ho').2]
  omega

end

/-! ## The entry -/

public section

variable [Host] {k : Nat} {c : CCall}

/-- **From the entry to the loop's head `b11`**, `j = 0`, or a stop. -/
theorem entry_step (hp : Placed code k) (hdk : DfKept) (C : CCtx c) (hnew : GPowNewSpec c.rt c.U)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b0Offset)) (hst : st.data = c.m0) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ LAt k c 0 b11Offset st') st := by
  obtain ⟨st0, pc0⟩ := st
  simp only at hpc hst
  subst hst hpc
  have hT := C.T; have htop := C.top; have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hs := ProverX64V3Clmul.Runtime.StackOk.mono C.rtpre.1 (S' := closureFrame)
    (by simp only [closureFrame]; omega)
  have hdisj := C.disjAll
  set dw := reg c.m0 .rdi with hdw
  have hnw : ∀ r ∈ [stackRegion c.m0 c.N, (dw, 8), (c.slot, 8), (c.tab, tableBytes)],
      NoWrap r.1 r.2 := hdisj.1
  have hp4 := hdisj.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hp4
  obtain ⟨⟨hsd, hss, -⟩, ⟨hds, -⟩, -⟩ := hp4
  have hdnw : NoWrap dw 8 := hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsnw := C.slot_noWrap
  have hstk := C.stk_toNat
  have hsN : (stackRegion c.m0 c.N).2 = c.N + 8 := rfl
  -- `b0`: the pushes, the slot.
  let env0 := Env.ofMachine c.m0 [(c.base, 1384), (dw, 8), (c.slot, 8)] (fun _ ↦ 0) 0
  have hwf0 : env0.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hs.2.2 i hi, by show c.base.toNat + 1384 ≤ 2 ^ 64; omega⟩,
      ⟨C.data_w.1, hdnw⟩, ⟨C.heap.2.1, hsnw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · unfold Apart at hsd ⊢; rw [hstk, hsN] at hsd; dsimp only at hsd ⊢; omega
      · unfold Apart at hss ⊢; rw [hstk, hsN] at hss; dsimp only at hss ⊢; omega
    · rw [List.mem_singleton] at he; subst he; exact hds
  have hw0 : WordAt env0.mem0 (env0.base 1 + BitVec.ofNat 64 0) 8 c.slot.toNat := by
    rw [LogMissProof.add_zero']; exact C.data_w
  have hw2 : WordAt env0.mem0 (env0.base 2 + BitVec.ofNat 64 0) 8 c.tab.toNat := by
    rw [LogMissProof.add_zero']; exact C.slot_w
  have hl1 : env0.load 1 0 8 = c.slot :=
    (load_word hw0).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hl2 : env0.load 2 0 8 = c.tab :=
    (load_word hw2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hm0 : Match env0 entS c.m0 :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨by
        show rspOf c.m0 = c.base + BitVec.ofInt 64 ((1376 : Nat) : Int)
        rw [BitVec.ofInt_natCast]
        exact (frame_add (m0 := c.m0) 1376 0).trans (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) |>.symm,
       by
        show dw = dw + BitVec.ofInt 64 ((0 : Nat) : Int)
        rw [BitVec.ofInt_natCast, LogMissProof.add_zero'], trivial⟩
      trivial trivial ⟨by
        show env0.load 1 0 8 = c.slot + BitVec.ofInt 64 0
        rw [hl1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
  refine run_blk hdk (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0.run hwf0
    (fun _ h ↦ by rw [q0_exit] at h; cases h) rfl hm0 fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk] at hpc1
  obtain ⟨hrsp1, hr141, hkr1⟩ := q0_regs
  have ersp1 : rspOf st1.data = c.base + 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]
    exact ptr_eval (rs := [(dw, 8), (c.slot, 8)]) 8
  have er141 : reg st1.data .r14 = c.tab := (hm1.regs _ _ hr141).trans hl2
  have hk1 : Kept c.m0.dmem st1.data.dmem := hm1.kept hwf0
  have e1328 : (c.base + BitVec.ofNat 64 1328).toNat = c.base.toNat + 1328 := toNat_add_of_lt (by omega)
  have hpush : ∀ q, InRange (c.base + BitVec.ofNat 64 1328) 48 q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1328] at hq
    rw [C.scr_iff]; omega
  have hso1 : SameOutside c.m0.dmem st1.data.dmem
      (fun q ↦ InRange (c.base + BitVec.ofNat 64 1328) 48 q ∨ InRange c.slot 8 q) := by
    intro q hq
    refine hm1.get?_mem0 hwf0 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q0_mem] at hw
    unfold NoWrap at hsnw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> simp only at h1 h2
    · right; rw [ProverX64V3Clmul.Runtime.inRange_iff hsnw]; omega
    all_goals left; rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1328]; omega
  have hfr1 := (IndexNewProof.Frame.ext (Frame.refl C.rtpre (W := fun _ ↦ False) (G := fun _ ↦ False))
    hk1 hso1 (fun q hq ↦ hq.elim (fun hq ↦ C.rtpre.2.2.2.1 q
        (ExtendProof.scratchRet_of_scratch (hpush q hq)))
      fun hq ↦ C.heap.2.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩)
    fun l hl i hi hq ↦ hq.elim (fun hq ↦ C.rtpre.2.2.2.2.2 l hl i hi
        (ExtendProof.scratchRet_of_scratch (hpush _ hq)))
      (C.heap.2.2.2.2 l hl i hi)).mono (W' := Wn c) (G' := fun _ ↦ False)
    (fun q hq ↦ hq.elim False.elim fun hq ↦ hq.elim (fun hq ↦ .inl (hpush q hq))
      fun hq ↦ .inr (.inr (.inl hq))) fun _ h ↦ h
  have cr1 : CCarry c c.σ0 [] st1.data := by
    refine ⟨hfr1, fun x hx ↦ ?_, fun j hj ↦ hso1 _ ?_, fun _ h ↦ absurd h List.not_mem_nil, C.disj0,
      fun b ↦ by simp, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
    · have hx' : x.1 + 8 ≤ 1384 := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact wordAt_write hm1 (r := 0) (o := x.1) rfl hx' (q0_saves x hx)
    · rw [show rspOf c.m0 + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (1376 + j) from
        (frame_add (m0 := c.m0) 1376 j).symm]
      unfold NoWrap at hsnw
      rintro (h | h)
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1328,
          toNat_add_of_lt (by omega)] at h
        omega
      · have hst : scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 (1376 + j)) := by
          rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
        exact C.g_not_stk (.inl h) hst
  have hslot1 : WordAt st1.data.dmem c.slot 8 0 := by
    have := wordAt_write hm1 (r := 2) (o := 0) rfl (by decide) q0_slot
    rwa [LogMissProof.add_zero'] at this
  have hrg1 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg st1.data r = reg c.m0 r :=
    fun r hr ↦ hm1.regs _ _ (hkr1 r hr)
  by_cases ht0 : c.tab = 0
  · -- `unwrap_failed`.
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)).eval env0 =
        true := by
      simp only [SBool.eval, Sym.eval, hl2, ht0, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        BitVec.and_self]
      rfl
    simp only [hc, ↓reduceIte] at hpc1
    rw [hp.label label_29_at, label_29_eq] at hpc1
    let ret25 := (Host.addrOf (k + b25Offset + b25.length)).toBitVec
    refine run_blk hdk (b25_in_code.trans hp.1 (List.cons_ne_nil _ _)) q25.run (frEnv_wf C cr1 ret25)
      (fun _ _ ↦ rfl) hpc1 (frEnv_match ersp1 ret25) fun st2 _ hpc2 _ ↦ .done _ (.inl ?_)
    rw [q25_exit] at hpc2
    exact ⟨unwrapSym, unwrap_stop, hpc2.1⟩
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)).eval env0 =
      false := by
    simp only [SBool.eval, Sym.eval, hl2, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne]
    exact ht0
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b1`: `GPow::new(GPow, 2^17 - 1)`.
  let ret1 := (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf1 := frEnv_wf C cr1 ret1
  refine run_blk hdk (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) q1.run hwf1 (fun _ _ ↦ rfl)
    (by rw [hpc1, Nat.add_assoc, b0_next]) (frEnv_match ersp1 ret1) fun st2 hm2 hpc2 hdf2 ↦ ?_
  rw [q1_exit] at hpc2
  obtain ⟨hrsp2, hrdi2, hrsi2, hrbx2, hkr2⟩ := q1_regs
  obtain ⟨cr2, ag2⟩ := blk_step C cr1 hm2 hwf1 rfl rfl (hi := 8) (by decide) fun w hw ↦ by
    rw [q1_mem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by decide⟩
  have ersp2 : rspOf st2.data = c.base :=
    (hm2.regs _ _ hrsp2).trans ((ptr_eval (rs := []) 0).trans (LogMissProof.add_zero' _))
  have erdi2 : reg st2.data .rdi = c.loc := (hm2.regs _ _ hrdi2).trans (ptr_eval (rs := []) 32)
  have ersi2 : reg st2.data .rsi = BitVec.ofNat 64 131071 := hm2.regs _ _ hrsi2
  have erbx2 : reg st2.data .rbx = c.loc := (hm2.regs _ _ hrbx2).trans (ptr_eval (rs := []) 32)
  have hslot2 : WordAt st2.data.dmem c.slot 8 0 := hslot1.of_agree fun i hi ↦ ag2 _ fun h ↦ by
    have hst : scratchRet c.m0 c.N (c.slot + BitVec.ofNat 64 i) := by
      rw [C.stk_iff]; omega
    exact C.g_not_stk (.inl (inRange_off0 hi)) hst
  have e : c.U + gpowNewFrame = c.S := rfl
  have hpre : GPowNewPre c.rt c.U c.σ0 st2.data := by
    unfold GPowNewPre
    rw [e, erdi2]
    refine ⟨cr2.rtPre C ersp2, hdf2.trans (hdf1.trans C.df0), by
        rw [ersp2, hb]; have := C.align; omega, cr2.consts C ersp2,
      cr2.heapOk C ersp2 (o := 32) (n := gpowBytes) (by decide) (by decide) (by decide)
        (List.nil_sublist _),
      cr2.constsOff C (o := 32) (n := gpowBytes) (by decide) (by decide) (L := [])
        fun _ h ↦ absurd h List.not_mem_nil⟩
  refine callS_then hpc2 (hnew c.σ0) hpre (fun st3 hpc3 hrsp3 hpost ↦ ?_)
    fun st' hs ↦ .done _ (.inl hs)
  unfold GPowNewPost at hpost
  rw [e, erdi2, ersi2] at hpost
  obtain ⟨hdf3, σ1, h, hrt, hown, hgp, hswap, hhand, hdj⟩ := hpost
  have ht : GPow.new (BitVec.ofNat 64 131071).toNat = tAt 0 := by rw [tAt_zero]; rfl
  rw [ht] at hgp hswap hhand hdj
  have hinv := (tAt_inv 0 (by decide)).1
  have hlive : BlocksLive σ1 st3.data.dmem (h.blocks (tAt 0)) := fun b hb' ↦
    have hl := (hswap b).2 (.inr hb')
    ⟨hl, (hrt.2.2.1.2.2 b hl).1, (hrt.2.2.1.2.2 b hl).2.1⟩
  have hinR : ∀ q, InRange c.loc gpowBytes q → InLoc c q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    have hi' : i < 648 := hi
    rw [add_off, C.inLoc_iff, (frame_byte C (j := 32 + i) (by omega)).2]
    omega
  have cr3 := cr2.call (P := []) (O := []) (N := h.blocks (tAt 0)) (Q := []) C ersp2 hrt
    (fun q hq ↦ .inl ⟨hinR q hq, hown q ⟨_, List.mem_singleton_self _, hq⟩⟩) (by simp) hlive
    (by simpa using hswap) (.inr fun b hb ↦ handed_mono (hhand b hb) fun _ h ↦ h.elim) hdj.2
    fun b hb ↦ LogMissProof.blocks_pos hgp hinv hb
  simp only [List.nil_append, List.append_nil] at cr3
  have hslot3 : WordAt st3.data.dmem c.slot 8 0 := hslot2.of_agree fun i hi ↦
    cr2.agree_g C ersp2 hrt (.inl (inRange_off0 hi)) fun hq ↦ by
      have hst : scratchRet c.m0 c.N (c.slot + BitVec.ofNat 64 i) := by
        have := hinR _ hq
        rw [C.inLoc_iff] at this
        rw [C.stk_iff]; omega
      exact C.g_not_stk (.inl (inRange_off0 hi)) hst
  have hsv := hrt.1.1
  have ersp3 : rspOf st3.data = c.base + 8#64 := by rw [hrsp3, ersp2]
  -- `b2`: `27` at RSP `0`, the loop's constants.
  let ret2 := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  let env2 := frEnv c st3.data ret2
  have hwf2 := frEnv_wf C cr3 ret2
  have hm2' : Match env2 frA st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨ersp3.trans (by simp [Sym.eval, Env.base_ofMachine_eq]), trivial⟩
      trivial ⟨alignAt_eval (base_align C (o := 8) (by decide) (by decide)), trivial⟩ trivial
  refine run_blk hdk (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) q2.run hwf2
    (fun _ h ↦ by rw [q2_exit] at h; cases h) (by rw [hpc3, Nat.add_assoc, b1_next]) hm2'
    fun st4 hm4 hpc4 hdf4 ↦ ?_
  rw [q2_exit] at hpc4
  simp only [PcOk, SBool.eval, ↓reduceIte] at hpc4
  obtain ⟨hrsp4, hrdx4, hrbp4, hr124, hkr4⟩ := q2_regs
  obtain ⟨cr4, ag4⟩ := blk_step C cr3 hm4 hwf2 rfl rfl (hi := 24) (by decide) fun w hw ↦ by
    rw [q2_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact ⟨rfl, by decide⟩
  have hw27 : WordAt st4.data.dmem (c.base + BitVec.ofNat 64 8) 8 27 :=
    wordAt_write hm4 (r := 0) (o := 8) rfl (by decide) q2_w
  have e4 : ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], reg st4.data r = reg st3.data r :=
    fun r hr ↦ hm4.regs _ _ (hkr4 r hr)
  refine .done _ (.inr ⟨hpc4.trans (by rw [hp.label label_3_at, label_3_eq]),
    (hm4.regs _ _ hrsp4).trans (ptr_eval (rs := []) 8),
    hdf4.trans (hdf3), ⟨?_, hm4.regs _ _ hrbp4, (hm4.regs _ _ hr124).trans ?_, ?_⟩,
    hw27, hslot3.of_agree fun i hi ↦ ag4 _ fun ⟨h1, h2⟩ ↦ ?_, σ1, h, cr4,
    hgp.of_agree fun q hq ↦ ag4 q fun ⟨h1, h2⟩ ↦ ?_⟩)
  · rw [e4 .rbx (by simp), show reg st3.data .rbx = st3.data.regs.get64 .rbx from rfl, hsv .rbx rfl]
    exact erbx2
  · exact (ptr_eval (rs := []) 56).trans (idx_eq c).symm
  · rw [e4 .r14 (by simp), show reg st3.data .r14 = st3.data.regs.get64 .r14 from rfl, hsv .r14 rfl]
    exact (hm2.regs _ _ (hkr2 .r14 (by simp))).trans er141
  · have hst : scratchRet c.m0 c.N (c.slot + BitVec.ofNat 64 i) := by
      rw [C.stk_iff]; omega
    exact C.g_not_stk (.inl (inRange_off0 hi)) hst
  · rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
      have hi' : i < 648 := hi
      rw [add_off, (frame_byte C (j := 32 + i) (by omega)).2] at h1 h2
      omega
    · exact cr3.blk_not_stk C hq (by rw [C.stk_iff]; omega)

end

end ProverX64V3Clmul.Hints.ClosureProof
