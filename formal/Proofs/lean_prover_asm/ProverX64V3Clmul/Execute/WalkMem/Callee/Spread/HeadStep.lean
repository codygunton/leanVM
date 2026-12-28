module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Keep
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Loop
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Inner
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Spec

/-!
# `Mem::spread` (x86-64): the loop's head, the free and the end of an empty stack

- `top_step`: from the head (`29`, `wHead`) with a stack not empty, the pop (`34`), RAX the stack's
  pointer;
- `done_step`: from the head with an empty stack, `wHead` to `222`, `wOk`: `-1` at the result, then
  `ret` or the tail call of `free` of the stack's block (`fin_tail`);
- `free_step`: from the end of a pass's cells (`215`, `wFree`), `free` of the moved `Vec`'s block
  unless of capacity `0`, `wFreed` back to the head.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' free_call_off toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes)
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem ofNat_ne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at this
  simp at this
  omega

theorem eval_test (r : Reg64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)).eval env =
      (env.regs r == 0#64) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply]

theorem eval_eq_lit (x : Sym) (n : Nat) :
    (SBool.cmp .eq .W64 x (.lit n)).eval env = (x.eval env == BitVec.ofNat 64 n) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply]

/-- A word of 8 bytes loaded. -/
theorem eval_load8 {r o : Nat} {v : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v.toNat) : (Sym.load r o 8).eval env = v := by
  show env.load r o 8 = v
  rw [ProverAsm.Runtime.X64.Reserve.load_wordAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A GOT slot's function**, the slot region `r`'s first word. -/
theorem got_pc {r : Nat} {l : Label} (hb : env.base r = gotAddr l)
    (hw : WordAt env.mem0 (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) :
    Int64.ofBitVec ((Sym.load r 0 8).eval env) = Kraken.label! l := by
  rw [eval_load8 (o := 0) (by
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw),
    Int64.ofBitVec_toBitVec]

end

variable [Host] {c : SCtx} {k : Nat}

/-! ## The head -/

/-- The body's environment of a state of the invariant, no further region. -/
theorem SInv.wf0 {s : St} {tmp : List Region} {m : MachineData} (h : SInv c s tmp m) (hP : c.Pre)
    {ret : BitVec 64} : (senv c.F c.ma c.vp m [] [] (fun _ ↦ 0) ret).WFRo :=
  senv_wf (h.base hP) (fun _ he ↦ absurd he List.not_mem_nil) fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- **To the pop**: from the head with a stack not empty, the pop. -/
theorem top_step (hP : c.Pre) (hp : Placed code k) : TopStep c k := by
  rintro x p todo st ⟨hpc, s, th, rfl, H⟩
  let env := senv c.F c.ma c.vp st.data [] []
  have hwf : env.WFRo := H.inv.wf0 hP
  have hm : Match env plainS st.data :=
    match_body trivial trivial H.regs.1 H.regs.2.1 H.regs.2.2 trivial trivial
  obtain ⟨hb, hmem, hk, hrax⟩ := wHead_S0
  have hlen : (p :: todo).length < 2 ^ 64 := by
    have := H.stack.1.2.1; have := H.stack.1.2.2.1; have := th.cap.isLt; omega
  refine walk_then hp wHead hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · exfalso
    have hc := hc.1
    dsimp only at hc
    rw [eval_test] at hc
    have hr : env.regs .rbp = BitVec.ofNat 64 (p :: todo).length := H.rbp
    rw [hr, beq_iff_eq] at hc
    exact ofNat_ne_zero (by simp) hlen hc
  · have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hmem
    refine .done _ (.inl ⟨hpc1, s, th, rfl, ⟨H.inv.of_same hP hd hm1.df, body_leaf hm1 hb,
      (leaf_keep hm1 hk (List.mem_singleton_self _)).trans H.rbp, ?_, hd ▸ H.out, hd ▸ H.v,
      hd ▸ H.stack.1, hd ▸ H.saved, H.cells⟩⟩)
    exact (hm1.regs .rax _ hrax).trans (eval_load8 H.stack.2)

/-- **The end of an empty stack**: `-1` at the result, the stack's block freed. -/
theorem done_step (hP : c.Pre) (hp : Placed code k) (hfree : FreeSpec c.rt c.S) :
    Done c k (Post c) := by
  rintro x st ⟨hpc, s, th, rfl, H⟩
  let env := senv c.F c.ma c.vp st.data [] []
  have hwf : env.WFRo := H.inv.wf0 hP
  have hm : Match env plainS st.data :=
    match_body trivial trivial H.regs.1 H.regs.2.1 H.regs.2.2 trivial trivial
  obtain ⟨hb, hmem, hk, -⟩ := wHead_S0
  refine walk_then hp wHead hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  rotate_left
  · exfalso
    have hc := hc.1
    dsimp only at hc
    rw [eval_test] at hc
    have hr : env.regs .rbp = BitVec.ofNat 64 ([] : List Nat).length := H.rbp
    rw [hr] at hc
    exact absurd hc (by decide)
  -- At `222`.
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hmem
  have I1 : SInv c s (th.block 4) st1.data := H.inv.of_same hP hd hm1.df
  have hr1 := body_leaf hm1 hb
  have hgot : "free" ∈ runtimeSyms := by decide
  let env2 := senv c.F c.ma c.vp st1.data [(c.out, errBytes), (gotAddr "free", 8)] [4]
  have hwf2 : env2.WFRo := by
    refine senv_wf (I1.base hP) (fun e he ↦ ?_) fun i hi hro ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact I1.off_out hP
      · exact I1.off_got hP hgot
    · rcases i with _ | _ | i
      · obtain ⟨-, honw, -, hogot, -⟩ := hP.2.1
        refine ⟨apart_symm' hP.2.2.2.2.2.2.2.1, fun j hj hne ↦ ?_⟩
        rcases j with _ | _ | j
        · exact absurd rfl hne
        · exact apart_of_notIn (n := errBytes) (n' := 8) (by decide) (by decide) honw
            fun i hi ↦ hogot _ hgot i hi
        · simp at hj
      · exact absurd (List.mem_singleton_self 4) hro
      · simp at hi
  have hm2 : Match env2 outS st1.data :=
    match_body (sizes := [104, 8]) ⟨rfl, rfl, trivial⟩ trivial hr1.1 hr1.2.1 hr1.2.2
      ⟨senv_base (r := 1) rfl, trivial⟩ ⟨(eval_load8 (hd ▸ H.out)).trans (by
        show c.out = c.out + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]), trivial⟩
  have hcap : (Sym.load 0 32 8).eval env2 = th.cap := eval_load8 (by
    have := H.stack.1.1.1; rwa [← hd] at this)
  have hsaved : Saved0 c st1.data.dmem := hd ▸ H.saved
  -- The leaves: `-1` at the result, the pushed registers popped.
  have hok : ∀ (S : SState) (st2 : MachineState), Match env2 S st2.data →
      S.mem = [⟨3, 0, 8, .lit 18446744073709551615⟩] → st2.data.df = false →
      SInv c s (th.block 4) st2.data ∧ WordAt st2.data.dmem c.out 8 (2 ^ 64 - 1) ∧
        Saved0 c st2.data.dmem := fun S st2 hm3 hmem3 hdf ↦ by
    refine ⟨I1.leaf hP hwf2 rfl rfl hm3 (fun w hw ↦ ?_) hdf, ?_, ?_⟩
    · rw [hmem3, List.mem_singleton] at hw
      subst hw
      exact .inr ⟨c.out, errBytes, rfl, by decide, fun q hq ↦ .inr hq⟩
    · have := word_written hm3 (r := 3) (o := 0) (v := .lit 18446744073709551615) rfl (by decide)
        fun i hi ↦ by
        rw [hmem3]
        simp [findWrite, hi]
      have e : ((Sym.lit 18446744073709551615).eval env2).toNat = 2 ^ 64 - 1 := rfl
      rwa [show c.out + BitVec.ofNat 64 0 = c.out from BitVec.add_zero _, e] at this
    · exact Saved0.kept hm3 rfl (fun w hw hr ↦ by
        rw [hmem3, List.mem_singleton] at hw; subst hw; exact absurd hr (by decide)) hsaved
  obtain ⟨hp0, hrsp0, hmem0⟩ := wOk_S0
  obtain ⟨hp1, hrsp1, hrdi1, hmem1⟩ := wOk_S1
  refine walk_then hp wOk hwf2 (by simp [AllOf, Stop.RetOk]) hpc1 hm2
    ⟨fun st2 ⟨hm3, hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm3, hc, hpc2⟩ ↦ ?_, trivial⟩
  · -- No block: `ret`.
    have hc := hc.1
    dsimp only at hc
    rw [eval_eq_lit, hcap, beq_iff_eq] at hc
    have hblk : th.block 4 = [] := VecHdr.block_of_eq hc
    obtain ⟨I2, hw, hs2⟩ := hok _ st2 hm3 hmem0 (hm3.df.trans (hm1.df.trans H.inv.df))
    rw [hblk] at I2
    refine .done _ (.inl ⟨hpc2.trans (load_ret_entry hP rfl hsaved), ?_, I2.post
      (pops_saved hm3 rfl hsaved hp0) hw⟩)
    show st2.data.regs.get64 .rsp = _
    rw [leaf_ptr hm3 hrsp0]
    show c.F + BitVec.ofInt 64 360 = _
    rw [show BitVec.ofInt 64 360 = BitVec.ofNat 64 (352 + 8) from rfl, c.F_add]
  · -- The stack's block: the tail call of `free`.
    have hc := hc.1
    dsimp only at hc
    rw [eval_eq_lit, hcap] at hc
    have hc : th.cap ≠ 0 := by simpa using hc
    obtain ⟨I2, hw, hs2⟩ := hok _ st2 hm3 hmem1 (hm3.df.trans (hm1.df.trans H.inv.df))
    have hblk : th.block 4 = [(th.ptr, 4 * th.cap.toNat)] := VecHdr.block_of_ne hc
    have hrdi : reg st2.data .rdi = th.ptr := (hm3.regs .rdi _ hrdi1).trans (eval_load8 (by
      have := H.stack.1.1.2
      rw [← hd, BitVec.add_assoc] at this
      exact this))
    have hrsp : rspOf st2.data = rspOf c.m0 := by
      show st2.data.regs.get64 .rsp = _
      rw [leaf_ptr hm3 hrsp1]
      show c.F + BitVec.ofInt 64 352 = _
      rw [show BitVec.ofInt 64 352 = BitVec.ofNat 64 (352 + 0) from rfl, c.F_add]
      exact BitVec.add_zero _
    have hpc' : st2.pc = Kraken.label! "free" :=
      hpc2.trans (got_pc (senv_base (r := 1) rfl) ((I1.step.frame.2.2.2.2.2).1.1 _ hgot).1)
    have hb2 : (reg st2.data .rdi, 4 * th.cap.toNat) ∈ th.block 4 := by
      rw [hblk, hrdi]; exact List.mem_singleton_self _
    refine (fin_tail hP hfree I2 hpc' hrsp (pops_saved hm3 rfl hsaved hp1) hs2 hb2
      (ret := fun _ m' ↦ WordAt m'.dmem c.out 8 (2 ^ 64 - 1)) fun m' hag ↦ WordAt.of_agree hw fun i hi ↦ hag _ (inRange_of_lt _ (by
        unfold errBytes; omega))).mono fun st3 h3 ↦ .inl ?_
    rw [hblk, hrdi, List.erase_cons_head] at h3
    exact h3

/-! ## The free -/

/-- **The free**: from the end of a pass's cells, the moved `Vec`'s block freed unless of capacity
`0`, back at the head. -/
theorem free_step (hP : c.Pre) (hp : Placed code k) (hfree : FreeSpec c.rt c.S) : Free c k := by
  rintro x todo st ⟨hpc, s, th, mh, ps, i, rfl, -, E⟩
  simp only [↓reduceIte] at hpc
  have hgot : "free" ∈ runtimeSyms := by decide
  let env := senv c.F c.ma c.vp st.data [(gotAddr "free", 8)] [3] (fun _ ↦ 0)
    (Host.addrOf (k + 221)).toBitVec
  have hwf : env.WFRo := senv_wf (E.inv.base hP) (fun e he ↦ by
      rw [List.mem_singleton.mp he]; exact E.inv.off_got hP hgot) fun i hi hro ↦ by
    rcases i with _ | i
    · exact absurd (List.mem_singleton_self 3) hro
    · simp at hi
  have hm : Match env freeS st.data := match_body (sizes := [8]) ⟨rfl, trivial⟩ trivial E.regs.1
    E.regs.2.1 E.regs.2.2 ⟨senv_base (r := 0) rfl, trivial⟩ trivial
  have hcapv : (Sym.load 0 8 8).eval env = mh.cap := eval_load8 E.cap
  obtain ⟨hb0, hmem0, hk0⟩ := wFree_S0
  obtain ⟨hrsp1, hr121, hr151, hrdi1, hk1, hmem1⟩ := wFree_S1
  refine walk_then hp wFree hwf ⟨trivial, rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- No block.
    have hc := hc.1
    dsimp only at hc
    rw [eval_eq_lit, hcapv] at hc
    have hc : mh.cap = 0 := by simpa using hc
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hmem0
    have hblk : mh.block 4 = [] := VecHdr.block_of_eq hc
    have I1 := E.inv.of_same hP hd hm1.df
    rw [hblk, List.append_nil] at I1
    exact .done _ (.inl ⟨hpc1, s, th, rfl, ⟨I1, body_leaf hm1 hb0,
      (leaf_keep hm1 hk0 (List.mem_singleton_self _)).trans E.rbp, hd ▸ E.out, hd ▸ E.v,
      hd ▸ E.stack, hd ▸ E.saved, E.cells⟩⟩)
  -- `free` of the moved `Vec`'s block.
  have hc := hc.1
  dsimp only at hc
  rw [eval_eq_lit, hcapv] at hc
  have hc : mh.cap ≠ 0 := by simpa using hc
  have hblk : mh.block 4 = [(mh.ptr, 4 * mh.cap.toNat)] := VecHdr.block_of_ne hc
  have I1 : SInv c s (th.block 4 ++ mh.block 4) st1.data := E.inv.leaf hP hwf rfl rfl hm1
    (fun w hw ↦ by rw [hmem1, List.mem_singleton] at hw; subst hw; exact .inl ⟨rfl, by decide⟩)
    (hm1.df.trans E.inv.df)
  have hrsp1' : rspOf st1.data = c.F := by
    show st1.data.regs.get64 .rsp = _
    rw [leaf_ptr hm1 hrsp1]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = mh.ptr := (hm1.regs .rdi _ hrdi1).trans (eval_load8 E.ptr)
  have hpcf : st1.pc = Kraken.label! "free" := hpc1.1.trans
    (got_pc (senv_base (r := 0) rfl) ((E.inv.step.frame.2.2.2.2.2).1.1 _ hgot).1)
  have hF0 := hP.F_toNat
  have hT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hsub := hP.within (m := st1.data) (by rw [hrsp1']; omega) (by rw [hrsp1']; omega)
  have hpre := I1.rtPre hP (by rw [hrsp1']; omega) (by rw [hrsp1']; omega) hsub.1
  have hbm : (mh.ptr, 4 * mh.cap.toNat) ∈ th.block 4 ++ mh.block 4 :=
    List.mem_append_right _ (by rw [hblk]; exact List.mem_singleton_self _)
  obtain ⟨hbl, hbpos, -⟩ := I1.tmpLive _ hbm
  refine free_call_off hfree hpcf hpre I1.df (by rw [hrdi]; exact hbl)
    (fun i hi hs ↦ src_not_stack (hsub.1 _ hs) (I1.src hP (List.mem_append_right _ hbm)
      (by rw [hrdi]; exact inRange_of_lt _ hi)))
    fun st2 σ' hpc2 hrsp2 hsv2 hdf2 hF hl _ ↦ ?_
  rw [hrdi] at hF hl
  have I2 := I1.free hP hsub.1 hsub.2 hbm ⟨⟨hsv2, hF.1⟩, hF.2⟩ hl hdf2
  have hap : ∀ b ∈ th.block 4, Apart b.1 b.2 mh.ptr (4 * mh.cap.toNat) := fun b hb ↦
    (List.pairwise_append.mp I1.tmpApart).2.2 b hb _ (by rw [hblk]; exact List.mem_singleton_self _)
  have hnot : (mh.ptr, 4 * mh.cap.toNat) ∉ th.block 4 := fun hin ↦ by
    have := hap _ hin
    dsimp only [Apart] at this
    omega
  rw [List.erase_append_right _ hnot, hblk, List.erase_cons_head, List.append_nil] at I2
  -- The frame and the stack's block, kept.
  have hG : ∀ q, InRange mh.ptr (4 * mh.cap.toNat) q → ¬ scratchRet c.m0 c.T q := fun q hq hs ↦
    src_not_stack hs (I1.src hP (List.mem_append_right _ hbm) hq)
  have hA1 : FrameAgree c 8 st.data.dmem st1.data.dmem := leaf_frameAgree hm1 rfl fun w hw _ ↦ by
    rw [hmem1, List.mem_singleton] at hw; subst hw; decide
  have hA2 : FrameAgree c 0 st1.data.dmem st2.data.dmem := I1.call_frameAgree hP hF hG
    (by rw [hrsp1']; omega) (by rw [hrsp1']; exact (BitVec.add_zero _).symm) (by decide)
  have hA := hA1.trans (hA2.mono (by decide))
  have hagT : ∀ q, InRegions (th.block 4) q → st2.data.dmem.get? q = st.data.dmem.get? q := by
    rintro q ⟨b, hb, hqb⟩
    have hbt : b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) :=
      List.mem_append_right _ (List.mem_append_left _ hb)
    have hnwb := (I1.off_held hP hbt).2.1
    have hnwm := (I1.off_held hP (List.mem_append_right _ hbm)).2.1
    rw [I1.call_own hP hF hsub.2 (.inl ⟨b, List.mem_append_left _ hb, hqb⟩)
      (not_inRange_of_apart' hnwb hnwm (hap b hb) hqb),
      leaf_off_frame hm1 hwf rfl (fun w hw ↦ by
        rw [hmem1, List.mem_singleton] at hw; subst hw; exact ⟨rfl, by decide⟩)
        fun hf ↦ src_not_stack (hP.frame_in hf) (I1.src hP hbt hqb)]
    rfl
  -- Back at the head.
  have hrsp2' : rspOf st2.data = c.F + 8#64 := by rw [hrsp2, hrsp1']
  have hr12 : reg st2.data .r12 = c.ma := (hsv2 .r12 rfl).trans ((leaf_ptr hm1 hr121).trans
    (by rw [senv_base1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]))
  have hr15 : reg st2.data .r15 = c.vp := (hsv2 .r15 rfl).trans ((leaf_ptr hm1 hr151).trans
    (by rw [senv_base2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]))
  have hrbp : reg st2.data .rbp = BitVec.ofNat 64 todo.length :=
    (hsv2 .rbp rfl).trans ((leaf_keep hm1 hk1 (List.mem_singleton_self _)).trans E.rbp)
  let env3 := senv c.F c.ma c.vp st2.data [] []
  have hwf3 : env3.WFRo := I2.wf0 hP
  have hm3 : Match env3 plainS st2.data := match_body trivial trivial hrsp2' hr12 hr15 trivial trivial
  obtain ⟨hb3, hmem3, hk3⟩ := wFreed_S0
  refine walk_then hp wFreed hwf3 (by simp [AllOf, Stop.RetOk]) (hpc2.trans hpc1.2) hm3
    ⟨fun st3 ⟨hm4, _, hpc3⟩ ↦ ?_, trivial⟩
  have hd3 : st3.data.dmem = st2.data.dmem := hm4.dmem_eq_ro hwf3 hmem3
  have hA' : FrameAgree c 8 st.data.dmem st3.data.dmem := hA.trans (FrameAgree.of_eq hd3)
  exact .done _ (.inl ⟨hpc3, { s with σ := σ' }, th, rfl, ⟨I2.of_same hP hd3 hm4.df,
    body_leaf hm4 hb3, (leaf_keep hm4 hk3 (List.mem_singleton_self _)).trans hrbp,
    hA'.word (o := 56) (by decide) (by decide) E.out, E.v.agree hA' (by decide),
    E.stack.agree hA' (by decide) fun q hq ↦ by rw [hd3]; exact hagT q hq,
    E.saved.agree hA' (by decide), E.cells⟩⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
