module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreErrConf
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Mem::spread` (x86-64): the error to the result, the moved `Vec` freed

`err_copy_step`: from `196` (`AtConf`), `wConf`: the error's tag word is not `-1` (its capacity is
below `2^63`), the error moved down the frame, to `238`; `wErr`: the error copied to `out`
(`NewErrAt.of_copy`), the moved `Vec` freed unless of capacity `0`: at `253` (`AtErrEnd`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' free_call_off toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (errBytes NewErrAt)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **At the error's end** (`253`): the invariant with the stack's and the error's blocks, the body's
registers, the stack and the pushes in the frame, the error at `out`. -/
def AtErrEnd [Host] (c : SCtx) (k : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 253) ∧ ∃ s th todo eb, SInv c s (th.block 4 ++ eb) st.data ∧
    BodyRegs c st.data ∧ TodoAt c th todo st.data.dmem ∧ Saved0 c st.data.dmem ∧
    (∀ b ∈ eb, b ∉ s.hm.blocks s.x) ∧
    ∃ f pc, NewErrAt st.data.dmem c.out f pc eb ∧
      WordAt c.m0.dmem (c.ma + 764#64) 4 pc ∧ ∀ i < 4, f i = some 0

end

public section

variable [Host] {c : SCtx} {k : Nat}

/-- **The error to the result, the moved `Vec` freed.** -/
theorem err_copy_step (hP : c.Pre) (hp : Placed code k) (hfree : FreeSpec c.rt c.S)
    {st : MachineState} (h : AtConf c k st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtErrEnd c k st' ∨ AllocAbort st') st := by
  obtain ⟨hpc, s, th, todo, mh, eb, f, pc, E, hnew, hpcw, hf0⟩ := h
  have hF0 := hP.F_toNat
  have hTT := hP.1.rt.1.1
  have e : c.T = c.S + 352 := rfl
  have hFnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  have hfb : frameBytes = 360 := rfl
  /- `wConf` (`196`). -/
  let env2 := senv c.F c.ma c.vp st.data [] []
  have hwf2 : env2.WFRo := E.inv.wf0 hP
  have hm2 : Match env2 plainS st.data :=
    match_body trivial trivial E.regs.1 E.regs.2.1 E.regs.2.2 trivial trivial
  obtain ⟨cap, ptr, hcapw, hcap63, -, -, -, -⟩ := id hnew
  have htag : (Sym.load 0 200 8).eval env2 = BitVec.ofNat 64 cap :=
    load_of_wordAt' (by rw [senv_base0]; exact hcapw)
  obtain ⟨hb3, hrcx3, hrax3, hk3, hmem3⟩ := wConf_S0
  refine walk_then hp wConf_eq hwf2 (by simp [AllOf, Stop.RetOk]) hpc hm2
    ⟨fun st3 ⟨_, hc, _⟩ ↦ ?_, fun st3 ⟨hm3, hc, hpc3⟩ ↦ ?_, trivial⟩
  · -- The tag word `-1`: refuted by the capacity.
    exfalso
    have h1 : noErr.eval env2 = true := hc.1
    rw [show noErr.eval env2 = ((Sym.load 0 200 8).eval env2 == BitVec.ofNat 64 (2 ^ 64 - 1)) from
      eval_eq_lit _ _, htag, beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    rw [toNat_ofNat_of_lt (by omega), toNat_ofNat_of_lt (by omega)] at this
    omega
  -- At `238`.
  have hw3 : ∀ w ∈ wConf.S0.mem, w.r = 0 ∧ 104 ≤ w.off ∧ w.off + w.n ≤ 200 := fun w hw ↦ by
    rw [hmem3] at hw
    simp only [confW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by decide, by decide⟩
  have I3 : SInv c s (th.block 4 ++ mh.block 4 ++ eb) st3.data := E.inv.leaf hP hwf2 rfl rfl hm3
    (fun w hw ↦ .inl ⟨(hw3 w hw).1, by have := (hw3 w hw).2.2; omega⟩) (hm3.df.trans E.inv.df)
  have k3 : ∀ {o n v : Nat}, o + n ≤ frameBytes → (o + n ≤ 104 ∨ 200 ≤ o) →
      WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) n v →
      WordAt st3.data.dmem (c.F + BitVec.ofNat 64 o) n v := fun hon hlo hw ↦
    word_kept (r := 0) hm3 rfl hon (fun w hw' _ ↦ by have := hw3 w hw'; omega) hw
  have off3 : ∀ q, ¬ InRange c.F frameBytes q → st3.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ leaf_off_frame hm3 hwf2 rfl (fun w hw ↦ ⟨(hw3 w hw).1, by
      have := (hw3 w hw).2.2; omega⟩) hq
  -- The error's bytes `9..104` in the frame's `104..199`.
  have hmapF : ∀ o < frameBytes, (st.data.dmem.get? (c.F + BitVec.ofNat 64 o)).isSome :=
    fun o ho ↦ (E.inv.base hP).frame o ho
  have hmv : ∀ j < 95, st3.data.dmem.get? (c.F + BitVec.ofNat 64 (104 + j)) =
      st.data.dmem.get? (c.F + BitVec.ofNat 64 (209 + j)) := by
    intro j hj
    obtain ⟨o', n', t, hf, hot, ht, hn8⟩ :=
      ProverX64V3Clmul.Execute.WalkMem.copyByteOk_spec (List.all_eq_true.mp confW_copy j
        (List.mem_range.mpr hj))
    rw [← hmem3] at hf
    rw [Spread.Match.load_byte hm3 (r := 0) rfl (by omega) hf ht hn8 (by rw [senv_base0, hot]; exact hmapF _ (by omega)),
      senv_base0, hot]
    rfl
  have hrcx : reg st3.data .rcx = env2.load 0 200 8 := hm3.regs .rcx _ hrcx3
  have hrax : reg st3.data .rax = UnOp.apply (.zext .W8) .W32 (env2.load 0 208 1) :=
    hm3.regs .rax _ hrax3
  /- `wErr` (`238`). -/
  have hgot : "free" ∈ runtimeSyms := by decide
  let env3 := senv c.F c.ma c.vp st3.data [(c.out, errBytes), (gotAddr "free", 8)] [4] (fun _ ↦ 0)
    (Host.addrOf (k + 253)).toBitVec
  have hwf3 : env3.WFRo := by
    refine senv_wf (I3.base hP) (fun e he ↦ ?_) fun i hi hro ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact I3.off_out hP
      · exact I3.off_got hP hgot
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
  have hout3 : WordAt st3.data.dmem (c.F + 56#64) 8 c.out.toNat :=
    k3 (o := 56) (by decide) (by decide) E.out
  have hm4 : Match env3 outS st3.data :=
    match_body (sizes := [104, 8]) ⟨rfl, rfl, trivial⟩ trivial (body_leaf hm3 hb3).1
      (body_leaf hm3 hb3).2.1 (body_leaf hm3 hb3).2.2 ⟨senv_base (r := 1) rfl, trivial⟩
      ⟨(eval_load8 hout3).trans (by
        show c.out = c.out + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]), trivial⟩
  have hcapv : (Sym.load 0 8 8).eval env3 = mh.cap :=
    eval_load8 (k3 (o := 8) (by decide) (by decide) E.cap)
  have hb3r : env3.regions[3]? = some (c.out, errBytes) := rfl
  -- The error at `out`, after a leaf whose writes to region 3 are `errW`'s.
  have hcopy : ∀ (S : SState) (st5 : MachineState), Match env3 S st5.data →
      (∀ i, findWrite 3 i S.mem = findWrite 3 i errW) →
      ∀ i < errBytes, st5.data.dmem.get? (c.out + BitVec.ofNat 64 i) =
        st.data.dmem.get? (c.F + 200#64 + BitVec.ofNat 64 i) := by
    intro S st5 hm5 hfw i hi
    rw [addr_add]
    by_cases h8 : i < 8
    · have hf : findWrite 3 i S.mem = some (.reg .rcx, i) := by
        rw [hfw]
        have := List.all_eq_true.mp errW_reg i (List.mem_range.mpr h8)
        simpa using this
      rw [Spread.Match.val_byte hm5 hb3r hi hf]
      show some (Sym.byteOf (reg st3.data .rcx) i) = _
      rw [hrcx, byteOf_load h8 le_rfl, senv_base0,
        show env2.mem0 = st.data.dmem from rfl]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmapF (200 + i) (by omega))
      rw [hx]; rfl
    by_cases h8' : i = 8
    · subst h8'
      have hf : findWrite 3 8 S.mem = some (.un .trunc .W8 (.reg .rax), 0) := by rw [hfw]; exact errW_al
      rw [Spread.Match.val_byte hm5 hb3r hi hf]
      show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st3.data .rax)) 0) = _
      rw [hrax, byteOf_trunc_zext, byteOf_load (by decide) (by decide), senv_base0,
        show env2.mem0 = st.data.dmem from rfl]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmapF (200 + 8) (by omega))
      rw [hx]; rfl
    · obtain ⟨o', n', t, hf, hot, ht, hn8⟩ :=
        ProverX64V3Clmul.Execute.WalkMem.copyByteOk_spec (List.all_eq_true.mp errW_copy (i - 9)
          (List.mem_range.mpr (by unfold errBytes at hi; omega)))
      rw [show 9 + (i - 9) = i by omega, ← hfw] at hf
      have hj := hmv (i - 9) (by unfold errBytes at hi; omega)
      rw [Spread.Match.load_byte hm5 hb3r hi hf ht hn8 (by
          rw [senv_base0, hot, show env3.mem0 = st3.data.dmem from rfl, hj]
          exact hmapF _ (by unfold errBytes at hi; omega)),
        senv_base0, hot, show env3.mem0 = st3.data.dmem from rfl, hj,
        show 209 + (i - 9) = 200 + i by omega]
  -- The leaves' common facts.
  have hfw0 : ∀ i, findWrite 3 i wErr.S0.mem = findWrite 3 i errW := fun i ↦ by
    rw [(wErr_S0).2.1]
  have hfw1 : ∀ i, findWrite 3 i wErr.S1.mem = findWrite 3 i errW := fun i ↦ by
    rw [(wErr_S1).2.2.2.2.2, findWrite_other (by decide)]
  have hwr : ∀ (S : SState), (S.mem = errW ∨ S.mem = ⟨0, 0, 8, .retAddr⟩ :: errW) →
      ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 8) ∨ (w.r = 3 ∧ w.off + w.n ≤ errBytes) := by
    intro S hS w hw
    have herr : ∀ w ∈ errW, w.r = 3 ∧ w.off + w.n ≤ errBytes := by
      intro w hw
      simp only [errW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by decide⟩
    rcases hS with hS | hS <;> rw [hS] at hw
    · exact .inr (herr w hw)
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨rfl, le_rfl⟩
      · exact .inr (herr w hw)
  have leafI : ∀ (S : SState) (st5 : MachineState), Match env3 S st5.data →
      (S.mem = errW ∨ S.mem = ⟨0, 0, 8, .retAddr⟩ :: errW) → st5.data.df = false →
      SInv c s (th.block 4 ++ mh.block 4 ++ eb) st5.data := fun S st5 hm5 hS hdf ↦
    I3.leaf hP hwf3 rfl rfl hm5 (fun w hw ↦ by
      rcases hwr S hS w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · exact .inr ⟨c.out, errBytes, by rw [h1]; rfl, h2, fun q hq ↦ .inr hq⟩) hdf
  have leafF : ∀ (S : SState) (st5 : MachineState), Match env3 S st5.data →
      (S.mem = errW ∨ S.mem = ⟨0, 0, 8, .retAddr⟩ :: errW) →
      FrameAgree c 8 st3.data.dmem st5.data.dmem := fun S st5 hm5 hS ↦
    leaf_frameAgree hm5 rfl fun w hw hr ↦ by
      rcases hwr S hS w hw with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [h1] at hr; exact absurd hr (by decide)
  -- A leaf keeps the bytes off the frame and the result.
  have keepOff : ∀ (S : SState) (st5 : MachineState), Match env3 S st5.data →
      (S.mem = errW ∨ S.mem = ⟨0, 0, 8, .retAddr⟩ :: errW) → ∀ q, ¬ InRange c.F frameBytes q →
      ¬ InRange c.out errBytes q → st5.data.dmem.get? q = st3.data.dmem.get? q :=
    fun S st5 hm5 hS q hf ho ↦ Spread.Match.get?_off hm5 hwf3 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
      rcases hwr S hS w hw with ⟨hr, h2'⟩ | ⟨hr, h2'⟩
      · rw [hr, show env3.regions[0]? = some (c.F, frameBytes) from rfl, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hf ((Sym.inRange_iff hP.base.frameNw).mpr ⟨by omega, by unfold frameBytes; omega⟩)
      · rw [hr, hb3r, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have honw : NoWrap c.out errBytes := hP.2.1.2.1
        exact ho ((Sym.inRange_iff honw).mpr ⟨by omega, by omega⟩)
  -- A byte of a held block: off the frame and the result.
  have heldOff : ∀ b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4 ++ eb), ∀ q, InRange b.1 b.2 q →
      ¬ InRange c.F frameBytes q ∧ ¬ InRange c.out errBytes q := fun b hb q hq ↦ by
    have hsrc := I3.src hP hb hq
    refine ⟨fun hf ↦ src_not_stack (hP.frame_in hf) hsrc, fun ho ↦ ?_⟩
    have hpos := I3.bheld.pos b hb
    have hap := I3.apart hP hb hpos (by decide) hP.out_ext
    exact not_inRange_of_apart' hP.2.1.2.1 (I3.off_held hP hb).2.1 hap ho hq
  -- The frame's facts at `238` from `196`.
  have hA3 : FrameAgree c 200 st.data.dmem st3.data.dmem := fun o h1 h2 ↦
    leaf_frameAgree hm3 rfl (fun w hw _ ↦ (hw3 w hw).2.2) o h1 h2
  have hstk3 : TodoAt c th todo st3.data.dmem := by
    have e40 : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    have h40 := E.stack.1.1.2
    rw [e40] at h40
    refine ⟨⟨⟨k3 (o := 32) (by decide) (by decide) E.stack.1.1.1, ?_⟩, E.stack.1.2.1,
      E.stack.1.2.2.1, fun j hj ↦ vec_word hj E.stack.1.2.1 (fun q ⟨b, hb, hqb⟩ ↦ off3 q fun hf ↦
        src_not_stack (hP.frame_in hf) (E.inv.src hP (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ hb))) hqb)) (E.stack.1.2.2.2 j hj)⟩,
      k3 (o := 16) (by decide) (by decide) E.stack.2⟩
    rw [e40]
    exact k3 (o := 40) (by decide) (by decide) h40
  have hsaved3 : Saved0 c st3.data.dmem := E.saved.agree hA3 (by decide)
  have hnew3 : NewErrAt st.data.dmem (c.F + 200#64) f pc eb := hnew
  refine walk_then hp wErr_eq hwf3 ⟨trivial, rfl, trivial⟩ (hpc3) hm4
    ⟨fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, fun st5 ⟨hm5, hc, hpc5⟩ ↦ ?_, trivial⟩
  · -- No moved `Vec`'s block: at `253`.
    have hc : (SBool.cmp .eq .W64 (.load 0 8 8) (.lit 0)).eval env3 = true := hc.1
    rw [eval_eq_lit, hcapv] at hc
    have hc : mh.cap = 0 := by simpa using hc
    have hblk : mh.block 4 = [] := VecHdr.block_of_eq hc
    obtain ⟨hb5, hmem5, hk5⟩ := wErr_S0
    have I5 := leafI _ st5 hm5 (.inl hmem5) (hm5.df.trans I3.df)
    rw [hblk, List.append_nil] at I5
    have hA5 := leafF _ st5 hm5 (.inl hmem5)
    refine .done _ (.inl ⟨hpc5, s, th, todo, eb, I5, body_leaf hm5 hb5,
      hstk3.agree hA5 (by decide) (fun q ⟨b, hb, hqb⟩ ↦ by
        have hbB : b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4 ++ eb) :=
          List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hb))
        exact keepOff _ st5 hm5 (.inl hmem5) q (heldOff b hbB q hqb).1 (heldOff b hbB q hqb).2),
      hsaved3.agree hA5 (by decide), E.ebM,
      f, pc, NewErrAt.of_copy hnew3 (hcopy _ st5 hm5 hfw0), hpcw, hf0⟩)
  -- The moved `Vec`'s block: `free`.
  have hc : (SBool.cmp .eq .W64 (.load 0 8 8) (.lit 0)).eval env3 = false := hc.1
  rw [eval_eq_lit, hcapv] at hc
  have hc : mh.cap ≠ 0 := by simpa using hc
  have hblk : mh.block 4 = [(mh.ptr, 4 * mh.cap.toNat)] := VecHdr.block_of_ne hc
  obtain ⟨hrsp5, hr125, hr155, hrdi5, hk5, hmem5⟩ := wErr_S1
  have I5 := leafI _ st5 hm5 (.inr hmem5) (hm5.df.trans I3.df)
  have hA5 := leafF _ st5 hm5 (.inr hmem5)
  have hrsp5' : rspOf st5.data = c.F := by
    show st5.data.regs.get64 .rsp = _
    rw [leaf_ptr hm5 hrsp5]
    exact BitVec.add_zero _
  have hrdi : reg st5.data .rdi = mh.ptr := (hm5.regs .rdi _ hrdi5).trans (eval_load8
    (k3 (o := 24) (by decide) (by decide) E.ptr))
  have hpcf : st5.pc = Kraken.label! "free" := hpc5.1.trans
    (got_pc (senv_base (r := 1) rfl) ((I3.step.frame.2.2.2.2.2).1.1 _ hgot).1)
  have hsub := hP.sub_frame hrsp5'
  have hpre := I5.rtPre_frame hP hrsp5'
  have hbm : (mh.ptr, 4 * mh.cap.toNat) ∈ th.block 4 ++ mh.block 4 ++ eb :=
    List.mem_append_left _ (List.mem_append_right _ (by rw [hblk]; exact List.mem_singleton_self _))
  have hbB : (mh.ptr, 4 * mh.cap.toNat) ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4 ++ eb) :=
    List.mem_append_right _ hbm
  obtain ⟨hbl, hbpos, -⟩ := I5.tmpLive _ hbm
  refine free_call_off hfree hpcf hpre (by call_rule I5.df) (by rw [hrdi]; exact hbl)
    (fun i hi hs ↦ src_not_stack (hsub.1 _ hs) (I5.src hP hbB (by rw [hrdi]; exact SegWalk.inRange_of_lt _ hi)))
    fun st6 σ' hpc6 hrsp6 hsv6 hdf6 hF hl _ ↦ ?_
  rw [hrdi] at hF hl
  have I6 := I5.free hP hsub.1 hsub.2 hbm ⟨⟨hsv6, hF.1⟩, hF.2⟩ hl hdf6
  have hnotT : (mh.ptr, 4 * mh.cap.toNat) ∉ th.block 4 := fun hin ↦ by
    have := (List.pairwise_append.mp (List.pairwise_append.mp I5.tmpApart).1).2.2 _ hin _
      (by rw [hblk]; exact List.mem_singleton_self _)
    dsimp only [Apart] at this
    omega
  rw [List.append_assoc, List.erase_append_right _ hnotT, hblk, List.cons_append,
    List.erase_cons_head] at I6
  -- What `free` keeps.
  have hG : ∀ q, InRange mh.ptr (4 * mh.cap.toNat) q → ¬ scratchRet c.m0 c.T q := fun q hq hs ↦
    src_not_stack hs (I5.src hP hbB hq)
  have hA6 : FrameAgree c 0 st5.data.dmem st6.data.dmem :=
    I5.call_frame hP hrsp5' hF hG
  have hA := (hA5.trans (hA6.mono (by decide)))
  have hkeep6 : ∀ q, (InRegions (th.block 4 ++ mh.block 4 ++ eb) q ∨ InRange c.out errBytes q) →
      ¬ InRange mh.ptr (4 * mh.cap.toNat) q → st6.data.dmem.get? q = st5.data.dmem.get? q :=
    fun q hq hg ↦ I5.call_own hP hF hsub.2 hq hg
  have hnwm := (I5.off_held hP hbB).2.1
  have hT6 : ∀ q, InRegions (th.block 4) q → st6.data.dmem.get? q = st3.data.dmem.get? q := by
    rintro q ⟨b, hb, hqb⟩
    have hbT : b ∈ th.block 4 ++ mh.block 4 ++ eb :=
      List.mem_append_left _ (List.mem_append_left _ hb)
    have hbB' : b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4 ++ eb) := List.mem_append_right _ hbT
    have hap : Apart b.1 b.2 mh.ptr (4 * mh.cap.toNat) :=
      (List.pairwise_append.mp (List.pairwise_append.mp I5.tmpApart).1).2.2 b hb _
        (by rw [hblk]; exact List.mem_singleton_self _)
    rw [hkeep6 q (.inl ⟨b, hbT, hqb⟩) (not_inRange_of_apart' (I5.off_held hP hbB').2.1 hnwm hap hqb),
      keepOff _ st5 hm5 (.inr hmem5) q (heldOff b hbB' q hqb).1 (heldOff b hbB' q hqb).2]
  have hout6 : ∀ i < errBytes, st6.data.dmem.get? (c.out + BitVec.ofNat 64 i) =
      st5.data.dmem.get? (c.out + BitVec.ofNat 64 i) := fun i hi ↦
    hkeep6 _ (.inr (SegWalk.inRange_of_lt _ hi)) fun hq ↦ (heldOff _ hbB _ hq).2 (SegWalk.inRange_of_lt _ hi)
  have hsv := hsv6
  refine .done _ (.inl ⟨hpc6.trans hpc5.2, { s with σ := σ' }, th, todo, eb, I6,
    ⟨by rw [hrsp6, hrsp5'], (hsv .r12 rfl).trans ((leaf_ptr hm5 hr125).trans (by
      rw [senv_base1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])),
      (hsv .r15 rfl).trans ((leaf_ptr hm5 hr155).trans (by
      rw [senv_base2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]))⟩,
    hstk3.agree hA (by decide) hT6, hsaved3.agree hA (by decide), E.ebM, f, pc,
    NewErrAt.of_copy hnew3 fun i hi ↦ (hout6 i hi).trans (hcopy _ st5 hm5 hfw1 i hi), hpcw, hf0⟩)
