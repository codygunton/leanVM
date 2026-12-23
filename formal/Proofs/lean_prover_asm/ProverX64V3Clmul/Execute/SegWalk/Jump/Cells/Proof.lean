module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Proof
import ProverX64V3Clmul.Execute.WalkMem.Disp
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `cells`: the contract proved

The cells' path is `Xor`/`Mul`'s (`Arith.Cells`), whose frame, ghosts (`gE`, `Gh`, `PF`), call of
`ExecError::new` (`err_call`) and leaf lemmas (`next_rs`, `niche_exit`, `frame_word`,
`rows_at`, `errBody_of_frame`) this uses; what differs is the handler's writes `fw`:

- `op_end`: at a cut over `Arith.Cells.rs`, the handler's end so far (`OpEnd` for `Jump.fw`);
- `opErrOut_of`: the error exit from the handler's end, the body, the rows, the registers;
- `err_out`: from the cut after `ExecError::new` to its error exit, the leaf writing nothing;
- `entry_at`: the entry is at the cut `entry`;
- `cells_spec`: `CellsSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody out_frame sub8_add
  known_of_wordAt toNat_ofNat_of_wordAt frame_sub frame_byte niche_ne edgeOk2_lim toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellsW CellsOk)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Cells (rs frameBytes dirtyRs gE Gh PF PE afterErr
  exitErr regions_rs base_rs gE_gh gE_fixed wf_rs vals hiOf err_call next_rs niche_exit var_reg
  frame_word rows_at errBody_of_frame not_acSlot aaS_eval abS_eval acS_eval lt_eval opWord_lo
  opWord_hi aaS abS acS)
open ProverAsm.Model.Execute (maxCells)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

public section

variable [Host] {k : Nat} {c : OpCtx}

/-! ## The handler's end -/

/-- **A frame byte outside `Jump`'s writes is in no dirty range** of a cut over `rs`. -/
theorem not_dirty (H : OpPre c) {env : Env}
    (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hfw : ¬ fw c p) :
    ¬ InLim env dirtyRs p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  -- A range of the frame from `R - 8 + j`.
  have hin : ∀ j n, 8 ≤ j → j + n ≤ frameBytes + 8 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  rw [hreg] at hb
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inr ⟨(48, 8), by decide, hin 56 8 (by decide) (by decide) h1 h2⟩)
  · exact hfw (.inr ⟨(112, 8), by decide, hin 120 8 (by decide) (by decide) h1 (by omega)⟩)
  · exact hfw (.inr ⟨(192, errBytes), by decide, hin 200 errBytes (by decide) (by decide) h1 h2⟩)
  · exact hfw (.inr ⟨(528, 32), by decide, hin 536 32 (by decide) (by decide) h1 (by omega)⟩)

/-- **The handler's end so far at a cut over `rs`**, RSP `R`. -/
theorem op_end (H : OpPre c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hr15 : B.S.reg .r15 = some (.var 15))
    {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st)
    (hg : Gh c g) (hdf : st.data.df = false) : OpEnd c (fw c) st.data where
  rsp := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ hrsp]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [base_rs (k := k) hrs, hg.base]
    exact BitVec.sub_add_cancel _ _
  df := hdf
  r15 := (hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15)
  keep p hp hfw := hA.frame p fun h ↦ by
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hp
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    rcases h with h | h | h | h
    · rw [hd] at h
      exact not_dirty H (by rw [regions_rs (k := k) hrs, hg.base]) hp hfw h
    · exact h
    · exact out_frame H.toHFrame _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact not_isNone_of_isSome hm h

/-- **The error exit `e`** from the handler's end, the body, the rows and the exit's registers. -/
theorem opErrOut_of (H : OpPre c) {tag e : Nat} {m : MachineData} (hE : OpEnd c (fw c) m)
    (hb : ErrBody c.toHCtx tag m)
    (hrows : ∀ σ' : RtState, (∀ b ∈ rowBlocks c.rs, b ∈ σ'.live) →
      RowsAt σ' m.dmem c.R c.s.seg c.rs) (hR : ErrExitRegs c e m) :
    OpErrOut c (fw c) tag e m := by
  obtain ⟨σ', eb, hfr, hH, hls, hfresh, hres⟩ := hb
  have hrl : ∀ b ∈ rowBlocks c.rs, b ∈ c.σ.live := fun b hb ↦ (H.rows.live b hb).1
  have hpos := ErrAt.pos hres.1
  have hnot : ∀ b ∈ eb, b ∉ c.h.blocks ++ rowBlocks c.rs ++ tableNew c.tb c.tb :=
    fresh_not_mem H.on.rt.2.2.1 (fun z hz ↦ by
      rw [tableNew_self, List.append_nil] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (H.on.held.live z hz).1
      · exact hrl z hz) hpos fun b hb p hp ↦ (hfresh b hb).fresh hp
  have hlive' : ∀ b ∈ rowBlocks c.rs, b ∈ σ'.live := fun b hb ↦ by
    rw [hls b]
    by_cases hh : b ∈ c.h.blocks
    · exact .inr (List.mem_append_left _ (List.mem_append_left _ hh))
    · exact .inl ⟨hrl b hb, hh⟩
  refine { hE with err := ⟨σ', c.h, c.s, c.tb, c.rs, eb, ⟨hfr.mono (fun p hp ↦ ?_)
    (fun p hp ↦ .inl hp), hH, rfl, fun _ ↦ rfl, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_,
    fun _ he ↦ he, fun b hb z hz ↦ ?_⟩, hrows σ' hlive', hres.1, hres.2, hnot⟩, regs := hR }
  · rcases hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · -- the live blocks: the rows' kept
    rw [hls b, tableNew_self]
    simp only [List.append_nil, List.mem_append, not_or]
    constructor
    · rintro (⟨hσ, hh⟩ | hh | he)
      · by_cases hr : b ∈ rowBlocks c.rs
        · exact .inr (.inr (.inl hr))
        · exact .inl ⟨hσ, hh, hr⟩
      · exact .inr (.inl hh)
      · exact .inr (.inr (.inr he))
    · rintro (⟨hσ, hn, -⟩ | hh | hr | he)
      · exact .inl ⟨hσ, hn⟩
      · exact .inr (.inl hh)
      · by_cases hh : b ∈ c.h.blocks
        · exact .inr (.inl hh)
        · exact .inl ⟨hrl b hr, hh⟩
      · exact .inr (.inr he)
  · -- the new blocks: the error's, handed out
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact .inl (List.mem_append_left _ hb)
    · rcases List.mem_append.1 hb with hb | hb
      · exact .inl (List.mem_append_right _ hb)
      · obtain ⟨hm, hnw, hall⟩ := hfresh b hb
        exact .inr ⟨hm, hnw, fun i hi ↦ ⟨((hall i hi).1).imp_right (·.imp_right False.elim),
          (hall i hi).2⟩⟩
  · rw [tableNew_self] at hb
    cases hb
  · -- the rows' blocks and the error's apart from the machine's
    rw [tableNew_self, List.append_nil] at hz
    rcases List.mem_append.1 hb with hb | hb
    · exact H.rowsSeg b hb z (mem_segRegions hz)
    · exact H.on.held.apart_fresh (tb := c.tb) H.on.rt.2.2.1 (o := []) (fun _ h ↦ by cases h)
        (List.mem_append_left _ hz) (fun _ h ↦ by cases h) (hfresh b hb).2.1 (hpos b hb)
        fun p hp ↦ ((hfresh b hb).fresh hp).elim .inl (.inr ∘ .inl)

/-- **From the cut after `ExecError::new` to its error exit `e`**: the leaf at `e`, writing
nothing, holding the registers the exit copies from (`exitSyms`); the handler ends with
`OpErrOut`, the error stored. -/
theorem err_out (H : OpPre c) {ret e : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH (afterErr ret) (PE c) g st) {S : SState}
    (hm : Match ((afterErr ret).envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + e))
    (hok : edgeOk2 [] (afterErr ret) (exitErr e) 1 S [] = true)
    (hcov : (afterErr ret).dirty.all (covered [] [] (afterErr ret) (exitErr e)) = true)
    (hS : exitSyms e S = true) :
    OpErrOut c (fw c) (faultTag .outOfMemory) e st'.data := by
  obtain ⟨hg, hdf, -, hbody⟩ := hA.p
  have hreg : ((afterErr ret).envAt k g st.data).regions = [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim hok) p fun ⟨q, hq, _⟩ ↦ by cases hq
  have hg' : Gh c (gOf [] ((afterErr ret).envAt k g st.data)) := hg
  have hB : At2 k c.m0 8 (Out c.toHCtx) NoH (exitErr e) (fun g _ ↦ Gh c g)
      (gOf [] ((afterErr ret).envAt k g st.data)) st' :=
    hA.next (B := exitErr e) (σ := []) (p := 1) hm hpc hok (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl)
        (by rw [List.append_nil]; exact hcov) (ha.elim id False.elim))) hg'
  -- The registers the exit copies from.
  set env := (afterErr ret).envAt k g st.data with henv
  have hreg0 : env.regions[0]? = some (c.R - 8#64, frameBytes + 8) := by rw [hreg]; rfl
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq hreg0
  -- The error's word at `192(%rsp)`, ghost 40 of the cut.
  have hw192 : WordAt st'.data.dmem (c.R + 192#64) 8 ((Sym.var 40).eval env).toNat := by
    have hk := hA.m.known ⟨0, 200, 8, .var 40⟩ (by exact List.mem_singleton_self _)
    have hw : WordAt st.data.dmem (c.R + 192#64) 8 ((Sym.var 40).eval env).toNat :=
      wordAt_of_digits (by have := ((Sym.var 40).eval env).isLt; simpa using this) fun i hi ↦ by
        have e : c.R + 192#64 + BitVec.ofNat 64 i = env.base 0 + BitVec.ofNat 64 (200 + i) := by
          rw [hb0, ← addr_add, sub8_add _ 200 (by decide)]
        rw [e]
        exact (hk i hi).trans (by rw [ProverAsm.Runtime.LibcWitness.byteOf_eq])
    exact hw.of_agree fun i _ ↦ hsame _
  -- The error's `u32` at `200(%rsp)`.
  have hf2 := frame_sub H.toHFrame (j := 208) (n := 4) (by decide) (by decide) (by decide)
  have hw200 : WordAt st'.data.dmem (c.R + 200#64) 4 (env.load 0 208 4).toNat := by
    have h := WalkMem.wordAt_load (env := env) (r := 0) (o := 208) (n := 4) hb0
      (by
        rw [sub8_add _ 208 (by decide)]
        exact fun i hi ↦ hA.kept _ (frame_byte H.toHFrame (hf2.2.2 _ (inRange_off0 hi))).1)
      (by decide)
    rw [sub8_add _ 208 (by decide)] at h
    exact h.of_agree fun i _ ↦ hsame _
  have hlt : (env.load 0 208 4).toNat < 2 ^ 32 := by
    rw [← hw200.2]
    exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
  have hrax : S.reg .rax = some (.var 40) →
      WordAt st'.data.dmem (c.R + 192#64) 8 (reg st'.data .rax).toNat := fun h ↦ by
    show WordAt _ _ 8 (st'.data.regs.get64 .rax).toNat
    rw [hm.regs .rax _ h]
    exact hw192
  have hld : ∀ r, S.reg r = some (.load 0 208 4) →
      WordAt st'.data.dmem (c.R + 200#64) 4 ((reg st'.data r).setWidth 32).toNat := fun r h ↦ by
    show WordAt _ _ 4 ((st'.data.regs.get64 r).setWidth 32).toNat
    rw [hm.regs r _ h, BitVec.toNat_setWidth]
    show WordAt _ _ 4 ((env.load 0 208 4).toNat % 2 ^ 32)
    rw [Nat.mod_eq_of_lt hlt]
    exact hw200
  have hR : ErrExitRegs c e st'.data := by
    rcases (show e = 9593 ∨ e = 9660 ∨ e = 10464 ∨ (e ≠ 9593 ∧ e ≠ 9660 ∧ e ≠ 10464) by omega)
      with rfl | rfl | rfl | ⟨h1, h2, h3⟩
    · simp only [exitSyms, Bool.and_eq_true, beq_iff_eq] at hS
      exact ⟨hrax hS.1, hld _ hS.2⟩
    · simp only [exitSyms, Bool.and_eq_true, beq_iff_eq] at hS
      exact ⟨hrax hS.1, hld _ hS.2⟩
    · simp only [exitSyms, Bool.and_eq_true, beq_iff_eq] at hS
      exact ⟨hrax hS.1, hld _ hS.2⟩
    · exfalso
      unfold exitSyms at hS
      split at hS <;> first | omega | exact absurd hS (by decide)
  exact opErrOut_of H (op_end H rfl rfl rfl rfl hB hg' (hm.df.trans hdf))
    (errBody_of_frame H hbody (hm.kept_ro hA.wf) fun p _ ↦ hsame p)
    (fun σ' hl ↦ rows_at H rfl rfl hB hg' hl) hR

/-! ## The entry -/

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : OpPre c) : Match (entry.envAt k (gE c) c.m0) entry.S c.m0 := by
  have hg := gE_gh H
  have hfx := gE_fixed H
  have b0 : (entry.envAt k (gE c) c.m0).base 0 = c.R - 8#64 := by
    rw [base_rs (k := k) rfl]; exact hg.base
  have L := H.locals
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, Arith.Cells.mkCut, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf c.m0 = (entry.envAt k (gE c) c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact (hfx.regs .r8).symm
    · exact (hfx.regs .r13).symm
    · exact (hfx.regs .r15).symm
  · simp only [entry, Arith.Cells.mkCut, Arith.Cells.frameWords, hiWord, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    change c.m0.dmem.get? ((entry.envAt k (gE c) c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k (gE c) c.m0)) i)
    rcases hw with (rfl | rfl | rfl) | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
    · exact known_of_wordAt (FrameAddress.frameW L.fpW)
        (by show (gE c 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW L.progW)
        (by show (gE c 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW L.pcW)
        (by show (gE c 32).toNat = _; rw [hg.pc]
            exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
    · exact known_of_wordAt (FrameAddress.frameW H.regs.hi)
        (by show (gE c 33).toNat = _; rw [hg.hi]; exact toNat_ofNat_of_wordAt H.regs.hi le_rfl) i hi

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (H : OpPre c) :
    At2 k c.m0 8 (Out c.toHCtx) NoH entry (PF c) (gE c) ⟨c.m0, Host.addrOf (k + 4782)⟩ where
  pc := rfl
  fixed := gE_fixed H
  wf := wf_rs H rfl (gE_gh H) H.frame.mapped
  m := entry_match H
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) rfl (g := gE c) (d := c.m0)
    rw [(gE_gh H).base] at hreg
    have hr' : (entry.envAt k (gE c) c.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp hr').1
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact out_frame H.toHFrame
  born r hr := by cases hr
  p := ⟨gE_gh H, H.on.df, fun _ _ ↦ rfl⟩

/-! ## The cells -/

/-- The ghosts every cut has of the entry: `fp`, R8 (`oc`), R13 (the op's word at `8`), the word
at `48(%rsp)` (`of`). -/
theorem cut_vars {oc od of : Nat} (H : OpPre c) (hJ : JumpAt c oc od of) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st) (hg : Gh c g) :
    (B.envAt k g st.data).vars 30 = BitVec.ofNat 64 c.fp ∧
      (B.envAt k g st.data).vars 8 = BitVec.ofNat 64 oc ∧
      (B.envAt k g st.data).vars 13 = BitVec.ofNat 64 (opWord c 8 8) ∧
      (B.envAt k g st.data).vars 33 = BitVec.ofNat 64 of := by
  obtain ⟨ha, -, hc⟩ := hJ
  refine ⟨hg.fp, var_reg hA .r8 (H.regs.r8.trans ha), var_reg hA .r13 H.regs.r13, ?_⟩
  show g 33 = _
  rw [hg.hi, hiOf, ← opWord_hi, hc]

/-- The numbers below `2 ^ 32`: `fp`, `oc`, `of`; the op's word at `8` and its low `u32` `od`. -/
theorem nums {oc od of : Nat} (H : OpPre c) (hJ : JumpAt c oc od of) :
    c.fp < 2 ^ 32 ∧ oc < 2 ^ 32 ∧ opWord c 8 8 < 2 ^ 64 ∧ of < 2 ^ 32 ∧
      opWord c 8 8 % 2 ^ 32 = od := by
  obtain ⟨hfp, hx, hw, hhi⟩ := vals H
  obtain ⟨ha, hb, hc⟩ := hJ
  refine ⟨hfp, ha ▸ hx, hw, ?_, by rw [← opWord_lo, hb]⟩
  rw [← hc, opWord_hi]
  exact hhi

/-- **The reads' entry**: the cut `exitReads` is `CellsDone`. -/
theorem done_pre {oc od of : Nat} (H : OpPre c) (hJ : JumpAt c oc od of) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH exitReads (PF c) g st) :
    CellsDone c (c.fp + oc) (c.fp + od) (c.fp + of) st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  obtain ⟨h30, h8, h13, h33⟩ := cut_vars H hJ hA hg
  obtain ⟨hfp, hx, hw, hy, hb⟩ := nums H hJ
  have hreg : ∀ r v, exitReads.S.reg r = some v →
      reg st.data r = v.eval (exitReads.envAt k g st.data) := fun r v h ↦ hA.m.regs r v h
  refine { op_end H rfl rfl rfl rfl hA hg hdf with
    kept := hA.kept
    same := hsame
    rbx := ?_
    r12 := ?_
    r14 := ?_ }
  · rw [hreg .rbx aaS rfl, aaS_eval h8 h30 hx hfp, toNat_ofNat_lt (by omega)]
    omega
  · rw [hreg .r12 abS rfl, abS_eval h13 h30 hw hfp, toNat_ofNat_lt (by omega), hb]
  · rw [hreg .r14 acS rfl, acS_eval h33 h30 hy hfp, toNat_ofNat_lt (by omega)]

/-- **`cells`' contract** (`CellsSpec`), its code placed at `k`. -/
theorem cells_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (H : OpPre c)
    {oc od of : Nat} (hJ : JumpAt c oc od of) : CellsSpec k c oc od of := by
  obtain ⟨hfp, hx, hw, hy, hb⟩ := nums H hJ
  have hA := entry_at (k := k) H
  have hmc : maxCells = 268435456 := rfl
  have hlt : ∀ {x : Nat}, x < 268435456 → x < maxCells := fun h ↦ by rw [hmc]; exact h
  have hge : ∀ {x : Nat}, ¬ x < 268435456 → ¬ x < maxCells := fun h ↦ by rw [hmc]; exact h
  refine hA.walk hp wA ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `ac` below `MAX_CELLS`: to `cutB`
    obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨h30, h8, -, -⟩ := cut_vars H hJ hA hA.p.1
    have h0 : (SBool.cmp .ult .W64 aaS (.lit 268435456)).eval (entry.envAt k (gE c) c.m0) =
        true := hc.1
    rw [lt_eval (aaS_eval h8 h30 hx hfp) (by omega)] at h0
    have hka : oc + c.fp < 268435456 := of_decide_eq_true h0
    have hB := next_rs H (A := entry) (B := cutB) rfl rfl rfl rfl hA hm hpc ok_AB.1
      (by rw [List.append_nil]; exact ok_AB.2) fun q hq ↦ by cases hq
    refine hB.walk hp wB ⟨trivial, rfl, trivial⟩ ⟨fun st2 hl ↦ ?_, fun st2 hl ↦ ?_, trivial⟩
    · -- `ad` below: to `cutC`
      obtain ⟨hm, hc, hpc⟩ := hl
      obtain ⟨h30, -, h13, -⟩ := cut_vars H hJ hB hB.p.1
      have h0 : (SBool.cmp .ult .W64 abS (.lit 268435456)).eval (cutB.envAt k _ st1.data) =
          true := hc.1
      rw [lt_eval (abS_eval h13 h30 hw hfp) (by omega), hb] at h0
      have hkb : c.fp + od < 268435456 := of_decide_eq_true h0
      have hC := next_rs H (A := cutB) (B := cutC) rfl rfl rfl rfl hB hm hpc ok_BC.1
        (by rw [List.append_nil]; exact ok_BC.2) fun q hq ↦ by cases hq
      refine hC.walk hp wC ⟨trivial, rfl, trivial⟩ ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · -- `af` below: the reads' entry
        obtain ⟨hm, hc, hpc⟩ := hl
        obtain ⟨h30, -, -, h33⟩ := cut_vars H hJ hC hC.p.1
        have h0 : (SBool.cmp .ult .W64 acS (.lit 268435456)).eval (cutC.envAt k _ st2.data) =
            true := hc.1
        rw [lt_eval (acS_eval h33 h30 hy hfp) (by omega)] at h0
        have hkc : c.fp + of < 268435456 := of_decide_eq_true h0
        have hX := next_rs H (A := cutC) (B := exitReads) rfl rfl rfl rfl hC hm hpc ok_CX.1
          (by rw [List.append_nil]; exact ok_CX.2) fun q hq ↦ by cases hq
        exact .done _ (.inl ⟨hpc, ⟨hlt (by omega), hlt hkb, hlt hkc⟩, done_pre H hJ hX⟩)
      · -- `af` past it
        obtain ⟨hm, hc, hpc⟩ := hl
        obtain ⟨h30, -, -, h33⟩ := cut_vars H hJ hC hC.p.1
        have h0 : (SBool.cmp .ult .W64 acS (.lit 268435456)).eval (cutC.envAt k _ st2.data) =
            false := hc.1
        rw [lt_eval (acS_eval h33 h30 hy hfp) (by omega)] at h0
        have hno : ¬ CellsOk c.fp oc od of := fun h ↦ hge (of_decide_eq_false h0) h.2.2
        obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_CErr
        refine (err_call hE H (A := cutC) (ret := 4826) rfl rfl hC hm hpc hok hlim hcov
          (by decide) hrsp hrdi hrcx hrsi ok_CErr_tag).bind fun st4 h4 ↦ ?_
        rcases h4 with hE4 | hs
        · refine hE4.walk hp wEC ⟨trivial, trivial, trivial⟩
            ⟨fun st5 hl ↦ ?_, fun st5 hl ↦ ?_, trivial⟩
          · obtain ⟨hm, -, hpc⟩ := hl
            exact .done _ (.inr (.inl ⟨10464, by decide, hpc, hno,
              err_out H (ret := 4826) (e := 10464) hE4 hm hpc ok_ECExit.1 ok_ECExit.2
                ok_ECRegs⟩))
          · exact (niche_exit hE4 hl.2.1.1).elim
        · exact .done _ (.inr (.inr hs))
    · -- `ad` past it
      obtain ⟨hm, hc, hpc⟩ := hl
      obtain ⟨h30, -, h13, -⟩ := cut_vars H hJ hB hB.p.1
      have h0 : (SBool.cmp .ult .W64 abS (.lit 268435456)).eval (cutB.envAt k _ st1.data) =
          false := hc.1
      rw [lt_eval (abS_eval h13 h30 hw hfp) (by omega), hb] at h0
      have hno : ¬ CellsOk c.fp oc od of := fun h ↦ hge (of_decide_eq_false h0) h.2.1
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_BErr
      refine (err_call hE H (A := cutB) (ret := 4810) rfl rfl hB hm hpc hok hlim hcov
        (by decide) hrsp hrdi hrcx hrsi ok_BErr_tag).bind fun st4 h4 ↦ ?_
      rcases h4 with hE4 | hs
      · refine hE4.walk hp wEB ⟨trivial, trivial, trivial⟩
          ⟨fun st5 hl ↦ ?_, fun st5 hl ↦ ?_, trivial⟩
        · obtain ⟨hm, -, hpc⟩ := hl
          exact .done _ (.inr (.inl ⟨9660, by decide, hpc, hno,
            err_out H (ret := 4810) (e := 9660) hE4 hm hpc ok_EBExit.1 ok_EBExit.2 ok_EBRegs⟩))
        · exact (niche_exit hE4 hl.2.1.1).elim
      · exact .done _ (.inr (.inr hs))
  · -- `ac` past it
    obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨h30, h8, -, -⟩ := cut_vars H hJ hA hA.p.1
    have h0 : (SBool.cmp .ult .W64 aaS (.lit 268435456)).eval (entry.envAt k (gE c) c.m0) =
        false := hc.1
    rw [lt_eval (aaS_eval h8 h30 hx hfp) (by omega)] at h0
    have hno : ¬ CellsOk c.fp oc od of := fun h ↦ by
      have := of_decide_eq_false h0
      have := h.1
      rw [hmc] at this
      omega
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_AErr
    refine (err_call hE H (A := entry) (ret := 4794) rfl rfl hA hm hpc hok hlim hcov (by decide)
      hrsp hrdi hrcx hrsi ok_AErr_tag).bind fun st4 h4 ↦ ?_
    rcases h4 with hE4 | hs
    · refine hE4.walk hp wEA ⟨trivial, trivial, trivial⟩
        ⟨fun st5 hl ↦ ?_, fun st5 hl ↦ ?_, trivial⟩
      · obtain ⟨hm, -, hpc⟩ := hl
        exact .done _ (.inr (.inl ⟨9593, by decide, hpc, hno,
          err_out H (ret := 4794) (e := 9593) hE4 hm hpc ok_EAExit.1 ok_EAExit.2 ok_EARegs⟩))
      · exact (niche_exit hE4 hl.2.1.1).elim
    · exact .done _ (.inr (.inr hs))

end

#guard_axioms cells_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump.Cells
