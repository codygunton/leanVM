module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Cells.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Rows
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Err
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
import ProverX64V3Clmul.Execute.WalkMem.Disp
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `cells`: the contract proved

The cell `c = fp + o` past `MAX_CELLS`: the walk stores `Fault::OutOfMemory`'s tag at
`528(%rsp)` and calls `ExecError::new` with the error at `192(%rsp)` (`err_call`); its result's
capacity (ghost 40) is below `2 ^ 63` (`NewErrAt`), so the `Ok` niche test (`-1`) goes to the error
exit 10452 (`err_out`), where the handler ends with `OpErrOut` (`opErrOut_of`): the machine and
the rows unchanged and held under the runtime after the call, the error's blocks handed out, the
error stored, its `u32` at `8` copied to `64(%rsp)` (`ErrExitRegs`). The body of the exit is
`FrameAddress.ErrBody`, the rows added at the exit from the cut's frame (`rows_at`). As
`Arith/Cells/Err.lean`, for `Set`'s one cell.

`cells_spec` (`CellsSpec`): below `MAX_CELLS`, `put`'s entry 4669 under `PutPre`
(`mid_of_frame`: the walk wrote only `64(%rsp)`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody RcIns rc_frame inLim_of
  frame_sub frame_byte out_window scratch_W word_of_wordAt niche_ne edgeOk2_lim sub8_add
  out_frame toNat_ofNat_lt not_out below_of_window outOfMemoryTag wordOfN_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith (ArithFrame)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

@[expose] public section

/-- The facts after `ExecError::new`: the ghosts, the direction flag, the error's capacity (ghost
40) below `2 ^ 63`, the exit's body. -/
def PE [Kraken.Labels] (c : OpCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c g ∧ d.df = false ∧ (g 40).toNat < 2 ^ 63 ∧ ErrBody c.toHCtx outOfMemoryTag d

/-- The `Ok` niche test after `ExecError::new`. -/
def niche : SBool := .not (.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))

end

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- **The call of `ExecError::new`** from a cut `A` over `rs` (`PF`), the call leaf `S` storing
`OutOfMemory`'s tag `6` at `528(%rsp)`, its writes in the frame: at the cut after it
(`afterErr`) with `PE`, or a stop entry in the call. -/
theorem err_call (hE : ExecErrorNewSpec c.rt c.S) (H : OpPre c)
    {A : Cut2} (hArs : A.rs = rs) (hAborn : A.born = []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH A (PF c) g st) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel 4663))
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] resErr A (afterErr) 1 S lim climErr [] = true)
    (hlim : writesWithin S lim = true)
    (hcov : (A.dirty ++ lim ++ climErr).all (covered [] (exOf [] resErr) A (afterErr)) = true)
    (hlF : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 200))
    (hrcx : S.reg .rcx = some (.ptr 0 536)) (hrsi : S.reg .rsi = some (.var 31))
    (htag : ∀ i < 4, findWrite 0 (536 + i) S.mem = some (.lit 6, i)) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k c.m0 8 (Out c.toHCtx) NoH (afterErr) (PE c)
        (gC [] [] resErr (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  have hreg : (A.envAt k g st.data).regions = [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) hArs, hg.base]
  have hwf := hA.wf
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hb0 : (A.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk01 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hwf)
  -- The walks wrote only in the frame since the entry.
  have hw01 : SameOutside c.m0.dmem st1.data.dmem
      (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
    ((hm.sameOutside_within hwf hlim) p fun hq ↦ hp (inLim_frame H hreg hlF hq)).trans
      (hsame p fun hc ↦ hp (cellW_frame H hc))
  have hPc : SegCallPre c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb st1.data :=
    SegOn.call H.on H.frame H.rsp H.align hr1 (hm.df.trans hdf) hk01 hw01
  have hrdi1 : reg st1.data .rdi = c.R + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 200 = _
    rw [hb0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl, sub8_add _ 200 (by decide)]
  have hrcx1 : reg st1.data .rcx = c.R + 528#64 := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 536 = _
    rw [hb0, show BitVec.ofInt 64 536 = BitVec.ofNat 64 536 from rfl, sub8_add _ 536 (by decide)]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 c.prog := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    exact hg.prog
  -- The error's and the fault's bytes: in the frame.
  have hfE := frame_sub H.toHFrame (j := 200) (n := errBytes) (by decide) (by decide) (by decide)
  have hfF := frame_sub H.toHFrame (j := 536) (n := faultBytes) (by decide) (by decide) (by decide)
  have nwE : NoWrap (c.R + 192#64) errBytes := hfE.1
  have eE : (c.R + 192#64).toNat = c.R.toNat - 8 + 200 := hfE.2.1
  have inE : ∀ p, InRange (c.R + 192#64) errBytes p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p := hfE.2.2
  have eF : (c.R + 528#64).toNat = c.R.toNat - 8 + 536 := hfF.2.1
  have inF : ∀ p, InRange (c.R + 528#64) faultBytes p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p := hfF.2.2
  have hmapE : ∀ {a : BitVec 64} {n : Nat}, (∀ p, InRange a n p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p) → Mapped st1.data.dmem a n :=
    fun hin i hi ↦ hk01 _ (frame_byte H.toHFrame (hin _ (inRange_off0 hi))).1
  have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]; omega),
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  have key : ErrNewPre c.rt c.S c.σ st1.data := by
    unfold ErrNewPre
    rw [hrdi1, hrcx1, hrsi1]
    refine ⟨hPc.rt, hPc.df, hPc.align, ⟨hmapE inE, nwE, fun p ⟨r, hr, hin⟩ ho ↦ ?_,
      fun l hl i hi hin ↦ H.frame.got l hl i hi (inE _ hin), ?_⟩, hmapE inF,
      ⟨hfF.1, ?_, fun i hi ho ↦ (frame_byte H.toHFrame (inF _ (inRange_off0 hi))).2.1 ho⟩, ?_,
      H.toHCore.sitesAt_off st1.data.dmem fun p hp ↦ hw01 p hp,
      H.toHCore.sitesOff hr1 fun p hp ↦ hw01 p hp, H.toHCore.errConstsAt hr1 fun p hp ↦ hw01 p hp⟩
    · rw [List.mem_singleton.1 hr] at hin
      exact (frame_byte H.toHFrame (inE p hin)).2.1 ho
    · rw [hr1]
      unfold Apart
      right
      rw [e2, eE]
      omega
    · rw [hr1]
      unfold Apart
      right
      rw [e2, eF]
      omega
    · unfold Apart
      right
      rw [eE, eF]
      simp only [errBytes]
      omega
  refine Eventually.bind (hA.callS (Stp := AtStop) (B := afterErr) (σ := []) (res := [])
    (resM := resErr) (p := 1) (cp := []) (H' := NoH) (P' := PE c)
    (Rc := RcIns (A.envAt k g st.data) c.toHCtx) hm hpc (hE c.σ) key rfl hok ?_) ?_
  · intro st2 hq
    obtain ⟨hdf2, σ', eb, hrt, hno', hnew, hls, hha⟩ := hq
    rw [hrdi1] at hrt hno' hnew
    -- What the call changes: the error, the callees' outer memory, unmapped bytes.
    have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim (A.envAt k g st.data) climErr a ∨ Out c.toHCtx a ∨ Unm c.m0 a := by
      intro a hne
      have hc : c.σ.own a ∨ scratch st1.data c.S a ∨ InRange (c.R + 192#64) errBytes a ∨
          (st1.data.dmem.get? a).isNone := by
        by_contra hn
        exact hne (hrt.2.2.2.1 a hn)
      rcases hc with h | h | h | h
      · exact .inr (.inl (.inl h))
      · unfold scratch at h
        rw [hr1] at h
        exact .inr (.inl (.inr (.inl h)))
      · rw [ProverX64V3Clmul.Runtime.inRange_iff nwE, eE] at h
        refine .inl (inLim_of (by rw [hreg]; rfl) ?_ ?_) <;>
          rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] <;>
          simp only [errBytes] at h <;> omega
      · exact .inr (.inr (isNone_of_kept hk01 h))
    have hgh : Gh c (gC [] [] resErr (A.envAt k g st.data) st2.data) :=
      ⟨hg.base, hg.fp, hg.prog, hg.pc⟩
    -- The error's capacity, ghost 40.
    obtain ⟨cap, ptr, hcapW, hlt, hptr, heb, hf, -⟩ := hnew
    have ha192 : (A.envAt k g st.data).base 0 + BitVec.ofNat 64 200 = c.R + 192#64 := by
      rw [hb0, sub8_add _ 200 (by decide)]
    have hcap : (gC [] [] resErr (A.envAt k g st.data) st2.data 40).toNat < 2 ^ 63 := by
      show (word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 200)).toNat <
        2 ^ 63
      rw [ha192, word_of_wordAt hcapW, toNat_ofNat_lt (by omega)]
      exact hlt
    -- The fault's tag, stored by the walk, copied into the error.
    have htag1 : ∀ i < 4, st1.data.dmem.get? (c.R + 528#64 + BitVec.ofNat 64 i) =
        some (UInt8.ofNat (6 / 256 ^ i)) := by
      have hbw := hm.bytesAt_write (r := 0) (o := 536) (n := 4) (v := .lit 6)
        (b := c.R - 8#64) (sz := frameBytes + 8) (by rw [hreg]; rfl) (by decide) htag
      intro i hi
      rw [show c.R + 528#64 = c.R - 8#64 + BitVec.ofNat 64 536 from
        (sub8_add _ 536 (by decide)).symm, hbw i (by simpa using hi)]
      interval_cases i <;> rfl
    have hf' : ∀ i < 4, st2.data.dmem.get? (c.R + 192#64 + BitVec.ofNat 64 (24 + i)) =
        some (UInt8.ofNat (6 / 256 ^ i)) := fun i hi ↦ by
      have := hf i (by simp only [faultBytes]; omega)
      rw [hrcx1] at this
      rw [this]
      exact htag1 i hi
    have htagW : ∀ {a : BitVec 64}, (∀ i < 4, a + BitVec.ofNat 64 i =
        c.R + 192#64 + BitVec.ofNat 64 (24 + i)) → WordAt st2.data.dmem a 4 6 :=
      fun ha ↦ wordAt_of_digits (by decide) fun i hi ↦ by rw [ha i hi, hf' i hi]
    have H1 := hPc.held
    have hG : ∀ p, Foot c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb p →
        ¬ InRange (c.R + 192#64) errBytes p :=
      fun p hp hin ↦ foot_not_frame H1 H.frame hp (inE p hin)
    -- The error's blocks, handed out of the runtime's memory or unmapped memory.
    have hfresh : ∀ b ∈ eb, Handed (c.S + 8) c.σ σ' (fun _ ↦ False) c.m0 st2.data
        b.1 b.2 := by
      intro b hb
      obtain ⟨hmap, hnw, hall⟩ := hha b hb
      refine ⟨hmap, hnw, fun i hi ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hall i hi
      refine ⟨?_, h2, fun hs ↦ ?_⟩
      · rcases h1 with h | h | h
        · exact .inl h
        · exact .inr (.inl (isNone_of_kept hk01 h))
        · exact h.elim
      · obtain ⟨hm0, hno, -⟩ := out_window H.toHFrame hr1 hs h3
        rcases h1 with h | h | h
        · exact hno h
        · exact not_isNone_of_isSome (hk01 _ hm0) h
        · exact h
    refine ⟨⟨rc_frame hA hAborn (fun r b n hb i hi ↦ ?_) chg, fun a h ↦ h.out,
      fun r b n hb i hi ↦ RcIns.apart hb hi, hrt.1.2, fun r hr ↦ hrt.1.1 r hr⟩,
      (fun _ h ↦ by cases h), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (gC_gok [] [] resErr _ _) hcov (ha.elim id False.elim)),
      hgh, hdf2, hcap, σ', eb, ⟨hk01.trans hrt.1.2, hrt.2.1, hrt.2.2.1, fun p hp ↦ ?_,
        fun p ho ↦ ?_, hrt.2.2.2.2.2⟩, ?_, fun b ↦ ?_, hfresh, ?_, htagW ?_⟩
    · -- the frame, mapped at the entry
      rw [hreg] at hb
      have hr0 : r < 1 := (List.getElem?_eq_some_iff.mp hb).1
      obtain rfl : r = 0 := by omega
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · -- memory: the call's writes, the walks' in the frame
      refine (hrt.2.2.2.1 p fun h ↦ hp ?_).trans (hw01 p fun hf ↦
        hp (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hf))))))
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr (Or.inr (scratch_W H.toHFrame hr1 h))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (inE p h)))))
      · exact Or.inr (Or.inr (Or.inr (isNone_of_kept hk01 h)))
    · -- the runtime's new memory: none of the error
      rcases hrt.2.2.2.2.1 p ho with h | h | h
      · exact .inl h
      · exact .inr (.inl (isNone_of_kept hk01 h))
      · exact absurd ho (hno' p ⟨_, List.mem_singleton_self _, h⟩)
    · -- the machine, held under the runtime after the call
      refine (H1.agree hrt.1.2 fun p hp ↦ hPc.toSegOn.foot_same hrt hp (hG p hp)).of_rt
        (fun b hb ↦ (hls b).2 (.inl ⟨hb, fun h ↦ by cases h⟩)) fun p hp ho ↦ ?_
      rcases hrt.2.2.2.2.1 p ho with h | h | h
      · exact h
      · exact absurd h (not_isNone_of_isSome (hPc.toSegOn.foot hp).2.2)
      · exact absurd h (hG p hp)
    · -- the live blocks: the segment's and the error's
      rw [tableNew_self, List.append_nil, hls b]
      constructor
      · rintro (⟨hσ, -⟩ | he)
        · by_cases hb : b ∈ c.h.blocks
          · exact .inr (List.mem_append_left _ hb)
          · exact .inl ⟨hσ, hb⟩
        · exact .inr (List.mem_append_right _ he)
      · rintro (⟨hσ, -⟩ | hb)
        · exact .inl ⟨hσ, fun h ↦ by cases h⟩
        · rcases List.mem_append.1 hb with hb | hb
          · exact .inl ⟨(H.on.held.live b hb).1, fun h ↦ by cases h⟩
          · exact .inr hb
    · -- the error at `192(%rsp)`
      refine ⟨cap, ptr, 6, 0, 0, hcapW, hlt, hptr, htagW fun i _ ↦ addr_add _ 24 i,
        fun h ↦ absurd h (by decide), ?_⟩
      rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc]
    · -- the tag at `216(%rsp)`
      intro i _
      rw [addr_add c.R 216 i, addr_add c.R 192 (24 + i), show 216 + i = 192 + (24 + i) by omega]
  · intro st2 h2
    exact .done _ h2

/-! ## The exit -/

/-- **The rows at an exit cut over `rs`**: the rows' area and blocks are no byte the piece or a
callee changed (in no dirty range, not the callees' outer memory, mapped), and the blocks stay
live. -/
theorem rows_at (H : OpPre c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st) (hg : Gh c g) {σ' : RtState}
    (hlive : ∀ b ∈ rowBlocks c.rs, b ∈ σ'.live) : RowsAt σ' st.data.dmem c.R c.s.seg c.rs := by
  have hreg : (B.envAt k g st.data).regions = [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) hrs, hg.base]
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  -- A dirty byte is below `R + 532`.
  have hdirty : ∀ p, InLim (B.envAt k g st.data) dirtyRs p → p.toNat < c.R.toNat + 532 := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [hreg] at hb
    simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h2 <;> omega
  refine H.rows.agree (fun p hp ↦ hA.frame p fun h ↦ ?_) hlive
  rcases hp with hp | ⟨b, hb, hin⟩
  · -- the rows' area: in the frame, above the dirty ranges
    have hp := rowsArea_wide hp
    have hsub := frame_sub H.toHFrame (j := 1160) (n := 304) (by decide) (by decide) (by decide)
    have hpF := hsub.2.2 p hp
    have hp' : c.R.toNat - 8 + 1160 ≤ p.toNat := by
      have := (ProverX64V3Clmul.Runtime.inRange_iff hsub.1).1 hp
      rw [hsub.2.1] at this
      exact this.1
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hpF
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    rcases h with h | h | h | h
    · rw [hd] at h
      have := hdirty p h
      omega
    · exact h
    · exact out_frame H.toHFrame _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact not_isNone_of_isSome hm h
  · -- a row block: apart from the frame, the callees' memory, mapped
    obtain ⟨hσ, hmap, hnw⟩ := H.rows.live b hb
    have hpe : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := base_off _ _
    have hi : (p - b.1).toNat < b.2 := hin
    rcases h with h | h | h | h
    · rw [hd] at h
      obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
      rw [hreg] at hb'
      have hq0 : q.1 = 0 ∧ q.2.2 ≤ frameBytes + 8 := by
        simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide
      rw [hq0.1] at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hpF : InRange (frameReg c.R).1 (frameReg c.R).2 p := by
        have hnw' : NoWrap (c.R - 8#64) frameRegBytes := H.frame.noWrap
        show InRange (c.R - 8#64) frameRegBytes p
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
        simp only [frameRegBytes, frameBytes] at *
        omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw H.frame.noWrap
        (H.rows.frame b hb) hin hpF
    · exact h
    · refine not_out H.toHFrame hnw (fun i hi ho ↦ not_own_of_live H.on.rt.2.2.1 hσ
          (inRange_off0 hi) ho)
        (by have := H.rowsStack b hb; unfold Apart at *; omega)
        (fun r hr ↦ H.rowsSeg b hb r (by
          rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h]))
        (fun r hr ↦ by rw [List.mem_singleton.1 hr]; exact H.rowsTable b hb) _ hi
        (by rw [hpe]; exact h)
    · have := hmap _ hi
      rw [hpe] at this
      exact not_isNone_of_isSome this h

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

/-! ## The body across the store of the error's `u32` at `64(%rsp)` -/

/-- The frame's word at `64(%rsp)`, which the walk after `ExecError::new` writes. -/
abbrev acSlot (c : OpCtx) : BitVec 64 → Prop := InRange (c.R + 64#64) 8

/-- A frame byte at `R + o`, `o ≥ 72`, is not `64(%rsp)`'s. -/
theorem not_acSlot (H : OpPre c) {o : Nat} (h1 : 72 ≤ o) (h2 : o < frameBytes) :
    ¬ acSlot c (c.R + BitVec.ofNat 64 o) := by
  have hX := frame_sub H.toHFrame (j := 72) (n := 8) (by decide) (by decide) (by decide)
  have hO := frame_sub H.toHFrame (j := o + 8) (n := 1) (by omega)
    (by simp only [frameRegBytes, frameBytes] at *; omega) (by decide)
  have nwX : NoWrap (c.R + 64#64) 8 := hX.1
  have eX : (c.R + 64#64).toNat = c.R.toNat - 8 + 72 := hX.2.1
  have eO : (c.R + BitVec.ofNat 64 o).toNat = c.R.toNat - 8 + (o + 8) := by
    have := hO.2.1
    rwa [Nat.add_sub_cancel] at this
  unfold acSlot
  rw [ProverX64V3Clmul.Runtime.inRange_iff nwX, eX, eO]
  omega

/-- `64(%rsp)` is a frame byte. -/
theorem acSlot_frame (H : OpPre c) {p : BitVec 64} (h : acSlot c p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p :=
  (frame_sub H.toHFrame (j := 72) (n := 8) (by decide) (by decide) (by decide)).2.2 p h

/-- **The exit's body where memory changed only at `64(%rsp)`.** -/
theorem errBody_of_frame (H : OpPre c) {tag : Nat} {m1 m2 : MachineData}
    (h : ErrBody c.toHCtx tag m1) (hk : Kept m1.dmem m2.dmem)
    (he : ∀ p, ¬ acSlot c p → m2.dmem.get? p = m1.dmem.get? p) : ErrBody c.toHCtx tag m2 := by
  obtain ⟨σ', eb, ⟨hk0, hinv, hla, hso, hown, hgs⟩, hH, hls, hfr,
    ⟨cap, ptr, tg, cap', ptr', h1, h2, h3, h4, h5, h6⟩, hw⟩ := h
  -- `64(%rsp)` is not the runtime's after the call.
  have hXo : ∀ p, acSlot c p → ¬ σ'.own p := fun p hp ho ↦ by
    obtain ⟨hm, hno, hnb⟩ := frame_byte H.toHFrame (acSlot_frame H hp)
    rcases hown p ho with h | h | h
    · exact hno h
    · exact not_isNone_of_isSome hm h
    · exact hnb h
  have hag : ∀ {a : BitVec 64} {o n : Nat}, a = c.R + BitVec.ofNat 64 o → 72 ≤ o →
      o + n ≤ frameBytes → ∀ i < n,
        m2.dmem.get? (a + BitVec.ofNat 64 i) = m1.dmem.get? (a + BitVec.ofNat 64 i) := by
    intro a o n ha ho hn i hi
    rw [ha, addr_add]
    exact he _ (not_acSlot H (by omega) (by omega))
  have e192 : c.R + 192#64 = c.R + BitVec.ofNat 64 192 := rfl
  have eo : ∀ o, c.R + 192#64 + BitVec.ofNat 64 o = c.R + BitVec.ofNat 64 (192 + o) :=
    fun o ↦ addr_add _ _ _
  refine ⟨σ', eb, ⟨hk0.trans hk, c.rt.inv_frame σ' _ _ hinv fun p ho ↦ he p fun hx ↦ hXo p hx ho,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ ?_, hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := acSlot c) hgs (fun p hp ↦ he p hp)
      fun l hl i hi hx ↦ H.frame.got l hl i hi (acSlot_frame H hx)⟩,
    hH.agree hk fun p hp ↦ he p fun hx ↦ foot_not_frame H.on.held H.frame hp (acSlot_frame H hx),
    hls, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hfr b hb).1 i hi), (hfr b hb).2⟩,
    ⟨⟨cap, ptr, tg, cap', ptr', h1.of_agree (hag e192 (by decide) (by decide)), h2,
      h3.of_agree (hag (eo 8) (by decide) (by decide)), h4.of_agree (hag (eo 24) (by decide)
        (by decide)),
      fun h ↦ (h5 h).imp (·.of_agree (hag (eo 32) (by decide) (by decide)))
        (·.of_agree (hag (eo 40) (by decide) (by decide))), h6⟩,
      hw.of_agree (hag rfl (by decide) (by decide))⟩⟩
  · by_cases hx : acSlot c p
    · exact absurd (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (acSlot_frame H hx)))))) hp
    · exact (he p hx).trans (hso p hp)

/-- **From the cut after `ExecError::new` to its error exit** (10452): the leaf there, its
writes at most `64(%rsp)`, holding the registers the exit copies from (`exitSyms`); the handler
ends with `OpErrOut`, the error stored. -/
theorem err_out (H : OpPre c) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH afterErr (PE c) g st) {S : SState}
    (hm : Match (afterErr.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 10452))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] afterErr exitErr 1 S lim = true)
    (hcov : (afterErr.dirty ++ lim).all (covered [] [] afterErr exitErr) = true)
    (hlim : ∀ q ∈ lim, q = (0, 72, 80)) (hS : exitSyms S = true) :
    OpErrOut c (fw c) (faultTag .outOfMemory) 10452 st'.data := by
  obtain ⟨hg, hdf, -, hbody⟩ := hA.p
  have hreg : (afterErr.envAt k g st.data).regions = [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hX := frame_sub H.toHFrame (j := 72) (n := 8) (by decide) (by decide) (by decide)
  have nwX : NoWrap (c.R + 64#64) 8 := hX.1
  have eX : (c.R + 64#64).toNat = c.R.toNat - 8 + 72 := hX.2.1
  have hsame : ∀ p, ¬ acSlot c p → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim hok) p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      obtain rfl := hlim q hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
      unfold acSlot
      rw [ProverX64V3Clmul.Runtime.inRange_iff nwX, eX]
      omega)
  have hg' : Gh c (gOf [] (afterErr.envAt k g st.data)) := hg
  have hB : At2 k c.m0 8 (Out c.toHCtx) NoH exitErr (fun g _ ↦ Gh c g)
      (gOf [] (afterErr.envAt k g st.data)) st' :=
    hA.next (B := exitErr) (σ := []) (p := 1) hm hpc hok (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        (ha.elim id False.elim))) hg'
  -- The registers the exit copies from.
  set env := afterErr.envAt k g st.data with henv
  have hreg0 : env.regions[0]? = some (c.R - 8#64, frameBytes + 8) := by rw [hreg]; rfl
  have hb0 : env.base 0 = c.R - 8#64 := Env.base_eq hreg0
  -- Bytes of the frame from `192(%rsp)` on are none of `64(%rsp)`'s: kept by the leaf.
  have hkeep : ∀ {o n : Nat}, 192 ≤ o → o + n ≤ frameBytes → ∀ i < n,
      st'.data.dmem.get? (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        st.data.dmem.get? (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho hn i hi ↦ by
    rw [addr_add]
    exact hsame _ (not_acSlot H (by omega) (by omega))
  -- The error's word at `192(%rsp)`, ghost 40 of the cut.
  have hw192 : WordAt st'.data.dmem (c.R + 192#64) 8 ((Sym.var 40).eval env).toNat := by
    have hk := hA.m.known ⟨0, 200, 8, .var 40⟩ (by exact List.mem_singleton_self _)
    have hw : WordAt st.data.dmem (c.R + 192#64) 8 ((Sym.var 40).eval env).toNat :=
      wordAt_of_digits (by have := ((Sym.var 40).eval env).isLt; simpa using this) fun i hi ↦ by
        have e : c.R + 192#64 + BitVec.ofNat 64 i = env.base 0 + BitVec.ofNat 64 (200 + i) := by
          rw [hb0, ← addr_add, sub8_add _ 200 (by decide)]
        rw [e]
        exact (hk i hi).trans (by rw [ProverAsm.Runtime.LibcWitness.byteOf_eq])
    exact hw.of_agree (hkeep (o := 192) (by decide) (by decide))
  -- The error's `u32` at `200(%rsp)`.
  have hf2 := frame_sub H.toHFrame (j := 208) (n := 4) (by decide) (by decide) (by decide)
  have hw200 : WordAt st'.data.dmem (c.R + 200#64) 4 (env.load 0 208 4).toNat := by
    have h := WalkMem.wordAt_load (env := env) (r := 0) (o := 208) (n := 4) hb0
      (by
        rw [sub8_add _ 208 (by decide)]
        exact fun i hi ↦ hA.kept _ (frame_byte H.toHFrame (hf2.2.2 _ (inRange_off0 hi))).1)
      (by decide)
    rw [sub8_add _ 208 (by decide)] at h
    exact h.of_agree (hkeep (o := 200) (by decide) (by decide))
  have hrax : S.reg .rax = some (.var 40) →
      WordAt st'.data.dmem (c.R + 192#64) 8 (reg st'.data .rax).toNat := fun h ↦ by
    show WordAt _ _ 8 (st'.data.regs.get64 .rax).toNat
    rw [hm.regs .rax _ h]
    exact hw192
  have h64 : (∀ i < 8, findWrite 0 (72 + i) S.mem = some (.load 0 208 4, i)) →
      ∃ v, WordAt st'.data.dmem (c.R + 200#64) 4 v ∧ WordAt st'.data.dmem (c.R + 64#64) 8 v :=
    fun hw ↦ by
      have hb := hm.bytesAt_write (r := 0) (o := 72) (n := 8) (b := c.R - 8#64)
        (sz := frameBytes + 8) hreg0 (by decide) hw
      rw [sub8_add _ 72 (by decide)] at hb
      exact ⟨_, hw200, ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf hb⟩
  have hR : ErrExitRegs c 10452 st'.data := by
    simp only [exitSyms, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hS
    exact ⟨hrax hS.1, h64 hS.2⟩
  exact opErrOut_of H (op_end H rfl rfl rfl rfl hB hg' (hm.df.trans hdf))
    (errBody_of_frame H hbody (hm.kept_ro hA.wf) hsame) (fun σ' hl ↦ rows_at H rfl rfl hB hg' hl)
    hR

end

/-! ## The contract -/

@[expose] public section

/-- **`cells`' contract**, the code placed at `k`: from the handler's entry (4650), `put`'s entry
(4669) with the cell `c = fp + o` below `MAX_CELLS` under `PutPre`, the error exit (10452) with
`OutOfMemory`, or a stop entry. -/
def CellsSpec [Host] (k : Nat) (c : OpCtx) (o : Nat) (v : E) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦
      (st.pc = Host.addrOf (k + 4669) ∧ c.fp + o < maxCells ∧
        PutPre c (c.fp + o) c.s v st.data) ∨
      (st.pc = Host.addrOf (k + 10452) ∧ maxCells ≤ c.fp + o ∧
        OpErrOut c (fw c) (faultTag .outOfMemory) 10452 st.data) ∨ AtStop st)
    ⟨c.m0, Host.addrOf (k + 4650)⟩

end

public section

variable [Host] {k : Nat} {c : OpCtx} {o : Nat} {v : E}

/-- **The niche test after `ExecError::new` falls to the error exit**: the leaf to the next cut
is excluded. -/
theorem niche_exit {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH afterErr (PE c) g st)
    (h : niche.eval (afterErr.envAt k g st.data) = false) : False := by
  unfold niche at h
  rw [niche_ne (env := afterErr.envAt k g st.data) hA.p.2.2.1] at h
  exact absurd h (by decide)

omit [Host] in
/-- An entry register holding the op's word: a lane of `v` as a `BitVec`. -/
theorem lane_reg {r : Reg64} {x : UInt64} (h : (reg c.m0 r).toNat = x.toNat) :
    reg c.m0 r = x.toBitVec :=
  BitVec.eq_of_toNat_eq h

/-- **`put`'s entry**: the cut `exitPut` is `PutPre`, the cell below `MAX_CELLS`. -/
theorem put_pre (H : OpPre c) (hS : SetAt c o v) (hF : ArithFrame c) (hfit : CountsFit 1 c.s)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c.toHCtx) NoH exitPut (PF c) g st) (hlt : c.fp + o < maxCells) :
    PutPre c (c.fp + o) c.s v st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  obtain ⟨ho, h8, h16, h24⟩ := hS
  have hfp := H.locals.fpLt
  have hx : o < 2 ^ 32 := by
    have := wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 4) 4
    rw [← ho]; unfold opWord; omega
  have hreg : ∀ r v, exitPut.S.reg r = some v →
      reg st.data r = v.eval (exitPut.envAt k g st.data) := fun r v h ↦ hA.m.regs r v h
  have hE := op_end H rfl rfl rfl rfl hA hg hdf
  have hfix : ∀ r : Reg64, exitPut.S.reg r = some (.var r.idx) → reg st.data r = reg c.m0 r :=
    fun r h ↦ (hreg r _ h).trans (hA.fixed.regs r)
  refine { mid_of_frame H hF hE.rsp hdf hE.r15 hA.kept hsame with
    acLt := hlt
    acW := ?_
    val := ⟨?_, ?_, ?_⟩
    r10 := (hfix .r10 rfl).trans H.r10
    nbump := H.pending.2
    fit := hfit }
  · refine frame_word rfl hA hg (off := 64) List.mem_cons_self ?_ (by
      have : c.fp + o < 2 ^ 28 := hlt
      show c.fp + o < 256 ^ 8
      omega)
    rw [acS_eval (var_reg hA .r8 (H.regs.r8.trans ho)) hg.fp hx hfp,
      toNat_ofNat_lt (by omega), Nat.add_comm]
  · exact (hfix .r13 rfl).trans (lane_reg (H.regs.r13.trans h8))
  · exact (hfix .r12 rfl).trans (lane_reg (H.regs.r12.trans h16))
  · exact (hfix .r14 rfl).trans (lane_reg (H.regs.r14.trans h24))

/-- **`cells`' contract** (`CellsSpec`), its code placed at `k`. -/
theorem cells_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (H : OpPre c)
    (hS : SetAt c o v) (hF : ArithFrame c) (hfit : CountsFit 1 c.s) : CellsSpec k c o v := by
  have hfp := H.locals.fpLt
  have hx : o < 2 ^ 32 := by
    have := wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 4) 4
    rw [← hS.1]; unfold opWord; omega
  have hA := entry_at (k := k) H
  have hmc : maxCells = 268435456 := rfl
  have h8 : (entry.envAt k (gE c) c.m0).vars 8 = BitVec.ofNat 64 o :=
    var_reg hA .r8 (H.regs.r8.trans hS.1)
  have hcS := acS_eval h8 (gE_gh H).fp hx hfp
  refine hA.walk hp wA ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `c` below `MAX_CELLS`: `put`'s entry
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .ult .W64 acS (.lit 268435456)).eval (entry.envAt k (gE c) c.m0) =
        true := hc.1
    rw [Arith.Cells.lt_eval hcS (by omega)] at h0
    have hlt : c.fp + o < maxCells := by
      have := of_decide_eq_true h0
      rw [hmc]; omega
    have hX := next_rs H (A := entry) (B := exitPut) rfl rfl rfl rfl hA hm hpc ok_AX.1 ok_AX.2
      fun q hq ↦ List.mem_singleton.1 hq
    exact .done _ (.inl ⟨hpc, hlt, put_pre H hS hF hfit hX hlt⟩)
  · -- `c` past it: `ExecError::new`, the error exit
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .ult .W64 acS (.lit 268435456)).eval (entry.envAt k (gE c) c.m0) =
        false := hc.1
    rw [Arith.Cells.lt_eval hcS (by omega)] at h0
    have hge : maxCells ≤ c.fp + o := by
      have := of_decide_eq_false h0
      rw [hmc]; omega
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -⟩ := ok_AErr
    refine (err_call hE H (A := entry) rfl rfl hA hm hpc hok hlim hcov (by decide)
      hrsp hrdi hrcx hrsi ok_AErr_tag).bind fun st4 h4 ↦ ?_
    rcases h4 with hE4 | hs
    · refine hE4.walk hp wE ⟨trivial, trivial, trivial⟩
        ⟨fun st5 hl ↦ ?_, fun st5 hl ↦ ?_, trivial⟩
      · obtain ⟨hm, -, hpc⟩ := hl
        exact .done _ (.inr (.inl ⟨hpc, hge,
          err_out H hE4 hm hpc ok_EExit.1 ok_EExit.2 (fun q hq ↦ List.mem_singleton.1 hq)
            ok_ERegs⟩))
      · exact (niche_exit hE4 hl.2.1.1).elim
    · exact .done _ (.inr (.inr hs))

end

#guard_axioms cells_spec

end ProverX64V3Clmul.Execute.SegWalk.Set.Cells
