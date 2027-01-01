module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Steps
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Err
public import ProverX64V3Clmul.Execute.SegWalk.OnStep

/-!
# `walk::<Segment>`'s cell-address checks (x86-64): the error path

A cell past `MAX_CELLS`: the walk stores `Fault::OutOfMemory`'s tag at `528(%rsp)` and calls
`ExecError::new` with the error at `192(%rsp)` (`err_call`, from a cut over `rs` with `PF`); its
result's capacity (ghost 40) is below `2 ^ 63` (`NewErrAt`), so the `Ok` niche test (`-1`) goes to
the error exit (`niche_exit`), whose leaf may store the error's `u32` at a frame word `slot`
below the error (`errBody_of_frame`) and holds the registers the exit copies the error from
(`err_exit`: the exit's body `FrameAddress.ErrBody` and `ErrSrc.Holds`).

All over the piece's entry `z : HCtx` (`HFrame`, `ErrReads`), so that a piece inside a handler
uses them as a piece at the handler's entry does. The call and the exit's leaf hold for any cut,
ghosts' facts `Q`, fault's offset and tag (`err_call_of`, `err_exit_at`, `PQ`): `ErrCall`'s
fault paths are their other instance.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody RcIns rc_frame inLim_of
  frame_sub frame_byte out_window scratch_W word_of_wordAt niche_ne edgeOk2_lim sub8_add
  out_frame toNat_ofNat_lt outOfMemoryTag)

@[expose] public section

/-- The facts after `ExecError::new`, the ghosts' facts `Q`: the direction flag, the error's
capacity (ghost 40) below `2 ^ 63`, the exit's body with the fault's tag `t`. -/
def PQ [Kraken.Labels] (z : HCtx) (Q : (Nat → BitVec 64) → Prop) (t : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Q g ∧ d.df = false ∧ (g 40).toNat < 2 ^ 63 ∧ ErrBody z t d

/-- The facts after `ExecError::new` of `OutOfMemory`: the ghosts (`Gh`), `PQ`'s. -/
def PE [Kraken.Labels] (z : HCtx) (x : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PQ z (Gh z x) outOfMemoryTag

/-- **The registers an exit copies the error from**, at RSP `R`: RAX the error's word at
`192(%rsp)`, and the error's `u32` at `200(%rsp)` in the register's low half or in the frame's
word at `o(%rsp)` (`ErrRegsR`, `ErrRegsW`). -/
def ErrSrc.Holds (R : BitVec 64) (m : MachineData) : ErrSrc → Prop
  | .reg r => WordAt m.dmem (R + 192#64) 8 (NativeRustcX64.reg m .rax).toNat ∧
      WordAt m.dmem (R + 200#64) 4 ((NativeRustcX64.reg m r).setWidth 32).toNat
  | .word o => WordAt m.dmem (R + 192#64) 8 (NativeRustcX64.reg m .rax).toNat ∧
      ∃ v, WordAt m.dmem (R + 200#64) 4 v ∧ WordAt m.dmem (R + BitVec.ofNat 64 o) 8 v

end

public section

/-- **`ErrExitRegs` from the exit's source** (`exitSrc`, `ErrExitRegs`'s table). -/
theorem errExitRegs_of {c : OpCtx} {e : Nat} {src : ErrSrc} {m : MachineData}
    (he : exitSrc e = some src) (h : src.Holds c.R m) : ErrExitRegs c e m := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, h6⟩ :
      e = 9593 ∨ e = 9660 ∨ e = 9884 ∨ e = 9927 ∨ e = 10452 ∨ e = 10464 ∨
        (e ≠ 9593 ∧ e ≠ 9660 ∧ e ≠ 9884 ∧ e ≠ 9927 ∧ e ≠ 10452 ∧ e ≠ 10464) := by omega
  · cases (show some (ErrSrc.reg .rbx) = some src from he); unfold ErrExitRegs; exact h
  · cases (show some (ErrSrc.reg .r12) = some src from he); unfold ErrExitRegs; exact h
  · cases (show some (ErrSrc.word 48) = some src from he); unfold ErrExitRegs; exact h
  · cases (show some (ErrSrc.reg .rbp) = some src from he); unfold ErrExitRegs; exact h
  · cases (show some (ErrSrc.word 64) = some src from he); unfold ErrExitRegs; exact h
  · cases (show some (ErrSrc.reg .r14) = some src from he); unfold ErrExitRegs; exact h
  · have hn : exitSrc e = none := by unfold exitSrc; split <;> simp_all
    rw [hn] at he
    cases he

variable [Host] {E : RunCfg} {k : Nat} {z : HCtx} {x : Nat} {cw : List (Nat × Nat)}

/-- **The fault's tag a walk stores**: the literal `t` (below `2 ^ 32`) in the four bytes at
`o(%rsp)` (region 0's `o + 8`). -/
theorem tag_at {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (hreg : env.regions = [(z.R - 8#64, frameBytes + 8)]) {o t : Nat} (ho : o + 4 ≤ frameBytes)
    (ht : t < 2 ^ 32) (htag : ∀ i < 4, findWrite 0 (o + 8 + i) S.mem = some (.lit t, i)) :
    WordAt d.dmem (z.R + BitVec.ofNat 64 o) 4 t := by
  have hbw := hm.bytesAt_write (r := 0) (o := o + 8) (n := 4) (v := .lit t)
    (b := z.R - 8#64) (sz := frameBytes + 8) (by rw [hreg]; rfl) (by omega) htag
  rw [sub8_add _ (o + 8) (by omega), Nat.add_sub_cancel] at hbw
  refine wordAt_of_digits (by simpa using ht) fun i hi ↦ ?_
  have h := hbw i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at h
  rw [h, ProverAsm.Runtime.LibcWitness.byteOf_eq]
  show some (UInt8.ofNat ((BitVec.ofNat 64 t).toNat / 256 ^ i)) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The call of `ExecError::new`** from any cut `A` over `rs` (its facts `P`; the ghosts' facts
`Q`, which every `gC` after the call keeps; the frame's base and the program in ghosts 17 and
31; memory changed since the entry only in the frame), the call leaf `S` (its check against
`afterErr dl ret`, its writes `lim` in the frame; RDI the error at `192(%rsp)`, RCX the fault at
`o(%rsp)`, RSI the program) with the fault's tag `t` at `o(%rsp)` at the call: at the cut after it
with `PQ z Q t`, or a stop entry in the call. -/
theorem err_call_of (hR : E.Ok) (hE : ExecErrorNewE E z.rt z.S) (hF : E.Full) (hI : HIn E z) (H : HFrame z) (hrd : ErrReads z)
    {A : Cut2} (hArs : A.rs = rs) (hAborn : A.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {Q : (Nat → BitVec 64) → Prop}
    {dl : List (Nat × Nat × Nat)} {ret : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k z.m0 8 (Out z) NoH A P g st)
    (hg17 : g 17 = z.R - 8#64) (hg31 : g 31 = BitVec.ofNat 64 z.prog) (hdf : st.data.df = false)
    (hpre : SameOutside z.m0.dmem st.data.dmem (InRange (frameReg z.R).1 (frameReg z.R).2))
    (hQ : ∀ d : MachineData, Q (gC [] [] resErr (A.envAt k g st.data) d)) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel ret))
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] resErr A (afterErr dl ret) 1 S lim climErr [] = true)
    (hlim : writesWithin S lim = true)
    (hcov : (A.dirty ++ lim ++ climErr).all
      (covered [] (exOf [] resErr) A (afterErr dl ret)) = true)
    (hlF : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 200))
    {o t : Nat} (hrcx : S.reg .rcx = some (.ptr 0 (o + 8))) (hrsi : S.reg .rsi = some (.var 31))
    (ho1 : 192 + errBytes ≤ o) (ho2 : o + faultBytes ≤ 2800) (ht : t < 2 ^ 32) (ht5 : t ≠ 5)
    (htag : WordAt st1.data.dmem (z.R + BitVec.ofNat 64 o) 4 t) :
    Eventually E.tr (fun st2 ↦
      At2 k z.m0 8 (Out z) NoH (afterErr dl ret) (PQ z Q t)
        (gC [] [] resErr (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  set env := A.envAt k g st.data with henv
  have hreg : env.regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [henv, regions_rs (k := k) hArs, hg17]
  have hwf := hA.wf
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hb0 : env.base 0 = z.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr1 : rspOf st1.data = z.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk01 : Kept z.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hwf)
  -- The walks wrote only in the frame since the entry.
  have hw01 : SameOutside z.m0.dmem st1.data.dmem
      (InRange (frameReg z.R).1 (frameReg z.R).2) := fun p hp ↦
    ((hm.sameOutside_within hwf hlim) p fun hq ↦ hp (inLim_frame H hreg hlF hq)).trans (hpre p hp)
  have hPc : SegCallPre z.rt z.S z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb st1.data :=
    SegOn.call H.on H.frame H.rsp H.align hr1 (hm.df.trans hdf) hk01 hw01
  have hrdi1 : reg st1.data .rdi = z.R + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show env.base 0 + BitVec.ofInt 64 200 = _
    rw [hb0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl, sub8_add _ 200 (by decide)]
  have hrcx1 : reg st1.data .rcx = z.R + BitVec.ofNat 64 o := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast, sub8_add _ (o + 8) (by omega), Nat.add_sub_cancel]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 z.prog := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    exact hg31
  -- The error's and the fault's bytes: in the frame.
  have hfE := frame_sub H (j := 200) (n := errBytes) (by decide) (by decide) (by decide)
  have hfF := frame_sub H (j := o + 8) (n := faultBytes) (by omega)
    (by simp only [frameRegBytes, faultBytes] at ho2 ⊢; omega) (by decide)
  rw [Nat.add_sub_cancel] at hfF
  have nwE : NoWrap (z.R + 192#64) errBytes := hfE.1
  have eE : (z.R + 192#64).toNat = z.R.toNat - 8 + 200 := hfE.2.1
  have inE : ∀ p, InRange (z.R + 192#64) errBytes p →
      InRange (frameReg z.R).1 (frameReg z.R).2 p := hfE.2.2
  have eF : (z.R + BitVec.ofNat 64 o).toNat = z.R.toNat - 8 + (o + 8) := hfF.2.1
  have inF : ∀ p, InRange (z.R + BitVec.ofNat 64 o) faultBytes p →
      InRange (frameReg z.R).1 (frameReg z.R).2 p := hfF.2.2
  have hmapE : ∀ {a : BitVec 64} {n : Nat}, (∀ p, InRange a n p →
      InRange (frameReg z.R).1 (frameReg z.R).2 p) → Mapped st1.data.dmem a n :=
    fun hin i hi ↦ hk01 _ (frame_byte H (hin _ (inRange_off0 hi))).1
  have e2 : (z.R - 8#64 - BitVec.ofNat 64 z.S).toNat = z.R.toNat - 8 - z.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]; omega),
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  have key : ErrNewPre z.rt z.S z.σ st1.data := by
    unfold ErrNewPre
    rw [hrdi1, hrcx1, hrsi1]
    obtain ⟨hsa, hso, hec⟩ := hrd st1.data hr1 fun p hp ↦ hw01 p hp
    refine ⟨hPc.rt, hPc.df.df, hPc.align, ⟨hmapE inE, nwE, fun p ⟨r, hr, hin⟩ ho ↦ ?_,
      fun l hl i hi hin ↦ H.frame.got l hl i hi (inE _ hin), ?_⟩, hmapE inF,
      ⟨hfF.1, ?_, fun i hi ho ↦ (frame_byte H (inF _ (inRange_off0 hi))).2.1 ho⟩, ?_,
      hsa, hso, hec⟩
    · rw [List.mem_singleton.1 hr] at hin
      exact (frame_byte H (inE p hin)).2.1 ho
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
      simp only [errBytes] at ho1 ⊢
      omega
  refine Eventually.bindR (At2.callSR hA (Stp := E.Stp) (B := afterErr dl ret) (σ := []) (res := [])
    (resM := resErr) (p := 1) (cp := []) (H' := NoH) (P' := PQ z Q t)
    (Rc := RcIns env z) hm hpc (hE z.σ) ⟨key, hI.errIn hR hr1 (fun p hp ↦ hw01 p hp) (by rw [hrdi1]; exact inE) (by rw [hrcx1]; exact inF) hrsi1 hPc.toSegOn rfl⟩ rfl hok ?_) ?_
  · intro st2 hq
    obtain ⟨hdf2, σ', eb, hrt, hno', hnew, hls, hha, hhk2⟩ := hq
    have hkr : Kept st1.data.dmem st2.data.dmem := hF.kept (hI.rt ▸ hPc.rt.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := fun _ ↦ False)
      (fun _ h ↦ h.elim) hrt.1.2
    rw [hrdi1] at hrt hno' hnew
    -- What the call changes: the error, the callees' outer memory, unmapped bytes.
    have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim env climErr a ∨ Out z a ∨ Unm z.m0 a := by
      intro a hne
      have hc : z.σ.own a ∨ scratch st1.data z.S a ∨ InRange (z.R + 192#64) errBytes a ∨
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
    -- The error's capacity, ghost 40.
    obtain ⟨cap, ptr, hcapW, hlt, hptr, heb, hf, -⟩ := hnew
    have ha192 : env.base 0 + BitVec.ofNat 64 200 = z.R + 192#64 := by
      rw [hb0, sub8_add _ 200 (by decide)]
    have hcap : (gC [] [] resErr env st2.data 40).toNat < 2 ^ 63 := by
      show (word st2.data.dmem (env.base 0 + BitVec.ofNat 64 200)).toNat < 2 ^ 63
      rw [ha192, word_of_wordAt hcapW, toNat_ofNat_lt (by omega)]
      exact hlt
    -- The fault's tag, at the call, copied into the error.
    have hf' : ∀ i < 4, st2.data.dmem.get? (z.R + 192#64 + BitVec.ofNat 64 (24 + i)) =
        some (UInt8.ofNat (t / 256 ^ i)) := fun i hi ↦ by
      have := hf i (by simp only [faultBytes]; omega)
      rw [hrcx1] at this
      rw [this]
      exact ProverX64V3Clmul.Hints.get?_of_wordAt htag hi
    have htagW : ∀ {a : BitVec 64}, (∀ i < 4, a + BitVec.ofNat 64 i =
        z.R + 192#64 + BitVec.ofNat 64 (24 + i)) → WordAt st2.data.dmem a 4 t :=
      fun ha ↦ wordAt_of_digits (by simpa using ht) fun i hi ↦ by rw [ha i hi, hf' i hi]
    have H1 := hPc.held
    have hG : ∀ p, Foot z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb p →
        ¬ InRange (z.R + 192#64) errBytes p :=
      fun p hp hin ↦ foot_not_frame H1 H.frame hp (inE p hin)
    -- The error's blocks, handed out of the runtime's memory or unmapped memory.
    have hfresh : ∀ b ∈ eb, Handed (z.S + 8) z.σ σ' (fun _ ↦ False) z.m0 st2.data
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
      · obtain ⟨hm0, hno, -⟩ := out_window H hr1 hs h3
        rcases h1 with h | h | h
        · exact hno h
        · exact not_isNone_of_isSome (hk01 _ hm0) h
        · exact h
    refine ⟨⟨rc_frame hA hAborn (fun r b n hb i hi ↦ ?_) chg, fun a h ↦ h.out,
      fun r b n hb i hi ↦ RcIns.apart hb hi, hkr, fun r hr ↦ hrt.1.1 r hr⟩,
      (fun _ h ↦ by cases h), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (gC_gok [] [] resErr _ _) hcov (ha.elim id False.elim)),
      hQ st2.data, hdf2, hcap, σ', eb, ⟨fun p _ ↦ (hk01.trans hkr) p, hrt.2.1, hrt.2.2.1, fun p hp ↦ ?_,
        fun p ho ↦ ?_, hrt.2.2.2.2.2⟩, ?_, fun b ↦ ?_, hfresh,
        (HoleKept.of_sameOutside hw01 fun p hp ↦ mapped_byte H.frame.mapped hp).trans hhk2, ?_,
        htagW ?_⟩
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
      · exact Or.inr (Or.inl (Or.inr (Or.inr (scratch_W H hr1 h))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (inE p h)))))
      · exact Or.inr (Or.inr (Or.inr (isNone_of_kept hk01 h)))
    · -- the runtime's new memory: none of the error
      rcases hrt.2.2.2.2.1 p ho with h | h | h
      · exact .inl h
      · exact .inr (.inl (isNone_of_kept hk01 h))
      · exact absurd ho (hno' p ⟨_, List.mem_singleton_self _, h⟩)
    · -- the machine, held under the runtime after the call
      refine (H1.agree hkr fun p hp ↦ hPc.toSegOn.foot_same hrt hp (hG p hp)).of_rt
        (fun b hb ↦ (hls b).2 (.inl ⟨hb, fun h ↦ by cases h⟩)) fun p hp ho ↦ ?_
      rcases hrt.2.2.2.2.1 p ho with h | h | h
      · exact h
      · exact absurd h (not_isNone_of_isSome (hPc.toSegOn.foot hp).2.2)
      · exact absurd h (hG p hp)
    · -- the live blocks: the segment's and the error's
      rw [tableNew_self, List.append_nil, hls b]
      constructor
      · rintro (⟨hσ, -⟩ | he)
        · by_cases hb : b ∈ z.h.blocks
          · exact .inr (List.mem_append_left _ hb)
          · exact .inl ⟨hσ, hb⟩
        · exact .inr (List.mem_append_right _ he)
      · rintro (⟨hσ, -⟩ | hb)
        · exact .inl ⟨hσ, fun h ↦ by cases h⟩
        · rcases List.mem_append.1 hb with hb | hb
          · exact .inl ⟨(H.on.held.live b hb).1, fun h ↦ by cases h⟩
          · exact .inr hb
    · -- the error at `192(%rsp)`
      refine ⟨cap, ptr, t, 0, 0, hcapW, hlt, hptr, htagW fun i _ ↦ addr_add _ 24 i,
        fun h ↦ absurd h ht5, ?_⟩
      rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc, ht5]
    · -- the tag at `216(%rsp)`
      intro i _
      rw [addr_add z.R 216 i, addr_add z.R 192 (24 + i), show 216 + i = 192 + (24 + i) by omega]
  · intro st2 h2
    exact .done _ h2

/-- **The call of `ExecError::new`** from a cut `A` over `rs` (`PF`), the call leaf `S`
(`CallOk`, `OutOfMemory`'s tag `6` stored at `528(%rsp)`): at the cut after it
(`afterErr dl ret`) with `PE`, or a stop entry in the call (`err_call_of`). -/
theorem err_call (hR : E.Ok) (hE : ExecErrorNewE E z.rt z.S) (hF : E.Full) (hI : HIn E z) (H : HFrame z) (hrd : ErrReads z)
    (hcw : cwOk cw = true) {A : Cut2} (hArs : A.rs = rs) (hAborn : A.born = [])
    {dl : List (Nat × Nat × Nat)} {ret : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k z.m0 8 (Out z) NoH A (PF z x cw) g st) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel ret))
    {lim : List (Nat × Nat × Nat)} (hok : CallOk dl A ret S lim) :
    Eventually E.tr (fun st2 ↦
      At2 k z.m0 8 (Out z) NoH (afterErr dl ret) (PE z x)
        (gC [] [] resErr (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hok, hlim, hcov, hlF, hrsp, hrdi, hrcx, hrsi, htag⟩ := hok
  obtain ⟨hg, hdf, hsame⟩ := hA.p
  have hreg : (A.envAt k g st.data).regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) hArs, hg.base]
  exact err_call_of (o := 528) hR hE hF hI H hrd hArs hAborn hA hg.base hg.prog hdf
    (fun p hp ↦ hsame p fun hc ↦ hp (cw_frame H hcw hc))
    (fun _ ↦ ⟨hg.base, hg.fp, hg.prog, hg.pc, hg.hi⟩) hm hpc hok hlim hcov hlF hrsp hrdi hrcx hrsi
    (by decide) (by decide) (by decide) (by decide)
    (tag_at hm hreg (by decide) (by decide) htag)

/-- **The niche test after `ExecError::new` falls to the error exit**: the leaf to the next cut
is excluded. -/
theorem niche_exit {dl : List (Nat × Nat × Nat)} {ret : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k z.m0 8 (Out z) NoH (afterErr dl ret) (PE z x) g st)
    (h : niche.eval ((afterErr dl ret).envAt k g st.data) = false) : False := by
  unfold niche at h
  rw [niche_ne (env := (afterErr dl ret).envAt k g st.data) hA.p.2.2.1] at h
  exact absurd h (by decide)

/-! ## The body across the store of the error's `u32` at `slot(%rsp)` -/

/-- A frame byte at `R + o`, `o ≥ slot + 8`, is not the word at `slot(%rsp)`'s. -/
theorem not_slot (H : HFrame z) {slot o : Nat} (hs : slot + 8 ≤ o) (ho : o < frameBytes) :
    ¬ InRange (z.R + BitVec.ofNat 64 slot) 8 (z.R + BitVec.ofNat 64 o) := by
  obtain ⟨nwX, eX, -⟩ := frame_at H (o := slot) (n := 8) (by decide)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt hs ho))
  obtain ⟨-, eO, -⟩ := frame_at H (o := o) (n := 1) (by decide) ho
  rw [ProverX64V3Clmul.Runtime.inRange_iff nwX, eX, eO]
  omega

/-- The segment's blocks are in the machine's footprint. -/
theorem foot_blocks {p : BitVec 64} (h : InRegions z.h.blocks p) : Foot z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb p := by
  obtain ⟨r, hr, hin⟩ := h
  refine .inl ⟨r, ?_, hin⟩
  simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
  tauto

/-- **The exit's body where memory changed only at `slot(%rsp)`**, a word below the error. -/
theorem errBody_of_frame (H : HFrame z) {slot : Nat} (hs : slot + 8 ≤ 192) {tag : Nat}
    {m1 m2 : MachineData} (h : ErrBody z tag m1) (hk : Kept m1.dmem m2.dmem)
    (he : ∀ p, ¬ InRange (z.R + BitVec.ofNat 64 slot) 8 p → m2.dmem.get? p = m1.dmem.get? p) :
    ErrBody z tag m2 := by
  obtain ⟨σ', eb, ⟨hk0, hinv, hla, hso, hown, hgs⟩, hH, hls, hfr, hhk,
    ⟨cap, ptr, tg, cap', ptr', h1, h2, h3, h4, h5, h6⟩, hw⟩ := h
  have hsF : ∀ p, InRange (z.R + BitVec.ofNat 64 slot) 8 p →
      InRange (frameReg z.R).1 (frameReg z.R).2 p :=
    (frame_at H (o := slot) (n := 8) (by decide) (by unfold frameBytes; omega)).2.2
  -- The slot is not the runtime's after the call.
  have hXo : ∀ p, InRange (z.R + BitVec.ofNat 64 slot) 8 p → ¬ σ'.own p := fun p hp ho ↦ by
    obtain ⟨hm, hno, hnb⟩ := frame_byte H (hsF p hp)
    rcases hown p ho with h | h | h
    · exact hno h
    · exact not_isNone_of_isSome hm h
    · exact hnb h
  have hag : ∀ {a : BitVec 64} {o n : Nat}, a = z.R + BitVec.ofNat 64 o → 192 ≤ o →
      o + n ≤ frameBytes → ∀ i < n,
        m2.dmem.get? (a + BitVec.ofNat 64 i) = m1.dmem.get? (a + BitVec.ofNat 64 i) := by
    intro a o n ha ho hn i hi
    rw [ha, addr_add]
    exact he _ (not_slot H (by omega) (by omega))
  have e192 : z.R + 192#64 = z.R + BitVec.ofNat 64 192 := rfl
  have eo : ∀ o, z.R + 192#64 + BitVec.ofNat 64 o = z.R + BitVec.ofNat 64 (192 + o) :=
    fun o ↦ addr_add _ _ _
  refine ⟨σ', eb, ⟨fun p hp hm ↦ hk _ (hk0 p hp hm), z.rt.inv_frame σ' _ _ hinv fun p ho ↦ he p fun hx ↦ hXo p hx ho,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ ?_, hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside
      (W := InRange (z.R + BitVec.ofNat 64 slot) 8) hgs.1 (fun p hp ↦ he p hp)
      (fun l hl i hi hx ↦ H.frame.got l hl i hi (hsF _ hx)), hgs.2⟩,
    hH.agree hk fun p hp ↦ he p fun hx ↦ foot_not_frame H.on.held H.frame hp (hsF p hx),
    hls, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hfr b hb).1 i hi), (hfr b hb).2⟩,
    hhk.trans (HoleKept.of_sameOutside (R := InRange (z.R + BitVec.ofNat 64 slot) 8) he
      fun p hp ↦ hk0 _ (not_or.mpr ⟨(frame_byte H (hsF p hp)).2.1, fun hb ↦ foot_not_frame H.on.held H.frame (foot_blocks hb) (hsF p hp)⟩)
        (mapped_byte H.frame.mapped (hsF p hp))),
    ⟨⟨cap, ptr, tg, cap', ptr', h1.of_agree (hag e192 (by decide) (by decide)), h2,
      h3.of_agree (hag (eo 8) (by decide) (by decide)), h4.of_agree (hag (eo 24) (by decide)
        (by decide)),
      fun h ↦ (h5 h).imp (·.of_agree (hag (eo 32) (by decide) (by decide)))
        (·.of_agree (hag (eo 40) (by decide) (by decide))), h6⟩,
      hw.of_agree (hag rfl (by decide) (by decide))⟩⟩
  · by_cases hx : InRange (z.R + BitVec.ofNat 64 slot) 8 p
    · exact absurd (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (hsF p hx)))))) hp
    · exact (he p hx).trans (hso p hp)

/-- **From the cut after `ExecError::new` to its error exit `e`**, for any ghosts' facts `Q` (the
frame's base in ghost 17) and fault's tag `t`: a leaf at `e` that writes at most the word at
`slot(%rsp)`; at the exit cut with `Q` and the direction flag, the exit's body, memory as before
the leaf off the slot. -/
theorem err_exit_at (H : HFrame z) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ {g}, Q g → g 17 = z.R - 8#64) {t : Nat} {dl : List (Nat × Nat × Nat)} {ret e : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH (afterErr dl ret) (PQ z Q t) g st) {S : SState}
    (hm : Match ((afterErr dl ret).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + e)) {lim : List (Nat × Nat × Nat)} {slot : Nat}
    (hok : edgeOk2 [] (afterErr dl ret) (exitErr dl e) 1 S lim = true)
    (hcov : ((afterErr dl ret).dirty ++ lim).all
      (covered [] [] (afterErr dl ret) (exitErr dl e)) = true)
    (hlim : ∀ q ∈ lim, q = (0, slot + 8, slot + 16)) (hs : slot + 8 ≤ 192) :
    At2 k z.m0 8 (Out z) NoH (exitErr dl e) (fun g d ↦ Q g ∧ d.df = false)
        (gOf [] ((afterErr dl ret).envAt k g st.data)) st' ∧
      ErrBody z t st'.data ∧
      ∀ p, ¬ InRange (z.R + BitVec.ofNat 64 slot) 8 p → st'.data.dmem.get? p = st.data.dmem.get? p := by
  obtain ⟨hg, hdf, -, hbody⟩ := hA.p
  have hreg : ((afterErr dl ret).envAt k g st.data).regions =
      [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hQ hg]
  obtain ⟨nwX, eX, -⟩ := frame_at H (o := slot) (n := 8) (by decide)
    (by unfold frameBytes; omega)
  have hsame : ∀ p, ¬ InRange (z.R + BitVec.ofNat 64 slot) 8 p →
      st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim hok) p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      obtain rfl := hlim q hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      rw [base_toNat H] at h1 h2
      rw [ProverX64V3Clmul.Runtime.inRange_iff nwX, eX]
      omega)
  refine ⟨hA.next (B := exitErr dl e) (σ := []) (p := 1) hm hpc hok (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        (ha.elim id False.elim))) ⟨hg, hm.df.trans hdf⟩,
    errBody_of_frame H hs hbody (hm.kept_ro hA.wf) hsame, hsame⟩

/-- **From the cut after `ExecError::new` to its error exit `e`** (`ExitOk`): the leaf at `e`, its
writes at most the word at `slot(%rsp)`; at the exit cut with the ghosts, the exit's body, the
registers the exit copies from (`err_exit_at`). -/
theorem err_exit (H : HFrame z) {dl : List (Nat × Nat × Nat)} {ret e : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH (afterErr dl ret) (PE z x) g st) {S : SState}
    (hm : Match ((afterErr dl ret).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + e)) {lim : List (Nat × Nat × Nat)} {slot : Nat}
    {src : ErrSrc} (hok : ExitOk dl ret e S lim slot src) (hs : slot + 8 ≤ 192) :
    At2 k z.m0 8 (Out z) NoH (exitErr dl e) (fun g d ↦ Gh z x g ∧ d.df = false)
        (gOf [] ((afterErr dl ret).envAt k g st.data)) st' ∧
      ErrBody z outOfMemoryTag st'.data ∧ src.Holds z.R st'.data := by
  obtain ⟨hok, hcov, hlim, hS, hfits⟩ := hok
  obtain ⟨hB, hbody, hsame⟩ := err_exit_at (Q := Gh z x) H (fun hg ↦ hg.base) hA hm hpc hok hcov
    hlim hs
  obtain ⟨hg, -, -, -⟩ := hA.p
  have hreg : ((afterErr dl ret).envAt k g st.data).regions =
      [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  -- The registers the exit copies from.
  set env := (afterErr dl ret).envAt k g st.data with henv
  have hreg0 : env.regions[0]? = some (z.R - 8#64, frameBytes + 8) := by rw [hreg]; rfl
  have hb0 : env.base 0 = z.R - 8#64 := Env.base_eq hreg0
  -- Bytes of the frame from `192(%rsp)` on are not the slot's: kept by the leaf.
  have hkeep : ∀ {o n : Nat}, 192 ≤ o → o + n ≤ frameBytes → ∀ i < n,
      st'.data.dmem.get? (z.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        st.data.dmem.get? (z.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho hn i hi ↦ by
    rw [addr_add]
    exact hsame _ (not_slot H (by omega) (by omega))
  -- The error's word at `192(%rsp)`, ghost 40 of the cut.
  have hw192 : WordAt st'.data.dmem (z.R + 192#64) 8 ((Sym.var 40).eval env).toNat := by
    have hk := hA.m.known ⟨0, 200, 8, .var 40⟩ (by exact List.mem_singleton_self _)
    have hw : WordAt st.data.dmem (z.R + 192#64) 8 ((Sym.var 40).eval env).toNat :=
      wordAt_of_digits (by have := ((Sym.var 40).eval env).isLt; simpa using this) fun i hi ↦ by
        have e : z.R + 192#64 + BitVec.ofNat 64 i = env.base 0 + BitVec.ofNat 64 (200 + i) := by
          rw [hb0, ← addr_add, sub8_add _ 200 (by decide)]
        rw [e]
        exact (hk i hi).trans (by rw [ProverAsm.Runtime.LibcWitness.byteOf_eq])
    exact hw.of_agree (hkeep (o := 192) (by decide) (by decide))
  -- The error's `u32` at `200(%rsp)`.
  have hf2 := frame_sub H (j := 208) (n := 4) (by decide) (by decide) (by decide)
  have hw200 : WordAt st'.data.dmem (z.R + 200#64) 4 (env.load 0 208 4).toNat := by
    have h := SegWalk.wordAt_load (env := env) (r := 0) (o := 208) (n := 4) hb0
      (by
        rw [sub8_add _ 208 (by decide)]
        exact fun i hi ↦ hA.kept _ (frame_byte H (hf2.2.2 _ (inRange_off0 hi))).1)
      (by decide)
    rw [sub8_add _ 208 (by decide)] at h
    exact h.of_agree (hkeep (o := 200) (by decide) (by decide))
  have hrax : S.reg .rax = some (.var 40) →
      WordAt st'.data.dmem (z.R + 192#64) 8 (reg st'.data .rax).toNat := fun h ↦ by
    show WordAt _ _ 8 (st'.data.regs.get64 .rax).toNat
    rw [hm.regs .rax _ h]
    exact hw192
  refine ⟨hB, hbody, ?_⟩
  cases src with
  | reg r =>
    simp only [exitSyms, Bool.and_eq_true, beq_iff_eq] at hS
    have hlt : (env.load 0 208 4).toNat < 2 ^ 32 := by
      rw [← hw200.2]
      exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
    refine ⟨hrax hS.1, ?_⟩
    show WordAt _ _ 4 ((st'.data.regs.get64 r).setWidth 32).toNat
    rw [hm.regs r _ hS.2, BitVec.toNat_setWidth]
    show WordAt _ _ 4 ((env.load 0 208 4).toNat % 2 ^ 32)
    rw [Nat.mod_eq_of_lt hlt]
    exact hw200
  | word o =>
    simp only [exitSyms, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hS
    simp only [ErrSrc.fits, decide_eq_true_eq] at hfits
    have hb := hm.bytesAt_write (r := 0) (o := o + 8) (n := 8) (b := z.R - 8#64)
      (sz := frameBytes + 8) hreg0 (by unfold frameBytes; omega) hS.2
    rw [sub8_add _ (o + 8) (by omega), Nat.add_sub_cancel] at hb
    exact ⟨hrax hS.1, _, hw200, ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf hb⟩

end

end ProverX64V3Clmul.Execute.SegWalk.CellsKit
