module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cell
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RunIn

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): `ExecError::new`, the error anywhere

The handler's error paths call `ExecError::new(eo(%rsp), program, pc, fo(%rsp))` with the error
at `528`, `848` or `1536(%rsp)`, not at `192` as the other handlers' (`CellsKit.err_call_of`).
This module is `CellsKit.err_call_of` for any error offset `eo`, over a piece's entry `z : HCtx`
(`HFrame`, `CellsKit.ErrReads`):

- `afterErrAt dl ret eo`: the cut after the call, the error's capacity (ghost 40) the word at
  `eo(%rsp)`;
- `ErrBodyAt z eo t d`: `FrameAddress.ErrBody` with the error at `eo(%rsp)`;
- `Keep z d`: memory as at the entry but for the runtime's, the callees' stack, the frame and
  unmapped bytes;
- `err_call_at`: the call from any cut over `CellsKit.rs`, to `afterErrAt` with `PQ`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH RcIns rc_frame inLim_of frame_sub
  frame_byte out_window scratch_W word_of_wordAt edgeOk2_lim sub8_add toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (rs frameBytes mkCut regions_rs inLim_frame
  ErrReads)

@[expose] public section

/-- **The cut after `ExecError::new`** returning at `ret`, the error at `eo(%rsp)`: its capacity
ghost 40. -/
def afterErrAt (dl : List (Nat × Nat × Nat)) (ret eo : Nat) : Cut2 :=
  mkCut dl ret [(.rsp, .ptr 0 8)] [⟨0, eo + 8, 8, .var 40⟩]

/-- The call's memory result: the error's capacity, ghost 40. -/
def resErrAt (eo : Nat) : List (Nat × Nat × Nat) := [(0, eo + 8, 40)]

/-- The error's 104 bytes, which `ExecError::new` writes. -/
def climErrAt (eo : Nat) : List (Nat × Nat × Nat) := [(0, eo + 8, eo + 112)]

/-- **An error exit's body**, the machine `z.s` unchanged, the error at `eo(%rsp)`
(`FrameAddress.ErrBody`'s with `ErrStoredAt`). -/
def ErrBodyAt [Kraken.Labels] (z : HCtx) (eo tag : Nat) (m : MachineData) : Prop :=
  ∃ σ' eb, ProverX64V3Clmul.KeccakGkr.Frame z.rt z.σ σ'
      (fun p ↦ SegW z.sa z.h z.s.seg z.pg z.n p ∨ TableMem z.tb p ∨ z.W p)
      (InRegions z.h.blocks) z.m0 m ∧
    SegHeld σ' m.dmem z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb ∧
    LiveSwap z.σ σ' z.h.blocks (z.h.blocks ++ tableNew z.tb z.tb ++ eb) ∧
    (∀ b ∈ eb, Handed (z.S + 8) z.σ σ' (fun _ ↦ False) z.m0 m b.1 b.2) ∧ HoleKept z.m0 m ∧
    ErrStoredAt z eo tag eb m

/-- **Memory as at the entry** but for the runtime's bytes, the callees' stack, the frame and
the entry's unmapped bytes. -/
def Keep (z : HCtx) (d : MachineData) : Prop :=
  ∀ p, ¬ z.σ.own p → ¬ z.below p → ¬ InRange (frameReg z.R).1 (frameReg z.R).2 p →
    (z.m0.dmem.get? p).isSome → d.dmem.get? p = z.m0.dmem.get? p

/-- **The facts after `ExecError::new`**, the error at `eo(%rsp)`: the ghosts' facts `Q`, the
direction flag, the error's capacity (ghost 40) below `2 ^ 63`, the exit's body, memory kept. -/
def PQ [Kraken.Labels] (z : HCtx) (eo : Nat) (Q : (Nat → BitVec 64) → Prop) (t : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Q g ∧ d.df = false ∧ (g 40).toNat < 2 ^ 63 ∧ ErrBodyAt z eo t d ∧ Keep z d

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {z : HCtx}

/-- **A cut over the frame alone is within the run's bytes.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Under.cut_rs (hp : Under ρ k z) {A : Cut2} (hrs : A.rs = rs) {g : Nat → BitVec 64} (hg : g 17 = z.R - 8#64)
    (d : DataMem) : A.In (ρ.Rd d) (ρ.Wr d) g := hp.hin.cut hp.ok ((CellsKit.regions_rs' hrs).trans (by rw [hg])) d

/-- **The body where memory reads the same.** -/
theorem ErrBodyAt.of_same {eo tag : Nat} {m1 m2 : MachineData} (h : ErrBodyAt z eo tag m1)
    (he : ∀ p, m2.dmem.get? p = m1.dmem.get? p) : ErrBodyAt z eo tag m2 := by
  obtain ⟨σ', eb, ⟨hk, hinv, hla, hso, hown, hgs⟩, hH, hls, hfr, hhk,
    ⟨cap, ptr, tg, cap', ptr', h1, h2, h3, h4, h5, h6⟩, hw⟩ := h
  have hk12 : Kept m1.dmem m2.dmem := fun p hp ↦ by rw [he]; exact hp
  have hag : ∀ {a : BitVec 64} {n : Nat}, ∀ i < n,
      m2.dmem.get? (a + BitVec.ofNat 64 i) = m1.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun _ _ ↦ he _
  exact ⟨σ', eb, ⟨fun p hp hm ↦ hk12 p (hk p hp hm), z.rt.inv_frame σ' _ _ hinv fun p _ ↦ he p,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk12, fun p hp ↦ (he p).trans (hso p hp), hown,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside (W := fun _ ↦ False) hgs.1 (fun p _ ↦ he p)
      (fun _ _ _ _ h ↦ h), hgs.2⟩,
    hH.agree hk12 fun p _ ↦ he p, hls,
    fun b hb ↦ ⟨fun i hi ↦ by rw [he]; exact (hfr b hb).1 i hi, (hfr b hb).2⟩,
    fun p hp hn ↦ by rw [he]; exact hhk p hp hn,
    ⟨⟨cap, ptr, tg, cap', ptr', h1.of_agree hag, h2, h3.of_agree hag, h4.of_agree hag,
      fun h ↦ (h5 h).imp (·.of_agree hag) (·.of_agree hag), h6⟩, hw.of_agree hag⟩⟩

/-- **The call of `ExecError::new`, the error at `eo(%rsp)`**, from any cut `A` over `rs` (its
facts `P`; the ghosts' facts `Q`, which every `gC` after the call keeps; the frame's base and the
program in ghosts 17 and 31; memory changed since the entry only in the frame), the call leaf `S`
(its check against `afterErrAt dl ret eo`, its writes `lim` in the frame; RDI the error at
`eo(%rsp)`, RCX the fault at `fo(%rsp)`, RSI the program; the two in the frame above the return
slot, apart) with the fault's tag `t` at `fo(%rsp)` at the call: at the cut after it with
`PQ z eo Q t`, or a stop entry in the call. `CellsKit.err_call_of` for any `eo`. -/
theorem err_call_at (hp : Under ρ k z) (hE : ExecErrorNewE ρ z.rt z.S) (H : HFrame z) (hrd : ErrReads z)
    {A : Cut2} (hArs : A.rs = rs) (hAborn : A.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {Q : (Nat → BitVec 64) → Prop}
    {dl : List (Nat × Nat × Nat)} {ret eo fo : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k z.m0 8 (Out z) NoH A P g st)
    (hg17 : g 17 = z.R - 8#64) (hg31 : g 31 = BitVec.ofNat 64 z.prog) (hdf : st.data.df = false)
    (hpre : SameOutside z.m0.dmem st.data.dmem (InRange (frameReg z.R).1 (frameReg z.R).2))
    (hQ : ∀ d : MachineData, Q (gC [] [] (resErrAt eo) (A.envAt k g st.data) d)) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel ret))
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] (resErrAt eo) A (afterErrAt dl ret eo) 1 S lim (climErrAt eo) [] = true)
    (hlim : writesWithin S lim = true)
    (hcov : (A.dirty ++ lim ++ climErrAt eo).all
      (covered [] (exOf [] (resErrAt eo)) A (afterErrAt dl ret eo)) = true)
    (hlF : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 ((eo + 8 : Nat) : Int)))
    {t : Nat} (hrcx : S.reg .rcx = some (.ptr 0 ((fo + 8 : Nat) : Int)))
    (hrsi : S.reg .rsi = some (.var 31))
    (heo : 8 ≤ eo ∧ eo + 8 + errBytes ≤ frameRegBytes)
    (hfo : 8 ≤ fo ∧ fo + 8 + faultBytes ≤ frameRegBytes)
    (hEF : eo + errBytes ≤ fo ∨ fo + faultBytes ≤ eo) (ht : t < 2 ^ 32) (ht5 : t ≠ 5)
    (htag : WordAt st1.data.dmem (z.R + BitVec.ofNat 64 fo) 4 t) :
    Eventually ρ.tr (fun st2 ↦
      At2 k z.m0 8 (Out z) NoH (afterErrAt dl ret eo) (PQ z eo Q t)
        (gC [] [] (resErrAt eo) (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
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
  have hrdi1 : reg st1.data .rdi = z.R + BitVec.ofNat 64 eo := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show env.base 0 + BitVec.ofInt 64 ((eo + 8 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast, sub8_add _ (eo + 8) (by omega), Nat.add_sub_cancel]
  have hrcx1 : reg st1.data .rcx = z.R + BitVec.ofNat 64 fo := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show env.base 0 + BitVec.ofInt 64 ((fo + 8 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast, sub8_add _ (fo + 8) (by omega), Nat.add_sub_cancel]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 z.prog := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    exact hg31
  -- The error's and the fault's bytes: in the frame.
  have nE : errBytes = 104 := rfl
  have nF : faultBytes = 72 := rfl
  have hfE := frame_sub H (j := eo + 8) (n := errBytes) (by omega) heo.2 (by decide)
  have hfF := frame_sub H (j := fo + 8) (n := faultBytes) (by omega) hfo.2 (by decide)
  rw [Nat.add_sub_cancel] at hfE hfF
  have nwE : NoWrap (z.R + BitVec.ofNat 64 eo) errBytes := hfE.1
  have eE : (z.R + BitVec.ofNat 64 eo).toNat = z.R.toNat - 8 + (eo + 8) := hfE.2.1
  have inE : ∀ p, InRange (z.R + BitVec.ofNat 64 eo) errBytes p →
      InRange (frameReg z.R).1 (frameReg z.R).2 p := hfE.2.2
  have eF : (z.R + BitVec.ofNat 64 fo).toNat = z.R.toNat - 8 + (fo + 8) := hfF.2.1
  have inF : ∀ p, InRange (z.R + BitVec.ofNat 64 fo) faultBytes p →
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
      rw [eE, eF]
      omega
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := afterErrAt dl ret eo) (σ := [])
    (res := []) (resM := resErrAt eo) (p := 1) (cp := []) (H' := NoH) (P' := PQ z eo Q t)
    (Rc := RcIns env z) hm hpc (hE z.σ) ⟨key, hp.hin.errIn hp.ok hr1 (fun p hp ↦ hw01 p hp) (by rw [hrdi1]; exact inE) (by rw [hrcx1]; exact inF)
      hrsi1 hPc.toSegOn rfl⟩ rfl hok ?_) ?_
  · intro st2 hq
    obtain ⟨hdf2, σ', eb, hrt, hno', hnew, hls, hha, hhk2⟩ := hq
    have hkr : Kept st1.data.dmem st2.data.dmem := hp.hin.kept hp.full hPc.rt hrt
    rw [hrdi1] at hrt hno' hnew
    -- What the call changes: the error, the callees' outer memory, unmapped bytes.
    have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim env (climErrAt eo) a ∨ Out z a ∨ Unm z.m0 a := by
      intro a hne
      have hc : z.σ.own a ∨ scratch st1.data z.S a ∨
          InRange (z.R + BitVec.ofNat 64 eo) errBytes a ∨ (st1.data.dmem.get? a).isNone := by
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
          omega
      · exact .inr (.inr (isNone_of_kept hk01 h))
    -- The error's capacity, ghost 40.
    obtain ⟨cap, ptr, hcapW, hlt, hptr, heb, hf, -⟩ := hnew
    have haE : env.base 0 + BitVec.ofNat 64 (eo + 8) = z.R + BitVec.ofNat 64 eo := by
      rw [hb0, sub8_add _ (eo + 8) (by omega), Nat.add_sub_cancel]
    have hcap : (gC [] [] (resErrAt eo) env st2.data 40).toNat < 2 ^ 63 := by
      show (word st2.data.dmem (env.base 0 + BitVec.ofNat 64 (eo + 8))).toNat < 2 ^ 63
      rw [haE, word_of_wordAt hcapW, toNat_ofNat_lt (by omega)]
      exact hlt
    -- The fault's tag, at the call, copied into the error.
    have hf' : ∀ i < 4, st2.data.dmem.get? (z.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 (24 + i)) =
        some (UInt8.ofNat (t / 256 ^ i)) := fun i hi ↦ by
      have := hf i (by omega)
      rw [hrcx1] at this
      rw [this]
      exact ProverX64V3Clmul.Hints.get?_of_wordAt htag hi
    have htagW : ∀ {a : BitVec 64}, (∀ i < 4, a + BitVec.ofNat 64 i =
        z.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 (24 + i)) → WordAt st2.data.dmem a 4 t :=
      fun ha ↦ wordAt_of_digits (by simpa using ht) fun i hi ↦ by rw [ha i hi, hf' i hi]
    have H1 := hPc.held
    have hG : ∀ p, Foot z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb p →
        ¬ InRange (z.R + BitVec.ofNat 64 eo) errBytes p :=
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
      fun a ha ↦ .inl (covered_all (gC_gok [] [] (resErrAt eo) _ _) hcov (ha.elim id False.elim)),
      hQ st2.data, hdf2, hcap, ⟨σ', eb, ⟨fun p _ ↦ (hk01.trans hkr) p, hrt.2.1, hrt.2.2.1, fun p hp ↦ ?_,
        fun p ho ↦ ?_, hrt.2.2.2.2.2⟩, ?_, fun b ↦ ?_, hfresh,
        (HoleKept.of_sameOutside hw01 fun p hp ↦ mapped_byte H.frame.mapped hp).trans hhk2, ?_,
        htagW ?_⟩, ?_⟩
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
    · -- the error at `eo(%rsp)`
      refine ⟨cap, ptr, t, 0, 0, hcapW, hlt, hptr, htagW fun i _ ↦ addr_add _ 24 i,
        fun h ↦ absurd h ht5, ?_⟩
      rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc, ht5]
    · -- the tag at `eo + 24`
      intro i _
      rw [addr_add z.R (eo + 24) i, addr_add z.R eo (24 + i), show eo + 24 + i = eo + (24 + i) by
        omega]
    · -- memory kept off the runtime's, the stack, the frame and unmapped bytes
      intro p ho hbl hfr hmap
      refine (hrt.2.2.2.1 p fun h ↦ ?_).trans (hw01 p hfr)
      rcases h with h | h | h | h
      · exact ho h
      · unfold scratch at h
        rw [hr1] at h
        exact hbl h
      · exact hfr (inE p h)
      · exact not_isNone_of_isSome (hk01 p hmap) h
  · intro st2 h2
    exact .done _ h2

end

#guard_axioms err_call_at

end ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit
