module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Call
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Step
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: `keccak_input`'s `Err`

From the `Err` leaf (10478, `AfterIn`, the `Err`'s cell index `ci` at `536(%rsp)`), the walk `wE`
calls `{closure#20}(1936(%rsp), program, pc, 2240(%rsp), ci)` (`KeccakFaultE`), which builds
the `ExecError` of `KeccakInput { cell }` at `1936(%rsp)`; back at 10485, the error exit
(`ErrAtExit … [10485] .keccakInput`): the machine at the reads' end, the rows' tables and
`keccak_steps` as they were, the error's blocks new.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (keccakInputOf)
open LeanVM.Semantics (KeccakState KeccakFlags)
open LeanVM.Parameters (K)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

@[expose] public section

/-- `{closure#20}`'s frame writes: the return slot and the error (region `0`'s offsets). -/
def lE : List (Nat × Nat) := [(0, 8), (1944, 2048)]

end

public section

/-- `KeccakInput`'s error lies at `1936(%rsp)`. -/
theorem errOff_10485 : errOff 10485 = 1936 := rfl

/-- **The fault's tag from its bytes**: a `NewErrAt` whose fault bytes `f` hold `KeccakInput`'s has
`9` at `24`. -/
theorem newErr_tag9 {d : DataMem} {out : BitVec 64} {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (h : NewErrAt d out f pc eb) {cell : Nat}
    (hf : ∀ i < 8, f i = keccakFaultBytes cell i) : WordAt d (out + 24#64) 4 9 := by
  obtain ⟨-, -, -, -, -, -, hb, -⟩ := h
  refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ ?_
  rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_off]
  rw [hb i (by have : faultBytes = 72 := rfl; omega), hf i (by omega)]
  simp only [keccakFaultBytes, hi, ↓reduceIte]

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {s : SegMem GPow} {m : MachineData} {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

/-- **A block handed by a call from RSP `R - 8`** (`S` bytes of stack), the walk before it writing
only the return slot, was handed from the state before the walk (RSP `R`, `S + 8` bytes), its
gifts `G0` (off the frame) among `G`. -/
theorem handed_shift (H : OpPre c)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) (hrsp : rspOf m = c.R)
    {d4 d5 : MachineData} (hk4 : Kept m.dmem d4.dmem) (hrsp4 : rspOf d4 = c.R - 8#64)
    {σ5 : RtState} {G0 G : BitVec 64 → Prop} {b : BitVec 64} {n : Nat}
    (hd : Handed c.S σ1 σ5 G0 d4 d5 b n) (hG : ∀ p, G0 p → G p)
    (hGF : ∀ p, G0 p → ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p) :
    Handed (c.S + 8) σ1 σ5 G m d5 b n := by
  obtain ⟨hS8, htop, e8⟩ := nums H
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  obtain ⟨hsrc, hno, hsr⟩ := hd.2.2 i hi
  set q := b + BitVec.ofNat 64 i
  have hsrc' : σ1.own q ∨ (m.dmem.get? q).isNone ∨ G0 q := by
    rcases hsrc with h | h | h
    · exact .inl h
    · exact .inr (.inl (isNone_of_kept hk4 h))
    · exact .inr (.inr h)
  refine ⟨hsrc'.imp_right (Or.imp_right (hG q)), hno, fun hs ↦ ?_⟩
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega),
    hrsp] at hs
  by_cases h4 : scratchRet d4 c.S q
  · exact hsr h4
  · rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hrsp4, e8]; omega)
      (by rw [hrsp4, e8]; omega), hrsp4, e8] at h4
    -- The byte is the frame's: mapped, none of the runtime's.
    have hF' : InRange (frameReg c.R).1 (frameReg c.R).2 q := (inFrame_iff H).2 (by omega)
    rcases hsrc' with h | h | h
    · exact hF.notOwned q ⟨_, List.mem_singleton_self _, hF'⟩ h
    · exact not_isNone_of_isSome (mapped_byte hF.mapped hF') h
    · exact hGF q h hF'

/-- **`keccak_input`'s `Err`** (10478 to 10485): `{closure#20}` and the error exit, or a stop. -/
theorem input_err (hpl : KOn ρ k c la) (H : OpPre c) (P : LanesPre c la hk ks)
    (hprog : WordAt c.m0.dmem (c.R + 88#64) 8 c.prog) (hF20 : KeccakFaultE ρ c.rt c.S)
    (M : Mid c la hk s m) (hS : StepAt c hk s m σ1 h1 tb1) (hrm : Room ρ s 1 1) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 10478)) (A : AfterIn c σ1 m lIn st.data) {ci : Nat}
    (hci : ci < 17) (hcw : WordAt st.data.dmem (c.R + BitVec.ofNat 64 536) 8 ci) :
    Eventually ρ.tr
      (fun st' ↦ ErrAtExit k c la hk ks [10485] .keccakInput st' ∨ ρ.Stp st') st := by
  obtain ⟨M', hS'⟩ := Mid.of_frame H P M hS (L := lIn) (by decide) (by decide) A.frame A.rsp A.df
    A.r15 A.hole A.kept
  obtain ⟨hs0, hra, hOn, hF, -, hro, hbl, hap⟩ := hS'
  have hrsp : rspOf st.data = c.R := A.rsp
  have hU := hpl.at_step H hs0 (fun _ h ↦ h) M'.ranges hrm
  obtain ⟨hS8, htop, e8⟩ := nums H
  -- `{closure#20}`'s call (`wE`).
  set env := cE.envAt k (gI c.R la 0) st.data with henv
  have hwf : env.WFRo := wf_frame rfl ⟨hF.mapped, hF.noWrap⟩
  have hm0 : Match env cE.S st.data := match_frame rfl rfl rfl rfl rfl rfl rfl hrsp
  obtain ⟨hww, hrspL, hrdiL, hrsiL, hrdxL, hrcxL, hr8L, hr15L⟩ := e_leaf
  refine hpl.walk_then e_eq hwf (env_in fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hpl.frame _ le_rfl) ⟨rfl, trivial⟩ hpc hm0 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hk4 : Kept st.data.dmem st4.data.dmem := hm4.kept_ro hwf
  have hraw4 := hm4.sameOutside_within hwf hww
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2808) := reg0 (X := cE) rfl
  have hsF4 : SameOutside st.data.dmem st4.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    hraw4.mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      dsimp only at hb h1 h2
      rw [hb0] at hb
      cases hb
      show InRange (c.R - 8#64) 2808 a
      rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)]
      rw [e8] at h1 h2
      omega
  have hs4 : SameOutside st.data.dmem st4.data.dmem (FrOff c [(0, 8)]) := hraw4.mono fun a ha ↦
    frame_writes (X := cE) rfl rfl (by omega) (by simp) ha
  have hf4 := frame_of_frOff H hOn hF hrsp (by decide) hk4 hs4
  have hrsp4 : rspOf st4.data = c.R - 8#64 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs .rsp _ hrspL]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf4 : st4.data.df = false := hm4.df.trans A.df
  have hCP := SegOn.call hOn hF hrsp M'.align hrsp4 hdf4 hk4 hsF4
  have hrdi4 : reg st4.data .rdi = c.R + BitVec.ofNat 64 1936 :=
    (hm4.regs .rdi _ hrdiL).trans (ptr0_eval (X := cE) rfl 1936)
  have hrcx4 : reg st4.data .rcx = c.R + BitVec.ofNat 64 2240 :=
    (hm4.regs .rcx _ hrcxL).trans (ptr0_eval (X := cE) rfl 2240)
  have hr8 : reg st4.data .r8 = BitVec.ofNat 64 ci :=
    (hm4.regs .r8 _ hr8L).trans (frame_load (X := cE) rfl (o := 536) hcw)
  have hr8n : (reg st4.data .r8).toNat = ci := by
    rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrsi4 : reg st4.data .rsi = BitVec.ofNat 64 c.prog :=
    (hm4.regs .rsi _ hrsiL).trans
      (frame_load (X := cE) rfl (o := 88) (mid_word H M' (by decide) (by decide) (by decide) hprog))
  -- The cell's word, any `u32` (the fault's tag is all the exit states).
  obtain ⟨hnwC, heC, hinC⟩ := Arith.frame_range H.toHFrame (o := 2240 + 4 * ci) (k := 4) (by decide)
    (by omega)
  have ha : reg st4.data .rcx + BitVec.ofNat 64 (4 * (reg st4.data .r8).toNat) =
      c.R + BitVec.ofNat 64 (2240 + 4 * ci) := by rw [hrcx4, hr8n, addr_off]
  set cell := wordOf st4.data.dmem (c.R + BitVec.ofNat 64 (2240 + 4 * ci)) 4
  have hcell : WordAt st4.data.dmem (c.R + BitVec.ofNat 64 (2240 + 4 * ci)) 4 cell :=
    ⟨fun i hi ↦ hk4 _ (mapped_byte hF.mapped (hinC _ (inRange_off0 hi))), rfl⟩
  -- What `ExecError::new` reads.
  obtain ⟨P0, hP0⟩ := H.sites
  obtain ⟨hsites, hsoff, hconsts⟩ := H.toPieceCore.errReads_op (rb := [])
    ⟨⟨P0, hP0, fun _ _ h ↦ not_inRegions_nil h⟩, fun _ _ _ _ h ↦ not_inRegions_nil h⟩
    hs0.toOpStep st4.data hrsp4 fun p hp ↦ hsF4 p hp
  refine call_leafSOS (env := env) hpc4 (hF20 σ1 cell)
    ⟨⟨hCP.rt, hdf4, by rw [hrsp4, e8]; have := M'.align; omega,
      by rw [hrdi4]; exact out_ok H hF hk4 hrsp4 (by decide) (by decide),
      by rw [hr8n]; omega, by rw [ha]; exact hcell, by rw [ha]; exact hnwC,
      by
        rw [ha]
        unfold Apart
        rw [hrsp4, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8, heC]
        omega,
      by rw [hrsi4]; exact fun d' hd' ↦ SitesAt.of_foot hsites fun q hq ↦ hd' q (hsoff q hq).2,
      by rw [hrsi4]; exact hsoff, hconsts⟩,
      ⟨hpl.hin.onStk hrsp4, by rw [hrdi4]; exact hpl.frame_range H (by decide) (by decide),
        fun d q hq ↦ (hpl.frame_range H (o := 2240 + 4 * ci) (n := 4) (by omega) (by decide) d q (by rw [← ha]; exact hq)).1,
        by rw [hrsi4]; exact hU.hin.sites _ fun p hp ↦ hsF4 p hp, hU.hin.errConsts, hU.hin.thaw_off hCP.toSegOn rfl fun _ h ↦ h.elim,
        by rw [hrsi4]; exact hU.hin.short _ fun p hp ↦ hsF4 p hp⟩⟩
    (fun st5 hpc5 hrsp5 hQ ↦ ?_) fun st' h ↦ .done _ (.inr h)
  -- Back from `{closure#20}` (10485).
  obtain ⟨hdf5, σ5, eb, f, hrt5, hno5, hnew5, hf8, hls5, hha5, hhk5⟩ := hQ
  have hk5 : Kept st.data.dmem st5.data.dmem := hk4.trans (hpl.hin.kept hpl.full hCP.rt hrt5)
  rw [hrdi4] at hrt5 hno5 hnew5
  have hrsp5 : rspOf st5.data = c.R := by rw [hrsp5, hrsp4]; exact BitVec.sub_add_cancel _ _
  have hfE : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ5 (FrOff c lE) (fun _ ↦ False)
      st.data st5.data := by
    have h := (hf4.trans (ProverX64V3Clmul.KeccakGkr.Frame.of_post hrt5)).mono (W' := FrOff c lE)
      (G' := fun p ↦ False ∨ InRange (c.R + BitVec.ofNat 64 1936) errBytes p)
      (fun p hp ↦ hp.elim (fun h ↦ h.mono (by decide)) (scratch_frOff H hrsp4)) fun _ h ↦ h
    exact ProverX64V3Clmul.KeccakGkr.Frame.giftW h hk5
      (fun p hp ↦ res_frOff H (o := 1936) (n := 104) (by decide) (by decide) (by decide) hp)
      fun p ho hp ↦ absurd ho (hno5 p ⟨_, List.mem_singleton_self _, hp⟩)
  have keepByte : ∀ p, ¬ σ1.own p → ¬ FrOff c lE p → (st.data.dmem.get? p).isSome →
      st5.data.dmem.get? p = st.data.dmem.get? p := fun p ho hw hm ↦ hfE.get_eq ho hw id hm
  have hlive : ∀ b ∈ σ1.live, b ∈ σ5.live := fun b hb ↦ (hls5 b).2 (.inl ⟨hb, by simp⟩)
  -- The machine's footprint: none of the error's writes.
  have notFr : ∀ p, Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p → ¬ FrOff c lE p := fun p hp hw ↦ by
    rcases (fr_sound H (by decide) hw).2.1 with h | h
    · refine (hOn.foot hp).2.1 ?_
      unfold scratchRet at h ⊢
      rwa [hrsp, ← H.rsp]
    · exact foot_not_frame hOn.held hF hp h
  have hH : SegHeld σ5 st5.data.dmem c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 :=
    (hOn.held.agree hk5 fun p hp ↦ keepByte p (hOn.foot hp).1 (notFr p hp)
      (hOn.foot hp).2.2).of_rt hlive fun p hp ho ↦ by
        rcases hrt5.2.2.2.2.1 p ho with h | h | h
        · exact h
        · exact absurd (isNone_of_kept hk4 h) (not_isNone_of_isSome (hOn.foot hp).2.2)
        · exact absurd (res_frOff H (L := lE) (o := 1936) (n := 104) (by decide) (by decide)
            (by decide) h) (notFr p hp)
  -- The error's bytes and blocks.
  have htag : WordAt st5.data.dmem (c.R + BitVec.ofNat 64 1936 + 24#64) 4 9 := newErr_tag9 hnew5 hf8
  have herrAt : ErrAt st5.data.dmem (c.R + BitVec.ofNat 64 1936) eb :=
    WalkMem.ErrAt.of_copy hnew5 htag (by decide) fun _ _ ↦ rfl
  have hpos := herrAt.pos
  have hfresh : ∀ b ∈ eb, FreshIn σ1 st.data.dmem [] b := fun b hb p hp ↦
    ((hha5 b hb).fresh hp).elim .inl fun h ↦ .inr (.inl (isNone_of_kept hk4 h))
  -- The step from the handler's entry, `ExecError`'s blocks new.
  have hrb : ∀ b ∈ rowBlocks c.rs ++ hk.block lanesBytes, b ∈ c.σ.live ∧ b ∉ c.h.blocks ∧ 0 < b.2 := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨(H.rows.live b hb).1,
        ErrCall.rows_not_mem ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩ b hb, rowBlocks_pos hb⟩
    · have hpos' : 0 < b.2 := by
        unfold VecHdr.block at hb
        split at hb
        · cases hb
        · next h0 =>
          rw [List.mem_singleton.1 hb]
          have hc0 : hk.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq e)
          show 0 < WalkMem.lanesBytes * hk.cap.toNat
          rw [show WalkMem.lanesBytes = 200 from rfl]
          omega
      refine ⟨(P.live b hb).1, fun hbh ↦ ?_, hpos'⟩
      have := apart_self_pos (P.seg b (List.mem_cons_of_mem _ hb) b (mem_segRegions hbh))
      omega
  have hap' : ∀ b ∈ (rowBlocks c.rs ++ hk.block lanesBytes) ++ eb,
      ∀ r ∈ h1.blocks ++ tableNew c.tb tb1, Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hr with hr | hr
        · exact hro.seg b hb r (mem_segRegions hr)
        · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
          exact (hro.table b hb).2 x hx r hrx
      · exact hap b hb r hr
    · exact hOn.held.apart_fresh hOn.rt.2.2.1 (o := []) (fun _ h ↦ by cases h) hr
        (fun _ h ↦ by cases h) (hha5 b hb).2.1 (hpos b hb) (hfresh b hb)
  have hst : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ5 h1 s tb1
      (rowBlocks c.rs ++ hk.block lanesBytes ++ eb) c.m0 st5.data :=
    (opStep_of_err H.on.rt.2.2.1 H.on.held.live hs0 M'.own (by rw [hrsp, H.rsp])
      (hfE.mono (fun p hp ↦ .inr (.inr (fr_sound H (by decide) hp).2.1)) fun _ h ↦ h.elim)
      hH (fun b ↦ by
        rw [hls5 b, tableNew_self]
        simp only [List.mem_append, List.not_mem_nil, not_false_eq_true, and_true, or_false]
        by_cases hb : b ∈ h1.blocks
        · have := (hOn.held.live b hb).1
          tauto
        · tauto)
      (fun b hb ↦ .inr (handed_shift H hF hrsp hk4 hrsp4 (hha5 b hb) (fun _ h ↦ h.elim) fun _ h ↦ h.elim)) hrb hap'
      ((HoleKept.of_sameOutside hsF4 fun p hp ↦ mapped_byte hF.mapped hp).trans hhk5)).mono
      fun _ h ↦ .inl h
  have hrows : RowsAt σ5 st5.data.dmem c.R s.seg c.rs :=
    hra.agree (fun p hp ↦ hp.elim
      (fun ha ↦ keepByte p (hF.notOwned p ⟨_, List.mem_singleton_self _, Arith.rowsArea_frame ha⟩)
        (fun h ↦ (fr_sound H (by decide) h).2.2.1 ha) (mapped_byte hF.mapped (Arith.rowsArea_frame ha)))
      fun ⟨b, hb, hpb⟩ ↦ keepByte p (not_own_of_live hOn.rt.2.2.1 (hra.live b hb).1 hpb)
        (fr_apart H (by decide) (hra.live b hb).2.2 (hra.frame b hb) (hro.stack b hb) hpb)
        (mapped_byte (hra.live b hb).2.1 hpb))
      fun b hb ↦ hlive _ (hra.live b hb).1
  have hnot : ∀ b ∈ eb, b ∉ h1.blocks ++ rowBlocks c.rs ++ hk.block lanesBytes ++ tableNew c.tb tb1 :=
    fresh_not_mem hCP.rt.2.2.1 (fun z hz ↦ by
      simp only [List.mem_append] at hz
      rcases hz with ((hz | hz) | hz) | hz
      · exact (hOn.held.live z hz).1
      · exact (hra.live z hz).1
      · exact (hbl z hz).1
      · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
        exact SegHeld.table_live (hx ▸ hOn.held) hzx) hpos fun b hb p hp ↦ (hha5 b hb).fresh hp
  refine .done _ (.inl ⟨10485, List.mem_singleton_self _, hpc5, ?_⟩)
  refine { rsp := hrsp5, df := hdf5, keep := fun p hp hfw ↦ ?_, r15 := ?_, err := ?_, regs := ?_ }
  · exact (keepByte p (hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩) (fr_fw H (by decide) hp hfw)
      (mapped_byte hF.mapped hp)).trans (M'.keep p hp hfw)
  · exact ((hrt5.1.1 .r15 rfl).trans (hm4.regs .r15 _ hr15L)).trans M'.r15
  · refine ⟨σ5, h1, s, tb1, c.rs, hk, ks, eb, hst, hrows, .inl ⟨rfl, rfl, fun p hp ↦ ?_⟩,
      fun b hb r hr ↦ P.rows b (List.mem_cons_of_mem _ hb) r hr, ?_, ?_, hnot, M'.own⟩
    · exact (keepByte p (lanes_not_own H P hs0 hp) (fr_lanes H P (by decide) hp)
        (lanes_mapped P M' hp)).trans (M'.lanes p hp)
    · rw [errOff_10485]; exact herrAt
    · rw [errOff_10485, ← addr_off]; exact htag
  · trivial

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
