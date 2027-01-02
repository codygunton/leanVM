module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Words
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Flags
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Runtime.Via

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: `keccak_input` and its result

From the reads done (5683, `ReadsDone`), the walk `wIn` packs the flags and calls
`keccak_input(528(%rsp), flags, 192(%rsp))` (`KeccakInputE`); back at 5697 the walk `wRes`
tests the result's tag:

- `Err` (the model's `keccakInputOf` none): on to `{closure#20}` (10478), the `Err`'s cell index
  at `536(%rsp)`;
- `Ok` of the lanes: copied to `528(%rsp)` and `848(%rsp)`, RBX `keccak_steps`' length, on to the
  push (5749) when it has room, else to `grow_one` (5746).

Throughout, memory changes only in `FrOff c L` from the reads' end `m`, the runtime's state kept
(`AfterIn`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (keccakInputOf keccakFill)
open LeanVM.Semantics (KeccakState KeccakFlags)
open LeanVM.Parameters (K)

@[expose] public section

/-- `keccak_input`'s frame writes: the return slot and the result (region `0`'s offsets). -/
def lIn : List (Nat × Nat) := [(0, 8), (536, 752)]

/-- After the `Ok` leaf: also the lanes' copies and the fill (`okLim`). -/
def lOk : List (Nat × Nat) :=
  [(0, 8), (536, 752), (536, 736), (856, 1056), (1544, 1744), (1800, 1808)]

/-- **After `keccak_input`**, at `d`, from the reads' end `m` in the runtime `σ1`: memory changed
only in `FrOff c L`, the runtime's state kept, the hole left alone; RSP `R`, the direction flag
clear, R15 kept. -/
structure AfterIn [Kraken.Labels] (c : OpCtx) (σ1 : RtState) (m : MachineData) (L : List (Nat × Nat))
    (d : MachineData) : Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c L) (fun _ ↦ False) m d
  kept : Kept m.dmem d.dmem
  rsp : rspOf d = c.R
  df : d.df = false
  r15 : reg d .r15 = reg m .r15
  hole : HoleKept m d

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {s : SegMem GPow} {m : MachineData} {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

/-- **At the call of `keccak_input`** (5696): the memory `d` of the reads' end, RSI the flags. -/
@[expose] def AtIn (k : Nat) (fl : KeccakFlags) (d : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 5696) ∧ st.data.dmem = d ∧ FlagsArg (reg st.data .rsi) fl

/-- **`keccak_input` and its result** (5683 over the call at 5696 to 10478, 5749 or 5746): from `ReadsDone` with the
step's witnesses (`StepAt`), `keccak_input`'s contract; the `Err`'s state with its cell index, or
the `Ok`'s with the lanes at `528(%rsp)` and `848(%rsp)` and RBX `keccak_steps`' length; or a
stop. -/
theorem input_call (hpl : KOn ρ k c la) (H : OpPre c) (P : LanesPre c la hk ks)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {fl : KeccakFlags}
    (hop : KeccakAt c mo tail b8 cap out x fl)
    (hlaW : WordAt c.m0.dmem (c.R + 1328#64) 8 la.toNat) (hIn : KeccakInputE ρ c.rt c.S)
    {reads : List (K × K)} {cs : List Nat} (M : ReadsDone c la hk out reads cs s m) (hS : StepAt c hk s m σ1 h1 tb1)
    {R : MachineState → Prop} (hstop : ∀ st', ρ.Stp st' → Eventually ρ.tr R st')
    (herr : ∀ (st' : MachineState) (ci : Nat), st'.pc = Host.addrOf (k + 10478) →
      keccakInputOf fl reads = none → ci < 17 → AfterIn c σ1 m lIn st'.data →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 536) 8 ci → Eventually ρ.tr R st')
    (hok : ∀ (st' : MachineState) (lanes : KeccakState), keccakInputOf fl reads = some lanes →
      (st'.pc = Host.addrOf (k + 5749) ∧ ks.size ≠ hk.cap.toNat ∨
        st'.pc = Host.addrOf (k + 5746) ∧ ks.size = hk.cap.toNat) →
      AfterIn c σ1 m lOk st'.data → reg st'.data .rbx = BitVec.ofNat 64 ks.size →
      (∀ i (hi : i < 25),
        WordAt st'.data.dmem (c.R + BitVec.ofNat 64 (528 + 8 * i)) 8 lanes[i].toNat ∧
          WordAt st'.data.dmem (c.R + BitVec.ofNat 64 (848 + 8 * i)) 8 lanes[i].toNat) →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 1792) 8 (keccakFill fl reads).lane.toNat →
      Eventually ρ.tr R st') :
    Runtime.Via ρ.tr ρ.Stp (AtIn k fl m.dmem) R ⟨m, Host.addrOf (k + 5683)⟩ := by
  obtain ⟨hs0, -, hOn, hF, -, -, -, -⟩ := hS
  have hrsp : rspOf m = c.R := M.rsp
  obtain ⟨hS8, htop, e8⟩ := nums H
  have hFM : FrameMem c.R m.dmem := ⟨hF.mapped, hF.noWrap⟩
  have hlaM : WordAt m.dmem (c.R + BitVec.ofNat 64 1328) 8 la.toNat :=
    mid_word H M.toMid (by decide) (by decide) (by decide) hlaW
  have hhdrM : VecHdrAt m.dmem la hk ks.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree P.hdr fun p hp ↦ M.lanes p (.inl hp)
  -- `keccak_input`'s call (`wIn`).
  set env := cIn.envAt k (gI c.R la 0) m with henv
  have hwf : env.WFRo := wf_frame rfl hFM
  have hm0 : Match env cIn.S m := match_frame rfl rfl rfl rfl rfl rfl rfl hrsp
  obtain ⟨hww1, hrsp1, hrdi1, hrdx1, hrsi1, hr151⟩ := in_leaf
  have hfe : FlagsArg (inFlagsS.eval env) fl := by
    have hFK := M.flagsW
    obtain ⟨hodd, hval⟩ := flagBytes hop.1
    have hfw : opWord c 1 4 < 2 ^ 32 := by
      have := ProverAsm.Runtime.wordOf_lt_pow c.m0.dmem (c.q + BitVec.ofNat 64 1) 4
      exact Nat.lt_of_lt_of_eq this (by norm_num)
    exact inFlags_arg_of (b1 := opWord c 4 4 / 2 ^ 8 % 256 ^ 1)
      (b2 := opWord c 4 4 / 2 ^ 16 % 256 ^ 1)
      (frame_load (X := cIn) rfl (o := 1312) hFK.w1312) hfw hodd hval
      (frame_load (X := cIn) rfl (o := 1076) (wordAt_low (n := 1) (m := 3) hFK.w1076))
      (Nat.mod_lt _ (by decide))
      (frame_load (X := cIn) rfl (o := 1080) (wordAt_low (n := 1) (m := 3) hFK.w1080))
      (Nat.mod_lt _ (by decide)) (frame_load (X := cIn) rfl (o := 1320) hFK.w1320)
  refine Runtime.walk_via hpl.ok hpl.code in_cut.1 in_cut.2.1 hwf rfl (fun d ↦ env_in fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hpl.frame _ le_rfl) rfl hm0
    (fun b hpcb hmb ↦ ⟨hpcb, Runtime.mem_same hmb hwf in_cut.2.2.1, by rw [show reg b.data .rsi = inFlagsS.eval env from hmb.regs .rsi _ in_cut.2.2.2]; exact hfe⟩) fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
  have hraw1 := hm1.sameOutside_within hwf hww1
  have hs1 : SameOutside m.dmem st1.data.dmem (FrOff c lIn) := hraw1.mono fun a ha ↦
    (frame_writes (X := cIn) rfl rfl (by omega) (by simp) ha).mono (by simp [lIn])
  have hf1 := frame_of_frOff H hOn hF hrsp (by decide) hk1 hs1
  have hhk1 : HoleKept m st1.data :=
    HoleKept.of_sameOutside hs1 fun _ hp ↦ frOff_mapped H hOn hF hrsp (by decide) hp
  have hrspE1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr (reg0 (X := cIn) rfl) 0).trans (by simp)
  have hdf1 : st1.data.df = false := hm1.df.trans M.df
  have hsF : SameOutside m.dmem st1.data.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    hraw1.mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      dsimp only at hb h1 h2
      have hb0 : env.regions[0]? = some (c.R - 8#64, 2808) := reg0 (X := cIn) rfl
      rw [hb0] at hb
      cases hb
      show InRange (c.R - 8#64) 2808 a
      rw [ProverX64V3Clmul.KeccakGkr.inRange_num e8 (by omega)]
      rw [e8] at h1 h2
      omega
  have hCP := SegOn.call hOn hF hrsp M.align hrspE1 hdf1 hk1 hsF
  have hrdi : reg st1.data .rdi = c.R + BitVec.ofNat 64 528 :=
    (hm1.regs .rdi _ hrdi1).trans (ptr0_eval (X := cIn) rfl 528)
  have hrdx : reg st1.data .rdx = c.R + BitVec.ofNat 64 192 :=
    (hm1.regs .rdx _ hrdx1).trans (ptr0_eval (X := cIn) rfl 192)
  -- The flags argument.
  have hflags : FlagsArg (reg st1.data .rsi) fl := by
    rw [show reg st1.data .rsi = inFlagsS.eval env from hm1.regs .rsi _ hrsi1]
    exact hfe
  -- The reads' limbs, kept by the walk.
  have hlimbs : LimbsAt st1.data.dmem (reg st1.data .rdx) reads := by
    intro i hi
    have hi17 : i < 17 := M.len ▸ hi
    obtain ⟨hlo, hhi⟩ := M.limbs i hi
    rw [hrdx]
    rw [addr_off] at hlo hhi ⊢
    rw [addr_off]
    refine ⟨frame_word H hF hf1 (by omega) (by decide) ?_ hlo,
      frame_word H hF hf1 (by omega) (by decide) ?_ hhi⟩ <;>
    · simp only [avoids, lIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]
      omega
  have hap : Apart (reg st1.data .rdx) (16 * 17) (reg st1.data .rdi) inputBytes := by
    rw [hrdx, hrdi]
    unfold Apart inputBytes
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega),
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  refine call_leafSOS (env := env) hpc1 (hIn σ1 fl reads)
    ⟨⟨hCP.rt, hdf1, by rw [hrdi]; exact out_ok H hF hk1 hrspE1 (by decide) (by decide), hflags,
      M.len, by rw [hrdx]; exact out_ok H hF hk1 hrspE1 (by decide) (by decide), hlimbs, hap⟩,
      ⟨hpl.hin.onStk hrspE1, by rw [hrdi]; exact hpl.frame_range H (by decide) (by decide),
        fun d q hq ↦ (hpl.frame_range H (o := 192) (n := 272) (by decide) (by decide) d q (by rw [← hrdx]; exact hq)).1⟩⟩ (fun st2 hpc2 hrsp2 hpost ↦ ?_) hstop
  -- Back from `keccak_input` (5697).
  obtain ⟨hdf2, hrt2, hhkC, hres⟩ := hpost
  rw [hrdi] at hres hrt2
  have hrspE2 : rspOf st2.data = c.R := by rw [hrsp2, hrspE1]; exact BitVec.sub_add_cancel _ _
  have hkm2 : Kept m.dmem st2.data.dmem := hk1.trans (hpl.hin.kept hpl.full hCP.rt hrt2)
  have hf2 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c lIn) (fun _ ↦ False) m st2.data :=
    frame_then hf1 (ProverX64V3Clmul.KeccakGkr.Frame.of_post hrt2) hkm2 (fun _ h ↦ h)
      (fun p hp ↦ scratch_frOff H hrspE1 hp)
      fun p hp ↦ res_frOff H (o := 528) (n := 216) (by decide) (by decide) (by simp [lIn]) hp
  have hhk2 : HoleKept m st2.data := hhk1.trans hhkC
  have hr152 : reg st2.data .r15 = reg m .r15 :=
    (hrt2.1.1 .r15 rfl).trans ((hm1.regs .r15 _ hr151).trans rfl)
  -- The result's walk (`wRes`).
  set env2 := cRes.envAt k (gI c.R la 0) st2.data with henv2
  have hlaM2 := frame_word H hF hf2 (o := 1328) (by decide) (by decide) (by decide) hlaM
  have hlanes2 : ∀ p, InRange la 24 p ∨ InRegions (hk.block WalkMem.lanesBytes) p →
      st2.data.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ lanes_kept H P M.toMid hs0 (by decide) hf2 hp
  have hhdr2 : VecHdrAt st2.data.dmem la hk ks.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hhdrM fun p hp ↦ hlanes2 p (.inl hp)
  have hm2 : Match env2 cRes.S st2.data := match_res hrspE2 hlaM2
  have hwf2 : env2.WFRo := wf_res ⟨fun i hi ↦ hkm2 _ (hF.mapped i hi), hF.noWrap⟩
    (fun i hi ↦ hkm2 _ (mapped_byte (hdr_mapped hhdrM) (inRange_off0 hi))) P.noWrap
    (Or.symm (P.frame _ List.mem_cons_self))
  obtain ⟨⟨hww0, hrsp0, hr150⟩, hwwO, hrspO, hr15O, hrbxO, hcp, hfl⟩ := res_leaves
  -- The result's tag, `0` or `1`.
  have htagE : ∀ {t : Nat}, t < 2 → WordAt st2.data.dmem (c.R + BitVec.ofNat 64 528) 8 t →
      errC.eval env2 = decide (t = 1) := fun {t} ht hw ↦ by
    have h4 := wordAt_low (n := 4) (m := 4) hw
    rw [Nat.mod_eq_of_lt (by omega)] at h4
    exact eq32_one_eval (frame_load (X := cRes) rfl (o := 528) h4) (by omega)
  -- A leaf's memory, from its writes.
  have leaf : ∀ {S : SState} {lim : List (Nat × Nat × Nat)} {d : MachineData},
      Match env2 S d → writesWithin S lim = true → (∀ q ∈ lim, q.1 = 0) →
      fwOk (lim.map (·.2)) = true →
      ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c (lIn ++ lim.map (·.2)))
        (fun _ ↦ False) m d := fun {S lim d} hm hww h0 hL ↦ by
    have hL' : fwOk (lIn ++ lim.map (·.2)) = true := by
      simp only [fwOk, List.all_append, Bool.and_eq_true] at hL ⊢
      exact ⟨by decide, hL⟩
    refine frame_extend H hOn hF hrsp hL'
      (hf2.mono (fun p hp ↦ hp.mono fun q hq ↦ List.mem_append_left _ hq) fun _ h ↦ h)
      (hm.kept_ro hwf2) ((hm.sameOutside_within hwf2 hww).mono fun a ha ↦ ?_)
    exact (frame_writes (X := cRes) rfl rfl (by omega) h0 ha).mono
      fun q hq ↦ List.mem_append_right _ hq
  have hrspL : ∀ {S : SState} {d : MachineData}, Match env2 S d → S.reg .rsp = some (.ptr 0 8) →
      rspOf d = c.R := fun {S d} hm h ↦ by
    show d.regs.get64 .rsp = _
    rw [hm.regs .rsp _ h]
    exact rsp_eval (X := cRes) rfl
  have hr15L : ∀ {S : SState} {d : MachineData}, Match env2 S d → S.reg .r15 = some (.reg .r15) →
      reg d .r15 = reg m .r15 := fun hm h ↦ (hm.regs .r15 _ h).trans hr152
  -- `keccak_steps`' header words, as the result's walk loads them.
  have hb1 : env2.base 1 = la := Env.base_eq (b := la) (n := 24) rfl
  have hcapL : env2.load 1 0 8 = BitVec.ofNat 64 hk.cap.toNat :=
    LoopEnv.load_of_wordAt hb1 (by rw [BitVec.add_zero]; exact hhdr2.1)
  have hlenL : env2.load 1 16 8 = BitVec.ofNat 64 ks.size := LoopEnv.load_of_wordAt hb1 hhdr2.2.2.1
  have hroom : roomL.eval env2 = !decide (ks.size = hk.cap.toNat) := by
    show (!(SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).eval env2) = _
    rw [eq64_eval (env := env2) (a := .load 1 16 8) (b := .load 1 0 8) hlenL hcapL
      (by have := hhdr2.2.2.2; have := hk.cap.isLt; omega) hk.cap.isLt]
  -- The `Ok` leaf: the lanes copied to `528(%rsp)` and `848(%rsp)`.
  have okLeaf : ∀ st3 : MachineState, Match env2 wRes.S1 st3.data → errC.eval env2 = false →
      ∃ lanes, keccakInputOf fl reads = some lanes ∧ AfterIn c σ1 m lOk st3.data ∧
        reg st3.data .rbx = BitVec.ofNat 64 ks.size ∧
        (∀ i (hi : i < 25),
          WordAt st3.data.dmem (c.R + BitVec.ofNat 64 (528 + 8 * i)) 8 lanes[i].toNat ∧
            WordAt st3.data.dmem (c.R + BitVec.ofNat 64 (848 + 8 * i)) 8 lanes[i].toNat) ∧
        WordAt st3.data.dmem (c.R + BitVec.ofNat 64 1792) 8 (keccakFill fl reads).lane.toNat := by
    intro st3 hm3 hc3
    cases hki : keccakInputOf fl reads with
    | none =>
      simp only [hki] at hres
      rw [htagE (by decide) hres.1] at hc3
      exact absurd hc3 (by decide)
    | some lanes =>
      simp only [hki] at hres
      have hf3 := leaf (lim := okLim) hm3 hwwO (by decide) (by decide)
      have hb0 : env2.regions[0]? = some (c.R - 8#64, 2808) := reg0 (X := cRes) rfl
      have hload : ∀ l (hl : l < 25), (Sym.load 0 (544 + 8 * l) 8).eval env2 =
          BitVec.ofNat 64 lanes[l].toNat := fun l hl ↦ by
        have hv := hres.2.1 l hl
        rw [addr_off, show 528 + (8 + 8 * l) = 536 + 8 * l by omega] at hv
        show env2.load 0 (544 + 8 * l) 8 = _
        rw [show 544 + 8 * l = (536 + 8 * l) + 8 by omega]
        exact frame_load (X := cRes) rfl hv
      have hcopy : ∀ l < 25, ∀ t < 8,
          findWrite 0 (536 + 8 * l + t) wRes.S1.mem = some (.load 0 (544 + 8 * l) 8, t) ∧
          findWrite 0 (856 + 8 * l + t) wRes.S1.mem = some (.load 0 (544 + 8 * l) 8, t) := by
        intro l hl t ht
        have h := List.all_eq_true.mp (List.all_eq_true.mp hcp l (List.mem_range.mpr hl)) t
          (List.mem_range.mpr ht)
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
      refine ⟨lanes, rfl, ⟨hf3.mono (fun p hp ↦ hp.mono (by decide)) fun _ h ↦ h, hkm2.trans (hm3.kept_ro hwf2),
        hrspL hm3 hrspO, hm3.df.trans hdf2, hr15L hm3 hr15O,
        hhk2.trans (ProverX64V3Clmul.Hints.holeKept_of_match hwf2 rfl hm3)⟩,
        (hm3.regs .rbx _ hrbxO).trans hlenL, fun l hl ↦ ⟨?_, ?_⟩, ?_⟩
      · have h := match_word hm3 hb0 (o := 528 + 8 * l) (by omega) fun i hi ↦ by
          rw [show 528 + 8 * l + 8 + i = 536 + 8 * l + i by omega]; exact (hcopy l hl i hi).1
        rwa [hload l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)] at h
      · have h := match_word hm3 hb0 (o := 848 + 8 * l) (by omega) fun i hi ↦ by
          rw [show 848 + 8 * l + 8 + i = 856 + 8 * l + i by omega]; exact (hcopy l hl i hi).2
        rwa [hload l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)] at h
      · have hv := hres.2.2
        rw [show (208#64 : BitVec 64) = BitVec.ofNat 64 208 from rfl, addr_off] at hv
        have hld : (Sym.load 0 744 8).eval env2 =
            BitVec.ofNat 64 (keccakFill fl reads).lane.toNat :=
          frame_load (X := cRes) rfl (o := 736) hv
        have h := match_word hm3 hb0 (o := 1792) (by omega) hfl
        rwa [hld, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)] at h
  refine hpl.walk_then res_eq hwf2 (env_in fun b hb ↦ by
    change b ∈ [(c.R - 8#64, 2808), (la, 24)] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hpl.frame _ le_rfl
    · exact hpl.steps.has _) ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_,
      fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, trivial⟩
  · -- `Err` (10478).
    have hErr : errC.eval env2 = true := hc3.1
    cases hki : keccakInputOf fl reads with
    | some lanes =>
      simp only [hki] at hres
      rw [htagE (by decide) hres.1] at hErr
      exact absurd hErr (by decide)
    | none =>
      simp only [hki] at hres
      obtain ⟨-, ci, hci, hcw⟩ := hres
      have hf3 := leaf (lim := []) hm3 hww0 (by simp) (by decide)
      refine herr st3 ci hpc3 hki hci
        ⟨hf3.mono (fun p hp ↦ hp.mono (by simp [lIn])) fun _ h ↦ h, hkm2.trans (hm3.kept_ro hwf2), hrspL hm3 hrsp0,
          hm3.df.trans hdf2, hr15L hm3 hr150,
          hhk2.trans (ProverX64V3Clmul.Hints.holeKept_of_match hwf2 rfl hm3)⟩ ?_
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_off] at hcw
      exact hcw.of_agree fun i _ ↦
        (hm3.sameOutside_within hwf2 hww0) _ fun ⟨q, hq, _⟩ ↦ by cases hq
  · -- `Ok`, `keccak_steps` with room: the push (5749).
    obtain ⟨lanes, hki, hA, hrbx, hw, hf⟩ := okLeaf st3 hm3 hc3.2.1
    have h : roomL.eval env2 = true := hc3.1
    rw [hroom] at h
    exact hok st3 lanes hki (.inl ⟨hpc3, by simpa using h⟩) hA hrbx hw hf
  · -- `Ok`, `keccak_steps` full: `grow_one` (5746).
    obtain ⟨lanes, hki, hA, hrbx, hw, hf⟩ := okLeaf st3 hm3 hc3.2.1
    have h : roomL.eval env2 = false := hc3.1
    rw [hroom] at h
    exact hok st3 lanes hki (.inr ⟨hpc3, by simpa using h⟩) hA hrbx hw hf

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
