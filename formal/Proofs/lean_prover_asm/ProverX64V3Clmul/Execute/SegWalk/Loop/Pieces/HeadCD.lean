module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadStage
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s loop head: the stop test (x86-64)

The stop test past `hwB`, for the two stops that read a stream's cursor (`reached`):

- `head_c` (`Stop::First`, `hwC` at 146 and `hwC2` at 157): the list's mark (`ListAt.mark`), none
  on to 175; the marked stream's `next` (the taken streams', `TakenAt`), `0` to the write-back
  (the stop reached), else on to 175;
- `head_d` (`Stop::At`, `hwD` at 163 and `hwD2` at 170): the stop's pc (`StopSlots`) not the pc on
  to 175; its stream's `next` its pops to the write-back, else on to 175.

A stream's 40 bytes lie in the taken streams' block (`Held.stream_ex`). The panics of the bounds
(the lists', the taken streams') are stops.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (walkHead)
open ProverAsm.Model.Segments (segInterp Walk reached)
open ProverX64V3Clmul.Execute.WalkMem (PlanAt ListAt markWord)
open ProverX64V3Clmul.Execute.LoopEnv (toNat_ofNat64)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegRun (segBytes)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

/-! ## A taken stream's bytes -/

/-- **A taken stream's 40 bytes**: data memory in the taken streams' block, not wrapping, apart
from the loop's regions; its `next` at `32`. -/
theorem Held.stream_ex {d : DataMem} {s : LS} (H : Held c s d) {i : Nat}
    (hi : i < s.r.streams.size) :
    Mapped d (s.hs.ptr + BitVec.ofNat 64 (40 * i)) 40 ∧
      NoWrap (s.hs.ptr + BitVec.ofNat 64 (40 * i)) 40 ∧
      (∀ r ∈ c.loopRegs, Apart (s.hs.ptr + BitVec.ofNat 64 (40 * i)) 40 r.1 r.2) ∧
      WordAt d (s.hs.ptr + BitVec.ofNat 64 (40 * i) + 32#64) 8 s.r.streams[i].next := by
  obtain ⟨hsz, hcap, hstr, -⟩ := H.taken
  have hic : i < s.hs.cap.toNat := by omega
  have hc0 : s.hs.cap ≠ 0 := fun h0 ↦ by simp [h0] at hic
  set b : Region := (s.hs.ptr, 40 * s.hs.cap.toNat) with hbd
  have hb : b ∈ s.hs.block 40 := by
    show b ∈ (if s.hs.cap = 0 then [] else [(s.hs.ptr, 40 * s.hs.cap.toNat)])
    simp only [hc0, ↓reduceIte, List.mem_singleton]
    exact hbd
  have hbB : b ∈ s.blocks := LS.hs_blocks hb
  have hbR : b ∈ s.regions c := List.mem_append_right _ hbB
  have hnwb : s.hs.ptr.toNat + 40 * s.hs.cap.toNat ≤ 2 ^ 64 := H.disj.1 b hbR
  set x := s.hs.ptr + BitVec.ofNat 64 (40 * i) with hxd
  have hxT : x.toNat = s.hs.ptr.toNat + 40 * i := by
    rw [hxd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 40 * i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hnw : NoWrap x 40 := by unfold NoWrap; rw [hxT]; omega
  have hsub : ∀ p, InRange x 40 p → InRange b.1 b.2 p := fun p hp ↦ by
    obtain ⟨b', hb', hin⟩ := LoopEnv.VecHdr.inBlock_of hic hp
    have hb'' : b' ∈ (if s.hs.cap = 0 then [] else [(s.hs.ptr, 40 * s.hs.cap.toNat)]) := hb'
    simp only [hc0, ↓reduceIte, List.mem_singleton] at hb''
    rwa [hb''] at hin
  refine ⟨fun j hj ↦ ?_, hnw, fun r hr ↦ ?_, ((hstr i hi).1).next⟩
  · have hin := hsub _ (inRange_off0 hj)
    have h1 := (H.live b hbB).2.1 _ hin
    have e : b.1 + BitVec.ofNat 64 (x + BitVec.ofNat 64 j - b.1).toNat = x + BitVec.ofNat 64 j := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel
    rwa [e] at h1
  · have hrR : r ∈ s.regions c := (c.loopRegs_sublist s).subset hr
    have hr' : r ∈ c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g := by
      have : r ∈ c.fixedRegs ∨ r = (c.sa, segBytes) := by simpa [Ctx.loopRegs] using hr
      rcases this with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ List.mem_cons_self
    exact LoopEnv.apart_of_forall hnw (H.disj.1 r hrR) (by decide) (c.loopRegs_pos r hr)
      fun j hj hin ↦ not_inRange_of_apart' (H.disj.1 r hrR) (H.disj.1 b hbR) (H.cross r hr' b hbB)
        hin (hsub _ (inRange_off0 hj))

/-- **The environment with a taken stream's 40 bytes** as region `5`: well formed. -/
theorem On.env_wfS {s : LS} {m : MachineData} (h : On c s m) {i : Nat}
    (hi : i < s.r.streams.size) {ro : List Nat} {ret : BitVec 64} :
    (c.env m [(s.hs.ptr + BitVec.ofNat 64 (40 * i), 40)] ro ret).WFRo := by
  obtain ⟨hmap, hnw, hap, -⟩ := h.held.stream_ex hi
  refine h.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) fun j j' e e' hne _ hj hj' ↦ ?_
  · rw [List.mem_singleton.1 he]; exact ⟨hmap, hnw⟩
  · rw [List.mem_singleton.1 he]; exact hap
  · have h1 := (List.getElem?_eq_some_iff.mp hj).1
    have h2 := (List.getElem?_eq_some_iff.mp hj').1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega

/-- **A quiet leaf of the stop test, on to 175**: the loop's state at `st` past `hwB`, memory, RAX
and R10 as at `st`, the stop not reached. -/
theorem headMid_quiet {n : Nat} {s : LS} {st st' : MachineState} (hI : LoopInv c a s st'.data)
    (hn : s.r.steps = n) (hr10 : reg st.data .r10 = c.sa)
    (hhead : walkHead c.plan s.r = .ok false) (hpcLt : s.r.pc < c.plan.prog.size)
    (w12 : WordAt st.data.dmem (c.slot 12) 4 s.r.pc) (w184 : WordAt st.data.dmem (c.slot 184) 8 s.r.pc)
    (hrax : reg st.data .rax = BitVec.ofNat 64 (c.ph.atv s.r.pc))
    (hag : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p)
    (hrax' : reg st'.data .rax = reg st.data .rax) (hr10' : reg st'.data .r10 = reg st.data .r10)
    (hpc : st'.pc = Host.addrOf (k + 175))
    (hnr : reached (segInterp c.plan) c.stop (xOf a s) = false) :
    HeadMid k c a 175 n (fun s ↦ reached (segInterp c.plan) c.stop (xOf a s) = false) st' :=
  ⟨hpc, s, hI, hn, hr10'.trans hr10, hhead, hpcLt, w12.of_agree fun _ _ ↦ hag _,
    w184.of_agree fun _ _ ↦ hag _, hrax'.trans hrax, hnr⟩

/-! ## `Stop::First` (`hwC`, `hwC2`) -/

/-- **`Stop::First`** (`hwC` at 146, `hwC2` at 157): no mark on to 175; the marked stream's `next`
`0` to the write-back, else on to 175; the bounds do not panic: the list is one of the plan's, its mark one of the run's streams (`PlanWF.streams`,
`WalkModel.streams`). -/
theorem head_c (hR : E.Ok) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} {st : MachineState}
    (h : HeadMid k c a 146 n (fun s ↦ c.stop = .first ∧ ∃ l, c.plan.lists s.r.pc = some l) st) :
    Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ False ∨
      HeadMid k c a 175 n (fun s ↦ reached (segInterp c.plan) c.stop (xOf a s) = false) st) st := by
  obtain ⟨hpc, s, hI, hn, hr10, hhead, hpcLt, w12, w184, hrax, hstop, l, hl⟩ := h
  have hon := hI.on
  have hL := hI.loopIn hCI
  have hpc32 := hI.model.pcLt
  have H := hon.held
  set pc := s.r.pc with hpcd
  obtain ⟨hj0, hjn, -, -, hLA⟩ := H.listAt hpcLt hl
  set j := c.ph.atv pc with hjd
  set LA := c.ph.lists + BitVec.ofNat 64 (32 * (j - 1)) with hLAd
  have hq : PlanRange c (LA, 28) := .inr (.inr (.inr (.inl ⟨j - 1, by omega, rfl⟩)))
  set env := c.env st.data [(LA, 28)] [5] (Host.addrOf (k + 10606)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wfP hq (by simp)
  have hb5 : env.base 5 = LA :=
    c.env_base_ex (m := st.data) (ro := [5]) (ret := (Host.addrOf (k + 10606)).toBitVec) (n := 5)
      (j := 0) (r := (LA, 28)) rfl
  have hLists : env.load 0 1480 8 = c.ph.lists := by
    rw [show env.load 0 1480 8 = _ from
      c.load_slot (hon.slot (w := (1472, 8, c.ph.lists.toNat)) (by simp [slotWords])),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrax' : (Sym.reg .rax).eval env = BitVec.ofNat 64 j := hrax
  have hm : Match env hSC st.data := by
    refine hon.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ ?_
    rw [List.mem_singleton.1 hq]
    show BinOp.apply .add .W64 (env.load 0 1480 8) (BinOp.apply .shl .W64
      (BinOp.apply .add .W64 ((Sym.reg .rax).eval env) (BitVec.ofNat 64 18446744073709551615))
      (BitVec.ofNat 64 5)) = env.base 5 + BitVec.ofInt 64 0
    rw [hLists, hrax', LoopEnv.addM1_eval (by omega), LoopEnv.shl5_eval, hb5]
    simp only [BinOp.apply, low_W64, ext_W64]
    simp [hLAd]
  -- The mark.
  have hmkLt : markWord l.mark < 2 ^ 32 := by have := LoopEnv.lt_of_wordAt hLA.mark; simpa using this
  have hMk : env.load 5 24 4 = BitVec.ofNat 64 (markWord l.mark) :=
    LoopEnv.load_of_wordAt hb5 hLA.mark
  have cMx : hcCMx.eval env = decide (markWord l.mark = 4294967295) := by
    show CmpOp.apply .eq .W64 (env.load 5 24 4) (BitVec.ofNat 64 4294967295) = _
    rw [LoopEnv.eq64_apply, hMk, toNat_ofNat64 (by omega), toNat_ofNat64 (by decide)]
  have hszW : WordAt st.data.dmem (c.slot 480) 8 s.r.streams.size :=
    hon.slot (w := (480, 8, s.r.streams.size)) (by simp [slotWords])
  have hsz64 : s.r.streams.size < 2 ^ 64 := by have := LoopEnv.lt_of_wordAt hszW; simpa using this
  have cSz : hcCSz.eval env = decide (s.r.streams.size ≤ markWord l.mark) := by
    show (CmpOp.apply .ult .W64 (env.load 0 488 8) (env.load 5 24 4) ||
      CmpOp.apply .eq .W64 (env.load 0 488 8) (env.load 5 24 4)) = _
    rw [LoopEnv.le64_apply, show env.load 0 488 8 = _ from c.load_slot hszW, hMk,
      toNat_ofNat64 hsz64, toNat_ofNat64 (by omega)]
  have hnlW : WordAt st.data.dmem (c.slot 1096) 8 c.ph.nLists := hon.slot (w := (1096, 8, c.ph.nLists)) (by simp [slotWords])
  have hnl64 : c.ph.nLists < 2 ^ 64 := by have := LoopEnv.lt_of_wordAt hnlW; simpa using this
  have hj64 : j < 2 ^ 64 := by omega
  have cJ : hcCJ.eval env = !decide (j - 1 < c.ph.nLists) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 ((Sym.reg .rax).eval env) (BitVec.ofNat 64 18446744073709551615)) (env.load 0 1104 8)) = _
    rw [LoopEnv.ult64_apply, hrax', LoopEnv.addM1_eval (by omega), show env.load 0 1104 8 = _ from c.load_slot hnlW, toNat_ofNat64 (by omega), toNat_ofNat64 hnl64]
  have hmkS0 : ∀ mk, l.mark = some mk → mk < s.r.streams.size := fun mk hmk ↦ by
    have h1 := (c.planWF.streams pc l hl).2 mk hmk
    have h2 := hCI.model.streams
    have h3 := hI.model.mem.streams
    omega
  refine (hL.fixed hR).walk1 hR (hL.plan hon.held hq) hpl hwC_leaves hwf ⟨rfl, trivial, rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨_, ⟨h1, _⟩, _⟩ ↦ by dsimp only at h1; rw [cJ] at h1; exact absurd (show j - 1 < c.ph.nLists by omega) (by simpa using h1),
      fun st' ⟨hm', ⟨h1, _, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨_, ⟨h1, h2, _⟩, _⟩ ↦ by
        dsimp only at h1 h2; rw [cSz] at h1; rw [cMx] at h2
        cases hmk : l.mark with
        | none => rw [hmk] at h2; simp [markWord] at h2
        | some mk =>
          rw [hmk] at h1
          exact absurd (of_decide_eq_true h1) (Nat.not_le_of_lt (hmkS0 mk hmk)),
      fun st' ⟨hm', ⟨h1, h2, _, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · -- No mark: on to 175.
    dsimp only at h1; rw [cMx] at h1
    have hnone : l.mark = none := by
      cases hmk : l.mark with
      | none => rfl
      | some m =>
        have := hLA.markLt m hmk
        have h1' := of_decide_eq_true h1
        rw [hmk] at h1'
        simp only [markWord] at h1'
        omega
    obtain ⟨hmem, hrsp, hr15, hr10S, hraxS⟩ := hwC_S1
    obtain ⟨hI', hag⟩ := hI.quiet hwf hm' hmem hrsp hr15 rfl
    exact .done _ (.inr (.inr (headMid_quiet hI' hn hr10 hhead hpcLt w12 w184 hrax hag
      (hm'.regs _ _ hraxS) (hm'.regs _ _ hr10S) hpc' (reached_first_none hstop hl hnone))))
  · -- The mark `mk`, a taken stream: on to its `next`.
    dsimp only at h1 h2; rw [cSz] at h1; rw [cMx] at h2
    obtain ⟨mk, hmk⟩ : ∃ mk, l.mark = some mk := by
      cases hmk : l.mark with
      | none => rw [hmk] at h2; simp [markWord] at h2
      | some m => exact ⟨m, rfl⟩
    have hmkW : markWord l.mark = mk := by rw [hmk]; rfl
    have hmkS : mk < s.r.streams.size := by
      have := of_decide_eq_false h1; rw [hmkW] at this; omega
    obtain ⟨⟨hmem, hrsp, hr15, hr10S, hraxS⟩, hrdiS⟩ := hwC_S3
    obtain ⟨hI', hag⟩ := hI.quiet hwf hm' hmem hrsp hr15 rfl
    have hrdi : reg st'.data .rdi = BitVec.ofNat 64 mk := by
      rw [show reg st'.data .rdi = _ from hm'.regs _ _ hrdiS]
      show env.load 5 24 4 = _
      rw [hMk, hmkW]
    have hon' := hI'.on
    -- `hwC2`: the stream's `next`.
    obtain ⟨-, -, -, hnext⟩ := hon'.held.stream_ex hmkS
    set x := s.hs.ptr + BitVec.ofNat 64 (40 * mk) with hxd
    set env2 := c.env st'.data [(x, 40)] [5] 0 with henv2
    have hwf2 : env2.WFRo := hon'.env_wfS hmkS
    have hb5' : env2.base 5 = x :=
      c.env_base_ex (m := st'.data) (ro := [5]) (ret := 0) (n := 5) (j := 0) (r := (x, 40)) rfl
    have hHs : env2.load 0 832 8 = s.hs.ptr := by
      rw [show env2.load 0 832 8 = _ from
        c.load_slot (hon'.slot (w := (824, 8, s.hs.ptr.toNat)) (by simp [slotWords])),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hrdi' : st'.data.regs.get64 .rdi = BitVec.ofNat 64 mk := hrdi
    have hm2 : Match env2 hSC2 st'.data := by
      refine hon'.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ ?_
      rw [List.mem_singleton.1 hq]
      show BinOp.apply .add .W64 (env2.load 0 832 8) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (st'.data.regs.get64 .rdi)
          (BinOp.apply .mul .W64 (st'.data.regs.get64 .rdi) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = env2.base 5 + BitVec.ofInt 64 0
      rw [hHs, hrdi', hb5']
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [LoopEnv.i5_mul8]
      simp [hxd]
    have hnx64 : s.r.streams[mk].next < 2 ^ 64 := by
      have := LoopEnv.lt_of_wordAt hnext; simpa using this
    have hNx : env2.load 5 32 8 = BitVec.ofNat 64 s.r.streams[mk].next :=
      LoopEnv.load_of_wordAt hb5' hnext
    have cC2 : hcC2.eval env2 = !decide (s.r.streams[mk].next = 0) := by
      show (!CmpOp.apply .eq .W64 (env2.load 5 32 8) (BitVec.ofNat 64 0)) = _
      rw [LoopEnv.eq64_apply, hNx, toNat_ofNat64 hnx64]
      rfl
    have hreach := reached_first (a := a) hstop hl hmk hmkS
    refine (hL.fixed hR).walk1 hR (x := (x, 40)) (ret := 0) (m := st'.data) (hL.stream hR hon' hmkS) hpl hwC2_leaves hwf2 ⟨trivial, trivial, trivial⟩ hpc' hm2
      ⟨fun st'' ⟨hm'', ⟨h3, _⟩, hpc''⟩ ↦ ?_, fun st'' ⟨hm'', ⟨h3, _⟩, hpc''⟩ ↦ ?_, trivial⟩
    · -- `next ≠ 0`: on to 175.
      dsimp only at h3; rw [cC2] at h3
      have h3' : ¬ s.r.streams[mk].next = 0 := by simpa using h3
      obtain ⟨hmem2, hrsp2, hr152, hr10S2, hraxS2⟩ := hwC2_S0
      obtain ⟨hI'', hag2⟩ := hI'.quiet hwf2 hm'' hmem2 hrsp2 hr152 rfl
      refine .done _ (.inr (.inr (headMid_quiet hI'' hn hr10 hhead hpcLt w12 w184 hrax
        (fun p ↦ (hag2 p).trans (hag p)) ((hm''.regs _ _ hraxS2).trans (hm'.regs _ _ hraxS))
        ((hm''.regs _ _ hr10S2).trans (hm'.regs _ _ hr10S)) hpc'' ?_)))
      rw [hreach]
      simpa using h3'
    · -- `next = 0`: the stop reached, to the write-back.
      dsimp only at h3; rw [cC2] at h3
      have h3' : s.r.streams[mk].next = 0 := by simpa using h3
      obtain ⟨hmem2, hraxS2, hrbxS2, hrcxS2, hrsp2, hr152⟩ := hwC2_S1
      obtain ⟨hI'', hag2⟩ := hI'.quiet hwf2 hm'' hmem2 hrsp2 hr152 rfl
      have w12' : WordAt st'.data.dmem (c.slot 12) 4 pc := w12.of_agree fun _ _ ↦ hag _
      have hfpW := hon'.held.fp
      refine .done _ (.inl ⟨⟨s, hI.model.rel, hn, .inr (by rw [hreach]; simpa using h3')⟩, exitSt_of hI'' hpc'' (b := true)
        (Walk.stopped (s := xOf a s) hhead (by rw [hreach]; simpa using h3')) ?_ ?_ ?_⟩)
      · rw [show reg st''.data .rax = _ from hm''.regs _ _ hraxS2]
        show (env2.load 0 20 4).toNat % 2 ^ 32 = pc
        rw [show env2.load 0 20 4 = _ from c.load_slot w12', toNat_ofNat64 (by omega),
          Nat.mod_eq_of_lt hI.model.pcLt]
      · rw [show reg st''.data .rcx = _ from hm''.regs _ _ hrcxS2]
        show (env2.load 0 132 4).toNat % 2 ^ 32 = s.r.fp
        rw [show env2.load 0 132 4 = _ from c.load_slot hfpW, toNat_ofNat64 (by have := hI.model.fpLt; omega),
          Nat.mod_eq_of_lt hI.model.fpLt]
      · rw [show reg st''.data .rbx = _ from hm''.regs _ _ hrbxS2]
        show (BinOp.apply .merge .W8 (st'.data.regs.get64 .rbx) (BitVec.ofNat 64 1)).toNat % 2 ^ 8 = 1
        rw [LoopEnv.merge8_toNat]
        rfl

/-! ## `Stop::At` (`hwD`, `hwD2`) -/

/-- **`Stop::At`** (`hwD` at 163, `hwD2` at 170): the stop's pc not the pc on to 175; its stream's
`next` its pops to the write-back, else on to 175; the stream is one of the run's
(`WalkModel.stop`), so its bound does not panic. -/
theorem head_d (hR : E.Ok) (hCI : CallIn E c a) (hpl : Placed code k) {n : Nat} {st : MachineState}
    (h : HeadMid k c a 163 n (fun s ↦ (∃ p q r, c.stop = .at p q r) ∧
      ∃ l, c.plan.lists s.r.pc = some l) st) :
    Eventually E.tr (fun st ↦ (HeadEnds c a n ∧ ExitSt k c a st) ∨ False ∨
      HeadMid k c a 175 n (fun s ↦ reached (segInterp c.plan) c.stop (xOf a s) = false) st) st := by
  obtain ⟨hpc, s, hI, hn, hr10, hhead, hpcLt, w12, w184, hrax, ⟨p, q, r, hstop⟩, l, hl⟩ := h
  have hon := hI.on
  have hL := hI.loopIn hCI
  have hpc32 := hI.model.pcLt
  set pc := s.r.pc with hpcd
  obtain ⟨-, spc, sst, pops, w1088, w1456, w1840, w1832, hsstLt, hsat⟩ := hon.slots.2.1
  obtain ⟨rfl, rfl, rfl⟩ := hsat p q r hstop
  set env := c.env st.data [] [] (Host.addrOf (k + 10686)).toBitVec with henv
  have hwf : env.WFRo := hon.env_wf0
  have hspcLt : spc < 2 ^ 32 := by have := LoopEnv.lt_of_wordAt w1088; simpa using this
  have hszW : WordAt st.data.dmem (c.slot 480) 8 s.r.streams.size :=
    hon.slot (w := (480, 8, s.r.streams.size)) (by simp [slotWords])
  have hsz64 : s.r.streams.size < 2 ^ 64 := by have := LoopEnv.lt_of_wordAt hszW; simpa using this
  have cPc : hcDPc.eval env = !decide (pc = spc) := by
    show (!CmpOp.apply .eq .W32 (env.load 0 20 4) (env.load 0 1096 4)) = _
    rw [LoopEnv.eq32_apply, show env.load 0 20 4 = _ from c.load_slot w12,
      show env.load 0 1096 4 = _ from c.load_slot w1088, toNat_ofNat64 (by omega),
      toNat_ofNat64 (by omega), Nat.mod_eq_of_lt hpc32, Nat.mod_eq_of_lt hspcLt]
  have cSz : hcDSz.eval env = decide (s.r.streams.size ≤ sst) := by
    show (CmpOp.apply .ult .W64 (env.load 0 488 8) (env.load 0 1464 8) ||
      CmpOp.apply .eq .W64 (env.load 0 488 8) (env.load 0 1464 8)) = _
    rw [LoopEnv.le64_apply, show env.load 0 488 8 = _ from c.load_slot hszW,
      show env.load 0 1464 8 = _ from c.load_slot w1456, toNat_ofNat64 hsz64,
      toNat_ofNat64 (by omega)]
  refine (hL.fixed hR).walk hR hpl hwD_leaves hwf ⟨trivial, rfl, trivial, trivial⟩ hpc hon.match0
    ⟨fun st' ⟨hm', ⟨h1, _⟩, hpc'⟩ ↦ ?_,
      fun st' ⟨_, ⟨h1, _⟩, _⟩ ↦ by
        dsimp only at h1; rw [cSz] at h1
        have h2 := hCI.model.stop _ _ _ hstop
        have h3 := hI.model.mem.streams
        exact absurd (of_decide_eq_true h1) (by omega),
      fun st' ⟨hm', ⟨h1, h2, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · -- Another pc: on to 175.
    dsimp only at h1; rw [cPc] at h1
    have h1' : ¬ pc = spc := by simpa using h1
    obtain ⟨hmem, hrsp, hr15, hr10S, hraxS⟩ := hwD_S0
    obtain ⟨hI', hag⟩ := hI.quiet hwf hm' hmem hrsp hr15 rfl
    exact .done _ (.inr (.inr (headMid_quiet hI' hn hr10 hhead hpcLt w12 w184 hrax hag
      (hm'.regs _ _ hraxS) (hm'.regs _ _ hr10S) hpc' (reached_at_pc hstop h1'))))
  · -- At the pc, the stream a taken one: on to its `next`.
    dsimp only at h1 h2; rw [cSz] at h1; rw [cPc] at h2
    have hsS : sst < s.r.streams.size := by have := of_decide_eq_false h1; omega
    have h2' : pc = spc := by simpa using h2
    obtain ⟨hmem, hrsp, hr15, hr10S, hraxS⟩ := hwD_S2
    obtain ⟨hI', hag⟩ := hI.quiet hwf hm' hmem hrsp hr15 rfl
    have hon' := hI'.on
    obtain ⟨-, -, -, hnext⟩ := hon'.held.stream_ex hsS
    set x := s.hs.ptr + BitVec.ofNat 64 (40 * sst) with hxd
    set env2 := c.env st'.data [(x, 40)] [5] 0 with henv2
    have hwf2 : env2.WFRo := hon'.env_wfS hsS
    have hb5' : env2.base 5 = x :=
      c.env_base_ex (m := st'.data) (ro := [5]) (ret := 0) (n := 5) (j := 0) (r := (x, 40)) rfl
    have hag' : ∀ {o n v : Nat}, WordAt st.data.dmem (c.slot o) n v →
        WordAt st'.data.dmem (c.slot o) n v := fun hw ↦ hw.of_agree fun i _ ↦ hag _
    have hm2 : Match env2 hSD2 st'.data := by
      refine hon'.handler_match (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ ?_
      rw [List.mem_singleton.1 hq]
      show env2.load 0 1840 8 = env2.base 5 + BitVec.ofInt 64 0
      rw [show env2.load 0 1840 8 = _ from c.load_slot (hag' w1832), BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hb5']
      simp
    have hnx64 : s.r.streams[sst].next < 2 ^ 64 := by
      have := LoopEnv.lt_of_wordAt hnext; simpa using this
    have hpops64 : pops < 2 ^ 64 := by have := LoopEnv.lt_of_wordAt w1840; simpa using this
    have cD2 : hcD2.eval env2 = decide (s.r.streams[sst].next = pops) := by
      show CmpOp.apply .eq .W64 (env2.load 5 32 8) (env2.load 0 1848 8) = _
      rw [LoopEnv.eq64_apply, LoopEnv.load_of_wordAt hb5' hnext,
        show env2.load 0 1848 8 = _ from c.load_slot (hag' w1840), toNat_ofNat64 hnx64,
        toNat_ofNat64 hpops64]
    have hreach := reached_at (a := a) hstop hl h2' hsS
    refine (hL.fixed hR).walk1 hR (x := (x, 40)) (ret := 0) (m := st'.data) (hL.stream hR hon' hsS) hpl hwD2_leaves hwf2 ⟨trivial, trivial, trivial⟩ hpc' hm2
      ⟨fun st'' ⟨hm'', ⟨h3, _⟩, hpc''⟩ ↦ ?_, fun st'' ⟨hm'', ⟨h3, _⟩, hpc''⟩ ↦ ?_, trivial⟩
    · -- `next` the pops: the stop reached, to the write-back.
      dsimp only at h3; rw [cD2] at h3
      have h3' := of_decide_eq_true h3
      obtain ⟨hmem2, hraxS2, hrbxS2, hrcxS2, hrsp2, hr152⟩ := hwD2_S0
      obtain ⟨hI'', -⟩ := hI'.quiet hwf2 hm'' hmem2 hrsp2 hr152 rfl
      refine .done _ (.inl ⟨⟨s, hI.model.rel, hn, .inr (by rw [hreach]; simpa using h3')⟩, exitSt_of hI'' hpc'' (b := true)
        (Walk.stopped (s := xOf a s) hhead (by rw [hreach]; simpa using h3')) ?_ ?_ ?_⟩)
      · rw [show reg st''.data .rax = _ from hm''.regs _ _ hraxS2]
        show (env2.load 0 1096 4).toNat % 2 ^ 32 = pc
        rw [show env2.load 0 1096 4 = _ from c.load_slot (hag' w1088), toNat_ofNat64 (by omega),
          Nat.mod_eq_of_lt hspcLt, h2']
      · rw [show reg st''.data .rcx = _ from hm''.regs _ _ hrcxS2]
        show (env2.load 0 132 4).toNat % 2 ^ 32 = s.r.fp
        rw [show env2.load 0 132 4 = _ from c.load_slot hon'.held.fp,
          toNat_ofNat64 (by have := hI.model.fpLt; omega), Nat.mod_eq_of_lt hI.model.fpLt]
      · rw [show reg st''.data .rbx = _ from hm''.regs _ _ hrbxS2]
        show (BinOp.apply .merge .W8 (st'.data.regs.get64 .rbx) (BitVec.ofNat 64 1)).toNat % 2 ^ 8 = 1
        rw [LoopEnv.merge8_toNat]
        rfl
    · -- Not yet: on to 175.
      dsimp only at h3; rw [cD2] at h3
      have h3' := of_decide_eq_false h3
      obtain ⟨hmem2, hrsp2, hr152, hr10S2, hraxS2⟩ := hwD2_S1
      obtain ⟨hI'', hag2⟩ := hI'.quiet hwf2 hm'' hmem2 hrsp2 hr152 rfl
      refine .done _ (.inr (.inr (headMid_quiet hI'' hn hr10 hhead hpcLt w12 w184 hrax
        (fun p ↦ (hag2 p).trans (hag p)) ((hm''.regs _ _ hraxS2).trans (hm'.regs _ _ hraxS))
        ((hm''.regs _ _ hr10S2).trans (hm'.regs _ _ hr10S)) hpc'' ?_)))
      rw [hreach]
      simpa using h3'

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
