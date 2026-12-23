module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Err

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s zero error: the call

The zero's error path from its entry (10497) to the error exit (9807), over a handler's context
`z` at the path's entry (`z.m0` the machine there, `z.σ`, `z.h`, `z.s`, `z.tb` the runtime and
the segment's machine there, `HFrame z`): the walk stores `BackSolveThroughZero`'s tag `4` at
`528(%rsp)` and calls `ExecError::new` with the error at `192(%rsp)`, the program the word at
`88(%rsp)`, the pc the `u32` at `12(%rsp)` (`zero_call`), then jumps to the exit (`zero_exit`),
with `ErrBody z 4` and memory changed since `z.m0` only in the cuts' dirty ranges, the callees'
outer memory and unmapped bytes.

`ErrReads`: what `ExecError::new` reads besides its arguments (the program's sites, their bytes,
the strings), which the frame's writes keep.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody RcIns rc_frame inLim_of
  frame_sub frame_byte out_window scratch_W word_of_wordAt sub8_add out_frame toNat_ofNat_lt
  known_of_wordAt toNat_ofNat_of_wordAt edgeOk2_lim)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Cells (afterErr exitErr limErr climErr resErr
  regions_rs frameBytes dirtyRs)

@[expose] public section

/-- **What `ExecError::new` reads, kept by the frame's writes**: at a call (RSP `R - 8`) from
memory that agrees with `z.m0` outside the frame, the program's sites (`SitesAt`), their bytes
(`SitesOff`) and the strings (`ErrConstsAt`), under `z.σ`. -/
def ErrReads [Kraken.Labels] (z : HCtx) : Prop :=
  ∀ m : MachineData, rspOf m = z.R - 8#64 →
    (∀ p, ¬ InRange (frameReg z.R).1 (frameReg z.R).2 p → m.dmem.get? p = z.m0.dmem.get? p) →
    SitesAt m.dmem (BitVec.ofNat 64 z.prog) ∧ SitesOff z.σ m z.S (BitVec.ofNat 64 z.prog) ∧
      ErrConstsAt z.σ m z.S

/-- **The handler's context at `m`**: `c`'s, the runtime `σ1`, the tables `h1`, the machine `s`,
`TABLE` `tb1` (a step's witnesses at `m`). -/
def zctx (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow) (tb1 : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c.toHCtx with σ := σ1, h := h1, s := s, tb := tb1, m0 := m }

/-- The path's ghosts: the fixed ones of `z.m0` with `fsz = 8`; the program, the pc. -/
def gZ [Kraken.Labels] (z : HCtx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG z.m0 8 j
  else if j = 31 then BitVec.ofNat 64 z.prog else if j = 32 then BitVec.ofNat 64 z.pc else 0

/-- **The ghosts every cut keeps**: the frame's base, the program, the pc. -/
structure Gh (z : HCtx) (g : Nat → BitVec 64) : Prop where
  base : g 17 = z.R - 8#64
  prog : g 31 = BitVec.ofNat 64 z.prog
  pc : g 32 = BitVec.ofNat 64 z.pc

/-- The facts at the entry: the ghosts, the direction flag. -/
def PZ (z : HCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop := Gh z g ∧ d.df = false

/-- The facts after `ExecError::new`: the ghosts, the direction flag, the exit's body. -/
def PA [Kraken.Labels] (z : HCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh z g ∧ d.df = false ∧ ErrBody z 4 d

/-- A byte of the cuts' dirty ranges (`Cells.dirtyRs`, region 0 at `R - 8`), as a number. -/
def DirtyN (R p : BitVec 64) : Prop :=
  ∃ q ∈ dirtyRs, R.toNat - 8 + q.2.1 ≤ p.toNat ∧ p.toNat < R.toNat - 8 + q.2.2

/-- **At the error exit** (9807): RSP `R`, the direction flag clear, the exit's body, memory
changed since `z.m0` only in the dirty ranges, the callees' outer memory and unmapped bytes. -/
structure ZOut [Kraken.Labels] (z : HCtx) (d : MachineData) : Prop where
  rsp : rspOf d = z.R
  df : d.df = false
  body : ErrBody z 4 d
  same : SameOutside z.m0.dmem d.dmem fun p ↦ DirtyN z.R p ∨ Out z p ∨ Unm z.m0 p

end

public section

variable [Host] {k : Nat} {z : HCtx}

theorem gZ_gh (H : HFrame z) : Gh z (gZ z) where
  base := by
    show fixedG z.m0 8 17 = _
    simp [fixedG, H.rsp]
  prog := rfl
  pc := rfl

theorem gZ_fixed (H : HFrame z) : Fixed z.m0 8 (gZ z) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gZ, this, ↓reduceIte]
    exact fixedG_reg z.m0 8 r
  ret := by simp [gZ, fixedG]
  base := by
    have := (gZ_gh H).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- **A cut over the frame alone is well formed** where the frame is mapped. -/
theorem wf_rs (H : HFrame z) {B : Cut2} (hrs : B.rs = Cells.rs) {g : Nat → BitVec 64}
    (hg : Gh z g) {d : MachineData} (hmap : Mapped d.dmem (z.R - 8#64) (frameBytes + 8)) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_rs (k := k) hrs (g := g) (d := d)
  rw [hg.base] at hreg
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmap, H.frame.noWrap⟩, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
  omega

/-- **The path's entry is at the cut `entry`**: the program at `88(%rsp)`, the pc at `12`. -/
theorem entry_at (H : HFrame z) (hdf : z.m0.df = false)
    (hprog : WordAt z.m0.dmem (z.R + 88#64) 8 z.prog)
    (hpc : WordAt z.m0.dmem (z.R + 12#64) 4 z.pc) :
    At2 k z.m0 8 (Out z) NoH entry (PZ z) (gZ z) ⟨z.m0, Host.addrOf (k + 10497)⟩ where
  pc := rfl
  fixed := gZ_fixed H
  wf := wf_rs H rfl (gZ_gh H) H.frame.mapped
  m := by
    have hg := gZ_gh H
    have hfx := gZ_fixed H
    have b0 : (entry.envAt k (gZ z) z.m0).base 0 = z.R - 8#64 := by
      rw [Cells.base_rs (k := k) rfl]; exact hg.base
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · simp only [entry, Cells.mkCut, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      show rspOf z.m0 = (entry.envAt k (gZ z) z.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · simp only [entry, Cells.mkCut, List.mem_cons, List.not_mem_nil, or_false] at hw
      change z.m0.dmem.get? ((entry.envAt k (gZ z) z.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (entry.envAt k (gZ z) z.m0)) i)
      rcases hw with rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
      · exact known_of_wordAt (FrameAddress.frameW hprog)
          (by show (gZ z 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt hprog le_rfl) i hi
      · exact known_of_wordAt (FrameAddress.frameW hpc)
          (by show (gZ z 32).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt hpc (by decide)) i hi
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) rfl (g := gZ z) (d := z.m0)
    rw [(gZ_gh H).base] at hreg
    have hr' : (entry.envAt k (gZ z) z.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp hr').1
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact out_frame H
  born r hr := by cases hr
  p := ⟨gZ_gh H, hdf⟩

/-- A byte of a cut's ranges in region 0 (the frame at `R - 8`), below its end, is a frame
byte. -/
theorem inLim_frame (H : HFrame z) {env : Env}
    (hreg : env.regions = [(z.R - 8#64, frameBytes + 8)]) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true) {a : BitVec 64}
    (ha : InLim env lim a) : InRange (frameReg z.R).1 (frameReg z.R).2 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hreg, hq'.1] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw : NoWrap (z.R - 8#64) frameRegBytes := H.frame.noWrap
  show InRange (z.R - 8#64) frameRegBytes a
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  simp only [frameRegBytes, frameBytes] at *
  omega

/-- **The call of `ExecError::new`** from the walk's call leaf: at the cut after it
(`afterErr 10505`) with `PA`, or a stop entry in the call. -/
theorem zero_call (hE : ExecErrorNewSpec z.rt z.S) (H : HFrame z)
    (hrd : ErrReads z)
    (hA : At2 k z.m0 8 (Out z) NoH entry (PZ z) (gZ z) ⟨z.m0, Host.addrOf (k + 10497)⟩)
    {st1 : MachineState} (hm : Match (entry.envAt k (gZ z) z.m0) wZ.S0 st1.data)
    (hpc : Stop.Ok (entry.envAt k (gZ z) z.m0) k st1 (.call execErrorNewLabel 10505)) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k z.m0 8 (Out z) NoH (afterErr 10505) (PA z)
        (gC [] [] resErr (entry.envAt k (gZ z) z.m0) st2.data) st2 ∨ AtStop st2) st1 := by
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := ok_ZErr
  obtain ⟨hg, hdf⟩ := hA.p
  set env := entry.envAt k (gZ z) z.m0 with henv
  have hreg : env.regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [henv, regions_rs (k := k) rfl, hg.base]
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
  have hk01 : Kept z.m0.dmem st1.data.dmem := hm.kept_ro hwf
  -- The walk wrote only in the frame.
  have hw01 : SameOutside z.m0.dmem st1.data.dmem
      (InRange (frameReg z.R).1 (frameReg z.R).2) := fun p hp ↦
    (hm.sameOutside_within hwf hlim) p fun hq ↦ hp (inLim_frame H hreg (by decide) hq)
  have hPc : SegCallPre z.rt z.S z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb st1.data :=
    SegOn.call H.on H.frame H.rsp H.align hr1 (hm.df.trans hdf) hk01 hw01
  have hrdi1 : reg st1.data .rdi = z.R + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show env.base 0 + BitVec.ofInt 64 200 = _
    rw [hb0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl, sub8_add _ 200 (by decide)]
  have hrcx1 : reg st1.data .rcx = z.R + 528#64 := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    show env.base 0 + BitVec.ofInt 64 536 = _
    rw [hb0, show BitVec.ofInt 64 536 = BitVec.ofNat 64 536 from rfl, sub8_add _ 536 (by decide)]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 z.prog := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    exact hg.prog
  -- The error's and the fault's bytes: in the frame.
  have hfE := frame_sub H (j := 200) (n := errBytes) (by decide) (by decide) (by decide)
  have hfF := frame_sub H (j := 536) (n := faultBytes) (by decide) (by decide) (by decide)
  have nwE : NoWrap (z.R + 192#64) errBytes := hfE.1
  have eE : (z.R + 192#64).toNat = z.R.toNat - 8 + 200 := hfE.2.1
  have inE : ∀ p, InRange (z.R + 192#64) errBytes p →
      InRange (frameReg z.R).1 (frameReg z.R).2 p := hfE.2.2
  have eF : (z.R + 528#64).toNat = z.R.toNat - 8 + 536 := hfF.2.1
  have inF : ∀ p, InRange (z.R + 528#64) faultBytes p →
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
    refine ⟨hPc.rt, hPc.df, hPc.align, ⟨hmapE inE, nwE, fun p ⟨r, hr, hin⟩ ho ↦ ?_,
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
      simp only [errBytes]
      omega
  refine Eventually.bind (hA.callS (Stp := AtStop) (B := afterErr 10505) (σ := []) (res := [])
    (resM := resErr) (p := 1) (cp := []) (H' := NoH) (P' := PA z)
    (Rc := RcIns env z) hm hpc (hE z.σ) key rfl hok ?_) ?_
  · intro st2 hq
    obtain ⟨hdf2, σ', eb, hrt, hno', hnew, hls, hha⟩ := hq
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
    have hgh : Gh z (gC [] [] resErr env st2.data) := ⟨hg.base, hg.prog, hg.pc⟩
    obtain ⟨cap, ptr, hcapW, hlt, hptr, heb, hf, -⟩ := hnew
    -- The fault's tag, stored by the walk, copied into the error.
    have htag1 : ∀ i < 4, st1.data.dmem.get? (z.R + 528#64 + BitVec.ofNat 64 i) =
        some (UInt8.ofNat (4 / 256 ^ i)) := by
      have hbw := hm.bytesAt_write (r := 0) (o := 536) (n := 4) (v := .lit 4)
        (b := z.R - 8#64) (sz := frameBytes + 8) (by rw [hreg]; rfl) (by decide) ok_ZErr_tag
      intro i hi
      rw [show z.R + 528#64 = z.R - 8#64 + BitVec.ofNat 64 536 from
        (sub8_add _ 536 (by decide)).symm, hbw i (by simpa using hi)]
      interval_cases i <;> rfl
    have hf' : ∀ i < 4, st2.data.dmem.get? (z.R + 192#64 + BitVec.ofNat 64 (24 + i)) =
        some (UInt8.ofNat (4 / 256 ^ i)) := fun i hi ↦ by
      have := hf i (by simp only [faultBytes]; omega)
      rw [hrcx1] at this
      rw [this]
      exact htag1 i hi
    have htagW : ∀ {a : BitVec 64}, (∀ i < 4, a + BitVec.ofNat 64 i =
        z.R + 192#64 + BitVec.ofNat 64 (24 + i)) → WordAt st2.data.dmem a 4 4 :=
      fun ha ↦ wordAt_of_digits (by decide) fun i hi ↦ by rw [ha i hi, hf' i hi]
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
    refine ⟨⟨rc_frame hA rfl (fun r b n hb i hi ↦ ?_) chg, fun a h ↦ h.out,
      fun r b n hb i hi ↦ RcIns.apart hb hi, hrt.1.2, fun r hr ↦ hrt.1.1 r hr⟩,
      (fun _ h ↦ by cases h), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (gC_gok [] [] resErr _ _) hcov (ha.elim id False.elim)),
      hgh, hdf2, σ', eb, ⟨hk01.trans hrt.1.2, hrt.2.1, hrt.2.2.1, fun p hp ↦ ?_,
        fun p ho ↦ ?_, hrt.2.2.2.2.2⟩, ?_, fun b ↦ ?_, fun b hb ↦ ?_, hfresh, ?_, htagW ?_⟩
    · -- the frame, mapped at the entry
      rw [hreg] at hb
      have hr0 : r < 1 := (List.getElem?_eq_some_iff.mp hb).1
      obtain rfl : r = 0 := by omega
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · -- memory: the call's writes, the walk's in the frame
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
        · by_cases hb : b ∈ z.h.blocks
          · exact .inr (List.mem_append_left _ hb)
          · exact .inl ⟨hσ, hb⟩
        · exact .inr (List.mem_append_right _ he)
      · rintro (⟨hσ, -⟩ | hb)
        · exact .inl ⟨hσ, fun h ↦ by cases h⟩
        · rcases List.mem_append.1 hb with hb | hb
          · exact .inl ⟨(H.on.held.live b hb).1, fun h ↦ by cases h⟩
          · exact .inr hb
    · -- the error's blocks, handed out
      rw [tableNew_self, List.append_nil] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact .inl hb
      · exact .inr (Handed.mono_gift (hfresh b hb) fun _ h ↦ h.elim)
    · -- the error at `192(%rsp)`
      refine ⟨cap, ptr, 4, 0, 0, hcapW, hlt, hptr, htagW fun i _ ↦ addr_add _ 24 i,
        fun h ↦ absurd h (by decide), ?_⟩
      rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc]
    · -- the tag at `216(%rsp)`
      intro i _
      rw [addr_add z.R 216 i, addr_add z.R 192 (24 + i), show 216 + i = 192 + (24 + i) by omega]
  · intro st2 h2
    exact .done _ h2

/-- **From the cut after `ExecError::new` to the error exit** (9807): `ZOut`. -/
theorem zero_exit (hp : Placed code k) (H : HFrame z) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH (afterErr 10505) (PA z) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + 9807) ∧ ZOut z st'.data) st := by
  obtain ⟨hg, hdf, hbody⟩ := hA.p
  refine hA.walk hp wZE ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hok, hcov, hrspE⟩ := ok_ZExit
  have hreg : ((afterErr 10505).envAt k g st.data).regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim hok) q fun ⟨_, hq, _⟩ ↦ by cases hq
  have hg' : Gh z (gOf [] ((afterErr 10505).envAt k g st.data)) := hg
  have hB : At2 k z.m0 8 (Out z) NoH (exitErr 9807) (fun g _ ↦ Gh z g)
      (gOf [] ((afterErr 10505).envAt k g st.data)) st' :=
    hA.next (B := exitErr 9807) (σ := []) (p := 1) hm hpc hok (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim))) hg'
  have hreg' : ((exitErr 9807).envAt k (gOf [] ((afterErr 10505).envAt k g st.data))
      st'.data).regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg'.base]
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  refine .done _ ⟨hpc, ?_, hm.df.trans hdf, hbody.of_same hsame, fun p hp ↦ hB.frame p fun h ↦ hp ?_⟩
  · -- RSP: region 0's base plus 8
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrspE]
    show ((afterErr 10505).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (by rw [hreg]; rfl)]
    exact BitVec.sub_add_cancel _ _
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · rw [hreg'] at hb
      have hq0 : q.1 = 0 := by
        simp only [exitErr, Cells.mkCut, dirtyRs, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hq0] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
      exact .inl ⟨q, hq, h1, h2⟩
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end

#guard_axioms zero_call
#guard_axioms zero_exit

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero
