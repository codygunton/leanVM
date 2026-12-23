module

public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Step
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
import ProverAsm.Heavy

/-!
# An opcode handler's error call (x86-64)

A handler's fault path from its entry `i` (`entry fb i ret`, `ErrCall/Cuts.lean`) to its error exit
`x`: `ExecError::new(192(%rsp), program, pc, o(%rsp))`, the fault's tag `t` at `o(%rsp)` at the
call, then the jump to the exit (or the exit right after the call, `ret = x`). The path runs over
the handler's context `z` at its entry (`zctx`: the runtime, tables, machine and `TABLE` of a step
there, `HFrame z`).

- `entry_at`: the path's entry is at `entry fb i ret`, from the program's and the pc's words;
- `err_call`: the call, to the cut after it (`afterErr ret`) with `PA z t`: the error stored,
  its fault's tag `t` copied;
- `err_exit`: from there to the exit (`ExitOk`), `ZOut fb z t`;
- `opErrOut_of_out`: the handler's `OpErrOut` at an exit after `ExecError::new`, from the state
  between its pieces, for any path's dirty bytes `Dy` (`DEREF`'s `a3` through `CellsKit`);
- `err_spec`: the handler's `OpErrOut` at the exit, from the state between its pieces (the
  handler's end so far for its writes `W`, which hold the path's dirty bytes; a step from the
  handler's entry) and the instance's walk (`CallOk`).

`ExecError::new` reads the program's sites and the strings (`ErrReads`), which the step keeps.
Instances: `Arith.Back.Zero` (`BackSolveThroughZero`, the tag stored by the walk), `Jump.Reads`
(a read's `NotInK`, the tag in the read's result).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ErrCall

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody RcIns rc_frame inLim_of
  frame_sub frame_byte out_window scratch_W sub8_add out_frame not_out known_of_wordAt
  toNat_ofNat_of_wordAt edgeOk2_lim)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff frame_range frame_in rowsArea_frame)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (climErr resErr regions_rs frameBytes ErrReads)

@[expose] public section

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

/-- The facts after `ExecError::new`: the ghosts, the direction flag, the exit's body with the
fault's tag `t`. -/
def PA [Kraken.Labels] (z : HCtx) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh z g ∧ d.df = false ∧ ErrBody z t d

/-- A byte of the cuts' dirty ranges (`dirtyE fb`, region 0 at `R - 8`), as a number. -/
def DirtyN (fb : Nat) (R p : BitVec 64) : Prop :=
  ∃ q ∈ dirtyE fb, R.toNat - 8 + q.2.1 ≤ p.toNat ∧ p.toNat < R.toNat - 8 + q.2.2

/-- **At the error exit**: RSP `R`, the direction flag clear, R15 kept, the exit's body with the
fault's tag `t`, memory changed since `z.m0` only in the dirty ranges, the callees' outer memory
and unmapped bytes. -/
structure ZOut [Kraken.Labels] (fb : Nat) (z : HCtx) (t : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = z.R
  df : d.df = false
  r15 : reg d .r15 = reg z.m0 .r15
  body : ErrBody z t d
  same : SameOutside z.m0.dmem d.dmem fun p ↦ DirtyN fb z.R p ∨ Out z p ∨ Unm z.m0 p

/-- **The instance's call leaf** `S` from `entry fb i ret`: the edge's check (its writes `limE fb`:
the return slot and the fault's bytes at `528(%rsp)`), the error at `192(%rsp)` (RDI), the fault at
`o(%rsp)` (RCX), the program in RSI. -/
structure CallOk (fb i ret o : Nat) (S : SState) : Prop where
  ok : callOk2 [] [] resErr (entry fb i ret) (afterErr fb ret) 1 S (limE fb) climErr [] = true
  lim : writesWithin S (limE fb) = true
  cov : ((entry fb i ret).dirty ++ limE fb ++ climErr).all
    (covered [] (exOf [] resErr) (entry fb i ret) (afterErr fb ret)) = true
  rsp : S.reg .rsp = some (.ptr 0 0)
  rdi : S.reg .rdi = some (.ptr 0 200)
  rcx : S.reg .rcx = some (.ptr 0 (o + 8))
  rsi : S.reg .rsi = some (.var 31)

/-- **The path from the call's return `ret` to the exit `x`**: the exit itself, or one walk to it
that writes nothing. -/
def ExitOk (fb ret x : Nat) : Prop :=
  ret = x ∨ ∃ jt cs S, run code jt [x] ret (afterErr fb ret).S = some [⟨cs, S, .at x⟩] ∧
    edgeOk2 [] (afterErr fb ret) (exitErr fb x) 1 S [] = true ∧
    (afterErr fb ret).dirty.all (covered [] [] (afterErr fb ret) (exitErr fb x)) = true ∧
    S.reg .rsp = some (.ptr 0 8)

end

public section

variable [Host] {k : Nat} {z : HCtx} {fb : Nat}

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
theorem wf_rs (H : HFrame z) {B : Cut2} (hrs : B.rs = CellsKit.rs) {g : Nat → BitVec 64}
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

/-- **The path's entry is at the cut `entry fb i ret`**: the program at `88(%rsp)`, the pc at
`12`. -/
theorem entry_at (H : HFrame z) (hdf : z.m0.df = false) {i ret : Nat}
    (hprog : WordAt z.m0.dmem (z.R + 88#64) 8 z.prog)
    (hpc : WordAt z.m0.dmem (z.R + 12#64) 4 z.pc) :
    At2 k z.m0 8 (Out z) NoH (entry fb i ret) (PZ z) (gZ z) ⟨z.m0, Host.addrOf (k + i)⟩ where
  pc := rfl
  fixed := gZ_fixed H
  wf := wf_rs H rfl (gZ_gh H) H.frame.mapped
  m := by
    have hg := gZ_gh H
    have hfx := gZ_fixed H
    have b0 : ((entry fb i ret).envAt k (gZ z) z.m0).base 0 = z.R - 8#64 := by
      rw [CellsKit.base_rs (k := k) rfl]; exact hg.base
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · simp only [entry, mkCut, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show rspOf z.m0 = ((entry fb i ret).envAt k (gZ z) z.m0).base 0 + BitVec.ofInt 64 8
        rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · exact (hfx.regs .r15).symm
    · simp only [entry, mkCut, List.mem_cons, List.not_mem_nil, or_false] at hw
      change z.m0.dmem.get? (((entry fb i ret).envAt k (gZ z) z.m0).base w.r +
          BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval ((entry fb i ret).envAt k (gZ z) z.m0)) j)
      rcases hw with rfl | rfl <;> dsimp only at hj ⊢ <;> rw [b0]
      · exact known_of_wordAt (FrameAddress.frameW hprog)
          (by show (gZ z 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt hprog le_rfl)
          j hj
      · exact known_of_wordAt (FrameAddress.frameW hpc)
          (by show (gZ z 32).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt hpc (by decide))
          j hj
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry fb i ret) rfl (g := gZ z) (d := z.m0)
    rw [(gZ_gh H).base] at hreg
    have hr' : ((entry fb i ret).envAt k (gZ z) z.m0).regions[r]? = some (b, n) := hr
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

/-- **The call of `ExecError::new`** from the walk's call leaf, the fault's tag `t` at `o(%rsp)`
at the call: at the cut after it (`afterErr ret`) with `PA z t`, or a stop entry in the call. -/
theorem err_call (hE : ExecErrorNewSpec z.rt z.S) (H : HFrame z) (hrd : ErrReads z)
    (hfb : fb ≤ 32) {i ret o t : Nat} (ho1 : 192 + errBytes ≤ o) (ho2 : o + faultBytes ≤ 2800)
    (ht : t < 2 ^ 32) (ht5 : t ≠ 5)
    (hA : At2 k z.m0 8 (Out z) NoH (entry fb i ret) (PZ z) (gZ z) ⟨z.m0, Host.addrOf (k + i)⟩)
    {S : SState} (hok : CallOk fb i ret o S) {st1 : MachineState}
    (hm : Match ((entry fb i ret).envAt k (gZ z) z.m0) S st1.data)
    (hpc : Stop.Ok ((entry fb i ret).envAt k (gZ z) z.m0) k st1 (.call execErrorNewLabel ret))
    (htag : WordAt st1.data.dmem (z.R + BitVec.ofNat 64 o) 4 t) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k z.m0 8 (Out z) NoH (afterErr fb ret) (PA z t)
        (gC [] [] resErr ((entry fb i ret).envAt k (gZ z) z.m0) st2.data) st2 ∨ AtStop st2) st1 := by
  obtain ⟨hg, hdf⟩ := hA.p
  set env := (entry fb i ret).envAt k (gZ z) z.m0 with henv
  have hreg : env.regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [henv, regions_rs (k := k) rfl, hg.base]
  have hwf := hA.wf
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hb0 : env.base 0 = z.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr1 : rspOf st1.data = z.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hok.rsp]
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk01 : Kept z.m0.dmem st1.data.dmem := hm.kept_ro hwf
  -- The walk wrote only in the frame.
  have hw01 : SameOutside z.m0.dmem st1.data.dmem
      (InRange (frameReg z.R).1 (frameReg z.R).2) := fun p hp ↦
    (hm.sameOutside_within hwf hok.lim) p fun hq ↦ hp (inLim_frame H hreg (by simp [limE, frameBytes]; omega) hq)
  have hPc : SegCallPre z.rt z.S z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb st1.data :=
    SegOn.call H.on H.frame H.rsp H.align hr1 (hm.df.trans hdf) hk01 hw01
  have hrdi1 : reg st1.data .rdi = z.R + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hok.rdi]
    show env.base 0 + BitVec.ofInt 64 200 = _
    rw [hb0, show BitVec.ofInt 64 200 = BitVec.ofNat 64 200 from rfl, sub8_add _ 200 (by decide)]
  have hrcx1 : reg st1.data .rcx = z.R + BitVec.ofNat 64 o := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hok.rcx]
    show env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast, sub8_add _ (o + 8) (by omega), Nat.add_sub_cancel]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 z.prog := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hok.rsi]
    exact hg.prog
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
    fun hin j hj ↦ hk01 _ (frame_byte H (hin _ (inRange_off0 hj))).1
  have e2 : (z.R - 8#64 - BitVec.ofNat 64 z.S).toNat = z.R.toNat - 8 - z.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]; omega),
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  have key : ErrNewPre z.rt z.S z.σ st1.data := by
    unfold ErrNewPre
    rw [hrdi1, hrcx1, hrsi1]
    obtain ⟨hsa, hso, hec⟩ := hrd st1.data hr1 fun p hp ↦ hw01 p hp
    refine ⟨hPc.rt, hPc.df, hPc.align, ⟨hmapE inE, nwE, fun p ⟨r, hr, hin⟩ ho ↦ ?_,
      fun l hl j hj hin ↦ H.frame.got l hl j hj (inE _ hin), ?_⟩, hmapE inF,
      ⟨hfF.1, ?_, fun j hj ho ↦ (frame_byte H (inF _ (inRange_off0 hj))).2.1 ho⟩, ?_,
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
  refine Eventually.bind (hA.callS (Stp := AtStop) (B := afterErr fb ret) (σ := []) (res := [])
    (resM := resErr) (p := 1) (cp := []) (H' := NoH) (P' := PA z t)
    (Rc := RcIns env z) hm hpc (hE z.σ) key rfl hok.ok ?_) ?_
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
    -- The fault's tag, at the call, copied into the error.
    have hf' : ∀ j < 4, st2.data.dmem.get? (z.R + 192#64 + BitVec.ofNat 64 (24 + j)) =
        some (UInt8.ofNat (t / 256 ^ j)) := fun j hj ↦ by
      have := hf j (by simp only [faultBytes]; omega)
      rw [hrcx1] at this
      rw [this]
      exact ProverX64V3Clmul.Hints.get?_of_wordAt htag hj
    have htagW : ∀ {a : BitVec 64}, (∀ j < 4, a + BitVec.ofNat 64 j =
        z.R + 192#64 + BitVec.ofNat 64 (24 + j)) → WordAt st2.data.dmem a 4 t :=
      fun ha ↦ wordAt_of_digits (by simpa using ht) fun j hj ↦ by rw [ha j hj, hf' j hj]
    have H1 := hPc.held
    have hG : ∀ p, Foot z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb p →
        ¬ InRange (z.R + 192#64) errBytes p :=
      fun p hp hin ↦ foot_not_frame H1 H.frame hp (inE p hin)
    -- The error's blocks, handed out of the runtime's memory or unmapped memory.
    have hfresh : ∀ b ∈ eb, Handed (z.S + 8) z.σ σ' (fun _ ↦ False) z.m0 st2.data
        b.1 b.2 := by
      intro b hb
      obtain ⟨hmap, hnw, hall⟩ := hha b hb
      refine ⟨hmap, hnw, fun j hj ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hall j hj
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
    refine ⟨⟨rc_frame hA rfl (fun r b n hb j hj ↦ ?_) chg, fun a h ↦ h.out,
      fun r b n hb j hj ↦ RcIns.apart hb hj, hrt.1.2, fun r hr ↦ hrt.1.1 r hr⟩,
      (fun _ h ↦ by cases h), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (gC_gok [] [] resErr _ _) hok.cov (ha.elim id False.elim)),
      hgh, hdf2, σ', eb, ⟨hk01.trans hrt.1.2, hrt.2.1, hrt.2.2.1, fun p hp ↦ ?_,
        fun p ho ↦ ?_, hrt.2.2.2.2.2⟩, ?_, fun b ↦ ?_, hfresh, ?_, htagW ?_⟩
    · -- the frame, mapped at the entry
      rw [hreg] at hb
      have hr0 : r < 1 := (List.getElem?_eq_some_iff.mp hb).1
      obtain rfl : r = 0 := by omega
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped j hj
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
    · -- the error at `192(%rsp)`
      refine ⟨cap, ptr, t, 0, 0, hcapW, hlt, hptr, htagW fun j _ ↦ addr_add _ 24 j,
        fun h ↦ absurd h ht5, ?_⟩
      rcases heb with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [hc, ht5]
    · -- the tag at `216(%rsp)`
      intro j _
      rw [addr_add z.R 216 j, addr_add z.R 192 (24 + j), show 216 + j = 192 + (24 + j) by omega]
  · intro st2 h2
    exact .done _ h2

/-- **At the cut after `ExecError::new` at the exit** (`afterErr x` is `exitErr x`): `ZOut`, the
path's memory the cut's frame. -/
theorem zout_of_at (H : HFrame z) {x t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH (afterErr fb x) (fun g d ↦ Gh z g ∧ d.df = false ∧ ErrBody z t d)
      g st) : ZOut fb z t st.data := by
  obtain ⟨hg, hdf, hbody⟩ := hA.p
  have hreg : ((afterErr fb x).envAt k g st.data).regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  refine ⟨?_, hdf, (hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15), hbody,
    fun p hp ↦ hA.frame p fun h ↦ hp ?_⟩
  · -- RSP: region 0's base plus 8
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ rfl]
    show ((afterErr fb x).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (by rw [hreg]; rfl)]
    exact BitVec.sub_add_cancel _ _
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · rw [hreg] at hb
      have hq0 : q.1 = 0 := by
        simp only [afterErr, mkCut, dirtyE, List.mem_cons, List.not_mem_nil,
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

/-- **From the cut after `ExecError::new` to the error exit** `x`: `ZOut`. -/
theorem err_exit (hp : Placed code k) (H : HFrame z) {ret x t : Nat} (hX : ExitOk fb ret x)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH (afterErr fb ret) (PA z t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + x) ∧ ZOut fb z t st'.data) st := by
  rcases hX with rfl | ⟨jt, cs, S, hw, hok, hcov, hrspE⟩
  · exact .done _ ⟨hA.pc, zout_of_at H hA⟩
  obtain ⟨hg, hdf, hbody⟩ := hA.p
  refine hA.walk hp hw ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
    hm.sameOutside_within hA.wf (edgeOk2_lim hok) q fun ⟨_, hq, _⟩ ↦ by cases hq
  have hg' : Gh z (gOf [] ((afterErr fb ret).envAt k g st.data)) := hg
  have hB : At2 k z.m0 8 (Out z) NoH (exitErr fb x) (fun g d ↦ Gh z g ∧ d.df = false ∧ ErrBody z t d)
      (gOf [] ((afterErr fb ret).envAt k g st.data)) st' :=
    hA.next (B := exitErr fb x) (σ := []) (p := 1) hm hpc hok (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) hcov
        (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
      ⟨hg', hm.df.trans hdf, hbody.of_same hsame⟩
  exact .done _ ⟨hpc, zout_of_at (x := x) H hB⟩

end

public section

/-- **A fault already in the frame** at `o(%rsp)` (above the walk's own writes `limErr`), its
tag `t` at the path's entry: the tag at the call, for `err_spec`'s `htag`. -/
theorem tag_kept [Kraken.Labels] {fb i ret o : Nat} {S : SState} (hok : CallOk fb i ret o S)
    (ho : 528 + fb ≤ o) (ho2 : o + 4 ≤ 2800) {R : BitVec 64} (hR : 8 ≤ R.toNat)
    (htop : R.toNat + 2800 ≤ 2 ^ 64) {m : MachineData} {t : Nat}
    (hw : WordAt m.dmem (R + BitVec.ofNat 64 o) 4 t) :
    ∀ (env : Env) (d : MachineData), env.regions = [(R - 8#64, frameBytes + 8)] →
      env.mem0 = m.dmem → env.WFRo → Match env S d → WordAt d.dmem (R + BitVec.ofNat 64 o) 4 t := by
  intro env d hreg hmem hwf hm
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR
  refine hw.of_agree fun j hj ↦ ?_
  rw [← hmem]
  refine (hm.sameOutside_within hwf hok.lim) _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  have ep : (R + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = R.toNat + o + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show R.toNat + o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show R.toNat + o + j < 2 ^ 64 by omega)]
  rw [ep] at h1 h2
  simp only [limE, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rw [hreg] at hb <;>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> rw [e8] at h1 h2 <;> dsimp only at h1 h2 <;> omega

end

/-! ## The handler's error exit -/

public section

variable [Host] {k : Nat} {c : OpCtx} {fb : Nat}

omit [Host] in
/-- **A dirty byte of the path**, as a number: in the frame's first 568 bytes. -/
theorem dirty_lt (hfb : fb ≤ 32) {R p : BitVec 64} (hp : DirtyN fb R p) :
    R.toNat - 8 ≤ p.toNat ∧ p.toNat < R.toNat - 8 + 568 := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  simp only [dirtyE, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega

/-- **The handler's `OpErrOut` at an error exit** `x`, from the state `m` between its pieces (the
handler's end so far for its writes `W`; the machine `s` stepped from the handler's entry, its rows
in place and apart, on its segment): at `d` after `ExecError::new` (`ErrBody` at the context
`zctx` of `m`), RSP `R`, R15 `m`'s, memory changed since `m` only in `Dy` (frame bytes below
`R - 8 + 568`, all `W`'s), the callees' outer memory and unmapped bytes. -/
theorem opErrOut_of_out (H : OpPre c) {W Dy : BitVec 64 → Prop} (hdW : ∀ p, Dy p → W p)
    (hDy : ∀ p, Dy p → c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 568)
    {s : SegMem GPow} {m : MachineData}
    (hO : OpEnd c W m) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m) (hra : RowsAt σ1 m.dmem c.R s.seg c.rs)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hFr : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) (hro : RowsOff c h1 s tb1)
    (hent : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks)
    (hown : s.seg.own = c.s.seg.own) {t x : Nat} {d : MachineData} (hrsp : rspOf d = c.R)
    (hdf : d.df = false) (hr15 : reg d .r15 = reg m .r15)
    (hbody : ErrBody (zctx c σ1 h1 s tb1 m) t d)
    (hsame : SameOutside m.dmem d.dmem
      fun p ↦ Dy p ∨ Out (zctx c σ1 h1 s tb1 m) p ∨ Unm m p)
    (hR : ErrExitRegs c x d) : OpErrOut c W t x d := by
  set z := zctx c σ1 h1 s tb1 m with hz
  have HZ : HFrame z := ⟨hO.rsp, hOn, H.align, hFr, hlk⟩
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  obtain ⟨σ2, eb, hfr, hH, hls, hfresh, hst⟩ := hbody
  have hpos := ErrAt.pos hst.1
  have hlv : ∀ z ∈ h1.blocks ++ rowBlocks c.rs ++ tableNew c.tb tb1, z ∈ σ1.live := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact (hOn.held.live z hz).1
      · exact (hra.live z hz).1
    · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
      exact SegHeld.table_live (hx ▸ hOn.held) hzx
  have hnot := fresh_not_mem hOn.rt.2.2.1 hlv hpos fun b hb p hp ↦ (hfresh b hb).fresh hp
  -- A frame byte the path did not dirty: as at `m`.
  have frameByte : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ Dy p →
      d.dmem.get? p = m.dmem.get? p := fun p hpF hnd ↦ by
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hpF
    refine hsame p fun h ↦ ?_
    rcases h with h | h | h
    · exact hnd h
    · exact out_frame HZ _ hi (by
        rw [show z.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p from hpe]; exact h)
    · have hmF := hFr.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hmF
      exact not_isNone_of_isSome hmF h
  -- A row block: none of the bytes the path changed.
  have rowByte : ∀ b ∈ rowBlocks c.rs, ∀ p, InRange b.1 b.2 p →
      d.dmem.get? p = m.dmem.get? p := fun b hb p hpb ↦ by
    obtain ⟨hσ, hmap, hnw⟩ := hra.live b hb
    have hpe : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := base_off _ _
    have hi : (p - b.1).toNat < b.2 := hpb
    refine hsame p fun h ↦ ?_
    rcases h with h | h | h
    · have hd := hDy p h
      have hpF : InRange (frameReg c.R).1 (frameReg c.R).2 p := by
        have hnw' : NoWrap (c.R - 8#64) frameRegBytes := hFr.noWrap
        show InRange (c.R - 8#64) frameRegBytes p
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e8]
        unfold frameRegBytes
        omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw hFr.noWrap
        (hra.frame b hb) hpb hpF
    · refine not_out HZ hnw (fun j hj ho ↦ not_own_of_live hOn.rt.2.2.1 hσ
          (inRange_off0 hj) ho)
        (by
          have := hro.stack b hb
          show Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S
          unfold Apart at *; omega)
        (fun r hr ↦ hro.seg b hb r (by
          have hr' : r ∈ pageRegs c.pg c.n ++ h1.blocks := hr
          rcases List.mem_append.1 hr' with h | h <;> simp [segRegions, h]))
        (fun r hr ↦ by rw [List.mem_singleton.1 hr]; exact hro.table b hb) _ hi
        (by rw [show b.1 + BitVec.ofNat 64 (p - b.1).toNat = p from hpe]; exact h)
    · have := hmap _ hi
      rw [hpe] at this
      exact not_isNone_of_isSome this h
  -- A row block is no table's.
  have notTab : ∀ {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr},
      RowsOff c h' s' tb' → ∀ b ∈ rowBlocks c.rs, b ∉ h'.blocks := fun ho b hb hbh ↦ by
    have := apart_self_pos (ho.seg b hb b (mem_segRegions hbh))
    have := rowBlocks_pos hb
    omega
  have hrows : RowsAt σ2 d.dmem c.R s.seg c.rs :=
    hra.agree (fun p hp ↦ hp.elim (fun ha ↦ frameByte p (rowsArea_frame ha) fun hd ↦ by
        have := hDy _ hd
        have := frame_in H.toHFrame (o := 1152) (k := 304) (by decide) (by decide)
          (rowsArea_wide ha)
        omega) fun ⟨b, hb, hpb⟩ ↦ rowByte b hb p hpb)
      fun b hb ↦ (hls b).2 (.inl ⟨(hra.live b hb).1, notTab hro b hb⟩)
  have hfr' : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
      (fun p ↦ SegW c.sa h1 s.seg c.pg c.n p ∨ TableMem tb1 p ∨ c.W p) (InRegions h1.blocks)
      m d :=
    ProverX64V3Clmul.KeccakGkr.Frame.mono hfr (fun p hp ↦ by
      rcases hp with hp | hp | hp | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · refine .inr (.inr (.inl ?_))
        have e : rspOf m = rspOf c.m0 := hO.rsp.trans hent.1.symm
        have hp' : InRange (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) p := hp
        rw [e] at hp'
        exact hp'
      · exact .inr (.inr (.inr hp))) fun _ h ↦ h
  have hstep := opStep_of_err hent.2.1 hent.2.2 hs0 hown (by rw [hO.rsp, hent.1]) hfr'
    hH hls (fun b hb ↦ .inr ((hfresh b hb).mono_gift fun _ h ↦ h.elim)) (rb := rowBlocks c.rs)
    (fun b hb ↦ ⟨(H.rows.live b hb).1, notTab ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩
      b hb, rowBlocks_pos hb⟩) fun b hb z hz ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hz with hz | hz
        · exact hro.seg b hb z (mem_segRegions hz)
        · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
          exact (hro.table b hb).2 x hx z hzx
      · exact hOn.held.apart_fresh hOn.rt.2.2.1 (o := []) (fun _ h ↦ by cases h) hz
          (fun _ h ↦ by cases h) (hfresh b hb).2.1 (hpos b hb)
          fun p hp ↦ ((hfresh b hb).fresh hp).elim .inl (.inr ∘ .inl)
  exact {
    rsp := hrsp
    df := hdf
    r15 := hr15.trans hO.r15
    keep := fun p hpF hfw ↦ (frameByte p hpF fun hd ↦ hfw (hdW p hd)).trans
      (hO.keep p hpF hfw)
    err := ⟨σ2, h1, s, tb1, c.rs, eb, hstep, hrows, hst.1, hst.2, hnot⟩
    regs := hR }

/-- **The handler's fault path to its error exit** `x`: from the state `m` between the handler's
pieces (the handler's end so far for its writes `W`, which hold the path's dirty bytes; the
machine `s` stepped from the handler's entry, its rows in place and apart, on its segment; the
program and the pc in the frame) at the path's entry `i`, the instance's call leaf (`CallOk`)
with the fault's tag `t` at `o(%rsp)` at the call (`htag`, from the leaf's state), its exit
(`ExitOk`): the exit with `OpErrOut`, or a stop entry. -/
theorem err_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (H : OpPre c)
    (hfb : fb ≤ 32)
    {W : BitVec 64 → Prop} (hdW : ∀ p, DirtyN fb c.R p → W p) {s : SegMem GPow} {m : MachineData}
    (hO : OpEnd c W m) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m) (hra : RowsAt σ1 m.dmem c.R s.seg c.rs)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hFr : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) (hro : RowsOff c h1 s tb1)
    (hent : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks)
    (hown : s.seg.own = c.s.seg.own)
    (hprog : WordAt m.dmem (c.R + 88#64) 8 c.prog) (hpc : WordAt m.dmem (c.R + 12#64) 4 c.pc)
    {i ret x o t : Nat} (ho1 : 192 + errBytes ≤ o) (ho2 : o + faultBytes ≤ 2800)
    (ht : t < 2 ^ 32) (ht5 : t ≠ 5) {jt : List (Nat × Nat)} {cs : List (SBool × Bool)}
    {S : SState}
    (hw : run code jt [] (entry fb i ret).i (entry fb i ret).S =
      some [⟨cs, S, .call execErrorNewLabel ret⟩])
    (hok : CallOk fb i ret o S)
    (htag : ∀ (env : Env) (d : MachineData), env.regions = [(c.R - 8#64, frameBytes + 8)] →
      env.mem0 = m.dmem → env.WFRo → Match env S d →
      WordAt d.dmem (c.R + BitVec.ofNat 64 o) 4 t)
    (hX : ExitOk fb ret x) (hR : ∀ d, ErrExitRegs c x d) :
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = Host.addrOf (k + x) ∧ OpErrOut c W t x st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  set z := zctx c σ1 h1 s tb1 m with hz
  have HZ : HFrame z := ⟨hO.rsp, hOn, H.align, hFr, hlk⟩
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hA := entry_at (k := k) (fb := fb) (i := i) (ret := ret) HZ hO.df hprog hpc
  refine hA.walk hp hw ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  have htag1 := htag _ st1.data (by rw [regions_rs (k := k) rfl, (gZ_gh HZ).base]; rfl) rfl hA.wf hm
  refine (err_call (z := z) hE HZ
    (fun m' hr hd ↦ ⟨(H.toHCore.sitesOff_step hs0 hr hd).1, (H.toHCore.sitesOff_step hs0 hr hd).2,
      H.toHCore.errConstsAt_step hs0 hr hd⟩) hfb ho1 ho2 ht ht5 hA hok hm hpc1 htag1).bind
    fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hs
  · refine (err_exit (z := z) hp HZ hX hA2).mono fun st3 ⟨hpc3, hO3⟩ ↦ .inl ⟨hpc3,
      opErrOut_of_out H hdW (fun p h ↦ dirty_lt hfb h) hO hs0 hra hOn hFr hlk hro hent hown hO3.rsp
        hO3.df hO3.r15 hO3.body hO3.same (hR _)⟩
  · exact .done _ (.inr hs)

end

#guard_axioms err_call
#guard_axioms err_exit
#guard_axioms opErrOut_of_out
#guard_axioms err_spec
#guard_axioms tag_kept

end ProverX64V3Clmul.Execute.SegWalk.ErrCall
