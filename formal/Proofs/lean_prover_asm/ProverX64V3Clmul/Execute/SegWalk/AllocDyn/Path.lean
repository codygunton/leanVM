module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Obs
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.GLog.AllocDyn.Spec
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Env
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Model
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Path
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Lift
public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Ok
public import ProverAsm.Runtime.LibcWitness.Pool
import ProverX64V3Clmul.Execute.SegWalk.ModelUses
import Mathlib.Tactic.IntervalCases
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `AllocDyn` handler (x86-64): `g_log_below` and the allocation path

From `g_log_below`'s copy (`glog`, 3305) on the machine the observe stepped to, `GLog.allocDyn`'s
contract (at the context `c.at …`): the logarithm `e` at the join 4242, the allocation path there
(`Alloc.path_spec`, its context after the copy); its miss at 4225, `ExecError::new` of
`NotAGPower` and the error exit 9896. Each end is lifted to the handler's context
(`HandlerNext.of_step`, `ErrOut.of_step`).

- `DW`, `dirty_dw`, `end_dw`: the frame bytes the cuts' dirty ranges hold, and the frame kept
  outside them;
- `dw_off`, `slot_off`, `word_keep`, `locals_keep`, `locals2_keep`: a frame word kept;
- `miss_at`: the miss cut at a context's machine; `err3_at`: `NotAGPower` to 9896;
- `after_copy`: the handler's step, core and frame after the copy;
- `glog_run`: from `glog` to the handler's end (`GLog.AllocDyn.spec`, `Alloc.path_spec`);
  `dyn_spec`: `AllocDyn`'s contract.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocDyn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt toNat_ofNat_lt known_of_wordAt
  toNat_ofNat_of_wordAt out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP gE regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OD)
open ProverX64V3Clmul.Execute.SegWalk.AllocKit (Pre DynAt fw kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (K)

@[expose] public section

/-- **The frame bytes the cuts' dirty ranges hold** (`dirtyRs`'s region 0): the return slot,
`ptr` at `48`, the errors at `192`, `528`, `848`, the fault at `1536`. -/
def DW (c : HCtx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) 8 p ∨ InRange (c.R + 48#64) 4 p ∨ InRange (c.R + 192#64) 104 p ∨
    InRange (c.R + 528#64) 104 p ∨ InRange (c.R + 848#64) 104 p ∨ InRange (c.R + 1536#64) 48 p

end

public section

variable [Host] {ρ : RunCfg} {c : HCtx}

theorem r8 (H : HFrame c) : 8 ≤ c.R.toNat := by
  have := H.on.rt.1.1
  rw [H.rsp] at this
  omega

/-- **A frame byte `j` past RSP**, as a number. -/
theorem toNat_off (H : HFrame c) {j : Nat} (hj : j < 2800) :
    (c.R + BitVec.ofNat 64 j).toNat = c.R.toNat + j := by
  have h8 := r8 H
  obtain ⟨-, e, -⟩ := FrameAddress.frame_sub H (j := j + 8) (n := 1) (by omega)
    (by simp only [frameRegBytes]; omega) (by omega)
  rw [Nat.add_sub_cancel] at e
  omega

/-- **`n` frame bytes from `a` past RSP**, as numbers. -/
theorem frame_in (H : HFrame c) {a n : Nat} (ha : a + n ≤ 2800) (hn : 0 < n) {p : BitVec 64} :
    InRange (c.R + BitVec.ofNat 64 a) n p ↔
      c.R.toNat + a ≤ p.toNat ∧ p.toNat < c.R.toNat + a + n := by
  have h8 := r8 H
  obtain ⟨hnw, e, -⟩ := FrameAddress.frame_sub H (j := a + 8) (n := n) (by omega)
    (by simp only [frameRegBytes]; omega) hn
  rw [Nat.add_sub_cancel] at hnw e
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e]
  constructor <;> intro h <;> omega

/-- A frame byte past RSP is no byte of the return slot. -/
theorem slot_off (H : HFrame c) {j : Nat} (hj : j < 2800) :
    ¬ InRange (c.R - 8#64) 8 (c.R + BitVec.ofNat 64 j) := by
  have h8 := r8 H
  have hF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hnw : NoWrap (c.R - 8#64) 8 := by unfold NoWrap at hF ⊢; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8, toNat_off H hj]
  omega

/-- A frame byte past RSP is a frame byte. -/
theorem frame_off (H : HFrame c) {j : Nat} (hj : j < 2800) :
    InRange (frameReg c.R).1 (frameReg c.R).2 (c.R + BitVec.ofNat 64 j) :=
  FrameAddress.frame_of H (by rw [toNat_off H hj]; omega)
    (by rw [toNat_off H hj]; simp only [frameRegBytes]; omega) (r8 H)

/-- **A dirty frame byte `j` past RSP** lies in one of `DW`'s ranges past RSP. -/
theorem dw_off (H : HFrame c) {j : Nat} (hj : j < 2800) (h : DW c (c.R + BitVec.ofNat 64 j)) :
    (48 ≤ j ∧ j < 52) ∨ (192 ≤ j ∧ j < 296) ∨ (528 ≤ j ∧ j < 632) ∨ (848 ≤ j ∧ j < 952) ∨
      (1536 ≤ j ∧ j < 1584) := by
  have e := toNat_off H hj
  rcases h with h | h | h | h | h | h
  · exact absurd h (slot_off H hj)
  · rw [frame_in H (a := 48) (n := 4) (by decide) (by decide), e] at h; omega
  · rw [frame_in H (a := 192) (n := 104) (by decide) (by decide), e] at h; omega
  · rw [frame_in H (a := 528) (n := 104) (by decide) (by decide), e] at h; omega
  · rw [frame_in H (a := 848) (n := 104) (by decide) (by decide), e] at h; omega
  · rw [frame_in H (a := 1536) (n := 48) (by decide) (by decide), e] at h; omega

/-- **`DW` is what the handlers write** (`AllocKit.fw`). -/
theorem dw_fw (H : HFrame c) {p : BitVec 64} (h : DW c p) : fw c p := by
  rcases h with h | h | h | h | h | h
  · exact .inl (.inl h)
  · refine .inl (.inr (.inl ?_))
    rw [frame_in H (a := 48) (n := 4) (by decide) (by decide)] at h
    exact (frame_in H (a := 24) (n := 28) (by decide) (by decide)).2 (by omega)
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- **A frame word kept** where memory is kept on the frame outside `B`, none of its bytes in
`B`. -/
theorem word_keep (H : HFrame c) {d d' : DataMem} {B : BitVec 64 → Prop}
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ B p → d'.get? p = d.get? p)
    {o n v : Nat} (hon : o + n ≤ 2800)
    (hB : ∀ j, o ≤ j → j < o + n → ¬ B (c.R + BitVec.ofNat 64 j))
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk _ (frame_off H (by omega)) (hB _ (by omega) (by omega))

/-- **The loop's locals kept.** -/
theorem locals_keep (H : HFrame c) {d d' : DataMem} {B : BitVec 64 → Prop}
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ B p → d'.get? p = d.get? p)
    (hB : ∀ j, (j < 8 ∨ (64 ≤ j ∧ j < 72) ∨ (96 ≤ j ∧ j < 112) ∨ (128 ≤ j ∧ j < 140) ∨
      (496 ≤ j ∧ j < 504)) → ¬ B (c.R + BitVec.ofNat 64 j))
    (hl : HintLocals d c.R c.sa c.fp c.prog c.pc) : HintLocals d' c.R c.sa c.fp c.prog c.pc where
  seg := by
    have e : c.R + BitVec.ofNat 64 0 = c.R := BitVec.add_zero _
    have := word_keep H hk (o := 0) (n := 8) (by decide) (fun j _ h2 ↦ hB j (by omega))
      (by rw [e]; exact hl.seg)
    rwa [e] at this
  fpW := word_keep H hk (o := 64) (n := 8) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.fpW
  fpLt := hl.fpLt
  c27 := ⟨word_keep H hk (o := 96) (n := 8) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.c27.1,
    word_keep H hk (o := 104) (n := 8) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.c27.2⟩
  progW := word_keep H hk (o := 128) (n := 8) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.progW
  pcW := word_keep H hk (o := 136) (n := 4) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.pcW
  cache := word_keep H hk (o := 496) (n := 8) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.cache

/-- **The other copies of the program and the pc kept.** -/
theorem locals2_keep (H : HFrame c) {d d' : DataMem} {B : BitVec 64 → Prop}
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ B p → d'.get? p = d.get? p)
    (hB : ∀ j, ((12 ≤ j ∧ j < 16) ∨ (88 ≤ j ∧ j < 96)) → ¬ B (c.R + BitVec.ofNat 64 j))
    (hl : HintLocals2 d c.R c.prog c.pc) : HintLocals2 d' c.R c.prog c.pc :=
  ⟨word_keep H hk (o := 88) (n := 8) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.progW,
    word_keep H hk (o := 12) (n := 4) (by decide) (fun j h1 h2 ↦ hB j (by omega)) hl.pcW⟩

theorem dw_none (H : HFrame c) {j : Nat} (hj : j < 2800)
    (hn : ¬ ((48 ≤ j ∧ j < 52) ∨ (192 ≤ j ∧ j < 296) ∨ (528 ≤ j ∧ j < 632) ∨
      (848 ≤ j ∧ j < 952) ∨ (1536 ≤ j ∧ j < 1584))) : ¬ DW c (c.R + BitVec.ofNat 64 j) :=
  fun h ↦ hn (dw_off H hj h)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c z : HCtx} {ptr size nf : Nat}

/-- **A dirty frame byte of a cut over `rs` with the dirty ranges `dirtyRs`** is one of `DW`. -/
theorem dirty_dw (H : HFrame c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    {g : Nat → BitVec 64} (hg : QE c g) {d : MachineData}
    {p : BitVec 64} (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : DW c p := by
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [regions_rs (k := k) (B := B) (rest := []) (by rw [hrs]; rfl), hg.1, hg.2] at hb
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 2808 :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  have hin : ∀ j n, 8 ≤ j → j + n ≤ 2808 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [FrameAddress.sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  simp only [dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact .inr (.inl (hin 56 4 (by decide) (by decide) h1 (by omega)))
  · exact .inr (.inr (.inl (hin 200 104 (by decide) (by decide) h1 (by omega))))
  · exact .inr (.inr (.inr (.inl (hin 536 104 (by decide) (by decide) h1 (by omega)))))
  · exact .inr (.inr (.inr (.inr (.inl (hin 856 104 (by decide) (by decide) h1 (by omega))))))
  · exact .inr (.inr (.inr (.inr (.inr (hin 1544 48 (by decide) (by decide) h1 (by omega))))))
  · have hpS : InRange c.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact absurd hpS (fun hpS ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (H.frame.seg _ List.mem_cons_self) hp hpS)

/-- **At a cut over `rs` with the dirty ranges `dirtyRs`**: the frame kept outside `DW`, R15 kept,
RSP `R`. -/
theorem end_dw (H : HFrame c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (hg : QE c g)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (h15 : B.S.reg .r15 = some (.var 15))
    (hdf : st.data.df = false) : HandlerEnd c (DW c) [.r15] st.data :=
  exit_endG (fw := DW c) (kept := [.r15]) H hA
    (by rw [regions_rs (k := k) (B := B) (rest := []) (by rw [hrs]; rfl), hg.1]; rfl) hrsp
    (fun r hr ↦ by simp only [List.mem_singleton] at hr; subst hr; exact h15) hdf
    fun p hp hpf ↦ dirty_dw H hrs hd hg hp hpf

/-! ## The miss: `NotAGPower` -/

/-- **A cut over the frame and the segment at a context's machine** (`ObsKit`'s ghosts at `z`):
RSP the frame, R15 kept, the frame's words (`frameWords`) from the loop's locals and the other
copies of the program and the pc; nothing else stated. -/
theorem rs_at (H : HFrame z)
    (L : HintLocals z.m0.dmem z.R z.sa z.fp z.prog z.pc)
    (L2 : HintLocals2 z.m0.dmem z.R z.prog z.pc) {B : Cut2} (hrs : B.rs = rs)
    (hregs : B.regs = [(.rsp, .ptr 0 8), (.r15, .var 15)]) (hwords : B.words = frameWords)
    (hal : B.aliases = []) (hlab : B.labels = []) (hvr : B.vregs = []) (hbd : B.bounds = [])
    (hborn : B.born = []) :
    At2 k z.m0 8 (Out z) NoH B (fun g _ ↦ QE z g) (gE (X z ptr size))
      ⟨z.m0, Host.addrOf (k + B.i)⟩ := by
  have hg : Gh (X z ptr size) (gE (X z ptr size)) := PutKit.gE_gh H ObsKit.X_exOk
  have ho := ObsKit.ogh hg
  have hreg := regions_rs (k := k) (B := B) (rest := []) (by rw [hrs]; rfl) (g := gE (X z ptr size))
    (d := z.m0)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_nil] at hreg
  obtain ⟨b0, b1⟩ := PutKit.base_rs (k := k) (B := B) (rest := []) (by rw [hrs]; rfl)
    (g := gE (X z ptr size)) (d := z.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  have A01 := H.frame.seg (z.sa, segBytes) List.mem_cons_self
  exact
  { pc := rfl
    fixed := PutKit.gE_fixed (X := X z ptr size)
    wf := by
      refine Env.wf_of_ro (by
        rw [hreg]
        exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩,
          ⟨H.on.held.mapped (z.sa, segBytes) List.mem_cons_self,
            H.on.held.disj.1 (z.sa, segBytes) List.mem_cons_self⟩, trivial⟩) ?_
      intro r r' b b' m m' _ hne h1 h2
      rw [hreg] at h1 h2
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
      interval_cases r <;> interval_cases r' <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
      all_goals first | exact absurd rfl hne | exact A01 | exact A01.symm
    m := by
      refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
        (fun p hp ↦ by rw [hlab] at hp; cases hp) (fun p hp ↦ by rw [hal] at hp; cases hp)
        (fun p hp ↦ by rw [hvr] at hp; cases hp) (fun p hp ↦ by rw [hbd] at hp; cases hp)
      · simp only [hregs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · show rspOf z.m0 = (B.envAt k _ z.m0).base 0 + BitVec.ofInt 64 8
          rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
        · exact ((PutKit.gE_fixed (X := X z ptr size)).regs .r15).symm
      · simp only [hwords, frameWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        change z.m0.dmem.get? ((B.envAt k _ z.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (Sym.byteOf (w.v.eval (B.envAt k _ z.m0)) i)
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
        · refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
          show ((B.envAt k _ z.m0).base 1 + BitVec.ofInt 64 0).toNat = _
          rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rfl
        · exact known_of_wordAt (FrameAddress.frameW L.fpW)
            (by show (gE _ 55).toNat = _; rw [ho.fp]
                exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
        · exact known_of_wordAt (FrameAddress.frameW L.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
        · exact known_of_wordAt (FrameAddress.frameW L.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
        · exact known_of_wordAt (FrameAddress.frameW L2.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L2.progW le_rfl) i hi
        · exact known_of_wordAt (FrameAddress.frameW L2.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L2.pcW (by decide)) i hi
    kept := fun _ h ↦ h
    frame := fun _ _ ↦ rfl
    outer := fun r b n hr _ ↦ by
      have hr' : (B.envAt k (gE (X z ptr size)) z.m0).regions[r]? = some (b, n) := hr
      rw [hreg] at hr'
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
      interval_cases r <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
      · exact out_frame H
      · exact out_seg H
    born := fun r hr ↦ by rw [hborn] at hr; cases hr
    p := ⟨hg.base, hg.sa⟩ }

/-- **The miss cut at a context's machine** (`rs_at`). -/
theorem miss_at (H : HFrame z)
    (L : HintLocals z.m0.dmem z.R z.sa z.fp z.prog z.pc)
    (L2 : HintLocals2 z.m0.dmem z.R z.prog z.pc) :
    At2 k z.m0 8 (Out z) NoH miss (fun g _ ↦ QE z g) (gE (X z ptr size))
      ⟨z.m0, Host.addrOf (k + 4225)⟩ :=
  rs_at H L L2 rfl rfl rfl rfl rfl rfl rfl rfl

/-- **No logarithm below `MAX_CELLS`**: from the miss (4225) at a context `z` (its piece's core,
the other copies of the program and the pc), `ExecError::new` of `NotAGPower`, then the error exit
9896, or a stop entry. -/
theorem err3_at (hp : On ρ k z) (hE : ExecErrorNewE ρ z.rt z.S) (H : PieceCore z)
    (L2 : HintLocals2 z.m0.dmem z.R z.prog z.pc) :
    Eventually ρ.tr (fun st ↦
      (st.pc = Host.addrOf (k + 9896) ∧ ∃ tag, ErrOut z (fw z) kept z.s (AllocKit.ErrRes z 9896 tag)
        st.data) ∨ ρ.Stp st) ⟨z.m0, Host.addrOf (k + 4225)⟩ := by
  have hA := miss_at (k := k) (ptr := 0) (size := 0) H.toHFrame H.locals L2
  have hg : Gh (X z 0 0) (gE (X z 0 0)) := PutKit.gE_gh H.toHFrame ObsKit.X_exOk
  have ho := ObsKit.ogh hg
  have h0 : (miss.envAt k (gE (X z 0 0)) z.m0).regions[0]? = some (z.R - 8#64, 2808) := by
    rw [regions_rs (k := k) (B := miss) (rest := []) rfl, hg.base]; rfl
  obtain ⟨σ0, h0', tb0, hs0, -⟩ :=
    stepped_W H.toHFrame (PutKit.stepped_refl (X := X z 0 0) (fr := fr) H.toHFrame)
  obtain ⟨-, -, htag, -, -, hrsi⟩ := ok_errTags
  obtain ⟨-, -, -, hrsp, hrdi, hrcx⟩ := ok_missErr
  refine hp.walk hA (On.fs hp rfl hA.p.1 hA.p.2 _) wMiss ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine (err_callAt (eo := 848) (fo := 1536) (gc := 62) (gp := 63) (tag := 3) (Q := QE z)
    (A := miss) (B := afterErr3) hp.ok hp.full hp.hin hE H (by decide) (by decide) (.inl (by decide)) hA rfl h0
    (rs_mapped H.toHFrame (B := miss) rfl hg.base hg.sa) hs0 rfl H.rsp H.on.df hm hpc rfl
    ok_missErr.1 ok_missErr.2.1 (lim_frame H.toHFrame h0 (by decide)) ok_missErr.2.2.1 hrsp
    (by rw [hrdi]; rfl) (by rw [hrcx]; rfl) ((hm.regs .rsi _ hrsi).trans ho.prog)
    (fun i hi ↦ htag i hi) rfl (by decide) (by decide) (by decide) rfl
    (fun _ q hq ↦ by cases hq)
    (fun d ↦ ⟨(gC_other (by decide) (by decide)).trans hg.base,
      (gC_other (by decide) (by decide)).trans hg.sa⟩)).bindR fun st2 h2 ↦ ?_
  rcases h2 with hA2 | h2
  · have h62 : gC [] [] (errResAt 848 62 63) (miss.envAt k (gE (X z 0 0)) z.m0) st2.data 62 =
        word st2.data.dmem (z.R - 8#64 + BitVec.ofNat 64 (848 + 8)) := by
      rw [gC_cap, Env.base_eq h0]
    refine hp.walk hA2 (obs_cut hp hA2.p) wAfterErr3 ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    swap
    · have h : (!(SBool.cmp .eq .W64 (.load 0 856 8) (.lit 18446744073709551615)).eval
          (afterErr3.envAt k (gC [] [] (errResAt 848 62 63) (miss.envAt k (gE (X z 0 0)) z.m0)
            st2.data) st2.data)) = false := hl.2.1.1
      exact (niche_of rfl (fun _ h ↦ h) hA2 (by decide) h62 (by simpa using h)).elim
    obtain ⟨hm', -, hpc'⟩ := hl
    exact .done _ (.inl ⟨hpc', 3, exit_of H.toHFrame rfl (fun _ h ↦ h) hA2 (by decide) hm' hpc'
      ok_err3Exit.1 ok_err3Exit.2 (.inr ⟨rfl, rfl⟩) (n := 4) (by decide)
      ok_err3Leaf.1 ok_err3Leaf.2⟩)
  · exact .done _ (.inr h2)

end

/-! ## `g_log_below` and the path -/

section

variable {c : HCtx} {ptr size : Nat}

/-- A context at a later machine holds that machine. -/
private theorem at_s {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    {m : MachineData} : (c.at σ' h' s' tb' m).s = s' := rfl

private theorem maxCells_eq : maxCells = 268435456 := rfl

/-- The machine after `observe` of `AllocDyn`'s cell. -/
private theorem so_X : GetKit.so (X c ptr size) = AllocKit.obsS c.s (c.fp + size) := rfl

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c z : HCtx} {ptr size nf : Nat}

/-- **After the copy, at a context of the handler**: the handler's step to `d2` (from the
observe's `d`, then the copy's), the piece's core at `d2`, the handler's registers and frame. The
frame at `d` is the entry's outside `D` (`E1`), bytes the handlers write (`hD`) and none of the loop's
locals (`hDl`). -/
theorem after_copy (H : Pre c nf) {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
    {tb1 : Option GPowHdr} {d : MachineData}
    (hs1 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 d) (hown1 : s1.seg.own = c.s.seg.own) {D : BitVec 64 → Prop}
    (hD : ∀ p, D p → fw c p)
    (hDl : ∀ j, (j < 8 ∨ (12 ≤ j ∧ j < 16) ∨ (64 ≤ j ∧ j < 72) ∨ (88 ≤ j ∧ j < 112) ∨
      (128 ≤ j ∧ j < 140) ∨ (496 ≤ j ∧ j < 504)) → ¬ D (c.R + BitVec.ofNat 64 j))
    (E1 : HandlerEnd c D [.r15] d)
    {s2 : SegMem GPow} {d2 : MachineData}
    {cp : GLog.Copy} (hdst : ∀ z p, ¬ cp.dst.Bytes z p) (h15 : Reg64.r15 ∈ cp.kept)
    (hend : GLog.GLogEnd (c.at σ1 h1 s1 tb1 d) cp s2 d2)
    (hown2 : s2.seg.own = c.s.seg.own) :
    ∃ σ2 h2 tb2, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ2 h2 s2
        tb2 c.m0 d2 ∧ PieceCore (c.at σ2 h2 s2 tb2 d2) ∧ HintLocals2 d2.dmem c.R c.prog c.pc ∧
      rspOf d2 = c.R ∧ (∀ r ∈ kept, reg d2 r = reg c.m0 r) ∧
      (∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
        d2.dmem.get? p = c.m0.dmem.get? p) ∧
      (∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ (D p ∨ InRange (c.R - 8#64) 8 p) →
        d2.dmem.get? p = c.m0.dmem.get? p) := by
  have HF := H.toHFrame
  have hr1 : rspOf d = c.R := E1.rsp
  obtain ⟨σ2, h2, tb2, hs2⟩ := hend.step
  have hW2 : ∀ p, (scratchRet d (c.S + 8) p ∨ cp.dst.Bytes (c.at σ1 h1 s1 tb1 d) p) →
      c.W p := fun p hp ↦ hp.elim
    (fun h ↦ (congrFun (W_at (c := c) (σ1 := σ1) (h1 := h1) (s1 := s1) (tb1 := tb1) (m1 := d)
      (hr1.trans HF.rsp.symm)) p).mp (.inl h)) fun h ↦ absurd h (hdst _ p)
  have hs12 := SegStep.after HF hs1 hr1 hown1 hW2 hs2
  have hk2 : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p →
      ¬ (D p ∨ InRange (c.R - 8#64) 8 p) → d2.dmem.get? p = c.m0.dmem.get? p :=
    fun p hp hn ↦ (hend.keep p hp (fun h ↦ hn (.inr h)) (hdst _ p)).trans
      (E1.keep p hp fun h ↦ hn (.inl h))
  have hloc := locals_keep HF (B := fun p ↦ D p ∨ InRange (c.R - 8#64) 8 p) hk2
    (fun j hj h ↦ h.elim (hDl j (by omega)) (slot_off HF (by omega))) H.locals
  have L2 := locals2_keep HF (B := fun p ↦ D p ∨ InRange (c.R - 8#64) 8 p) hk2
    (fun j hj h ↦ h.elim (hDl j (by omega)) (slot_off HF (by omega))) H.locals2
  refine ⟨σ2, h2, tb2, hs12, PieceCore.at H.toPieceCore hs12 hend.rsp hend.df hown2 hloc, L2,
    hend.rsp, fun r hr ↦ ?_, fun p hp hn ↦ hk2 p hp fun h ↦ hn (h.elim (hD p)
      fun h ↦ .inl (.inl h)), hk2⟩
  simp only [kept, List.mem_singleton] at hr
  subst hr
  exact (hend.saved .r15 h15).trans (E1.saved .r15 List.mem_cons_self)

/-- **`DW`'s facts for `after_copy`**: bytes the handlers write, none of the loop's locals. -/
theorem dw_copy (H : HFrame c) : (∀ p, DW c p → fw c p) ∧
    ∀ j, (j < 8 ∨ (12 ≤ j ∧ j < 16) ∨ (64 ≤ j ∧ j < 72) ∨ (88 ≤ j ∧ j < 112) ∨
      (128 ≤ j ∧ j < 140) ∨ (496 ≤ j ∧ j < 504)) → ¬ DW c (c.R + BitVec.ofNat 64 j) :=
  ⟨fun _ h ↦ dw_fw H h, fun _ hj ↦ dw_none H (by omega) (by omega)⟩

/-- **From `g_log_below`'s copy** (`glog`, the observe done, the word in `K`): the logarithm `e`
below `MAX_CELLS`, the allocation path (`Alloc.path_spec`) to the next hint or its error exits;
no logarithm, `NotAGPower` to the error exit 9896; or a stop entry. -/
theorem glog_run (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (hF : FindE ρ c.rt c.S)
    (H : Pre c nf)
    (hh : DynAt c.m0.dmem c.q ptr size) (hlt : c.fp + size < maxCells)
    (hk1 : (AllocKit.obsW c.s (c.fp + size)).c1 = 0) (hk2 : (AllocKit.obsW c.s (c.fp + size)).c2 = 0)
    {st : MachineState} (hA : AtP k (X c ptr size) glog (OD (X c ptr size) fr) st) :
    Eventually ρ.tr
      (AllocKit.SpecQ ρ k AllocKit.dynExits c (AllocKit.dynE c.s c.fp nf ptr size)) st := by
  obtain ⟨g, hA⟩ := hA
  rcases st with ⟨d, pc⟩
  obtain rfl : pc = _ := hA.pc
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have ho := ObsKit.ogh hg
  have HF := H.toHFrame
  obtain ⟨σ1, h1, tb1, hs1, -⟩ := stepped_W HF hst
  have E1 := end_dw HF (B := glog) rfl rfl hA ⟨hg.base, hg.sa⟩ rfl rfl hdf
  have hr1 : rspOf d = c.R := E1.rsp
  have hsr1 : SegMem.SameRanges c.s (GetKit.so (X c ptr size)) := SegMem.observe_ranges _ _
  have hcs1 : CacheSound (GetKit.so (X c ptr size)) := hcs.core (SegMem.observe_core _ _)
  have hown1 := hsr1.1
  have hroom1 : Room ρ (GetKit.so (X c ptr size)) 1 1 :=
    hroom.uses (n := 1) (k := 1) (r := 1) (j := 0) (ProverAsm.Model.Segments.Uses.observe c.s (c.fp + size))
  have hrows1 : (GetKit.so (X c ptr size)).seg.rows = c.s.seg.rows :=
    (Arith.Back.keeps_observe c.s (c.fp + size)).2
  have HZ : HFrame (c.at σ1 h1 (GetKit.so (X c ptr size)) tb1 d) := HFrame.at HF hs1 hr1 hdf hown1
  have HI1 := HZ.on.held.inv
  have hloc := locals_keep HF (B := DW c) E1.keep
    (fun j hj ↦ dw_none HF (by omega) (by omega)) H.locals
  -- The key: the word's first lane, in RBX.
  have hv : AllocKit.obsW c.s (c.fp + size) = (GetKit.sl (X c ptr size)).1.word :=
    congrArg ProverAsm.Model.Execute.Cell.word (GetKit.observe_fst (X := X c ptr size))
  set x : K := (AllocKit.obsW c.s (c.fp + size)).c0 with hxdef
  have hx : reg d .rbx = x.lane.toBitVec := by
    rw [hxdef, hv]; exact (hA.m.regs .rbx _ rfl).trans hw.1
  -- The model: the cell's word in `K`, then `g_log_below` on the observe's machine.
  have hinK : ProverAsm.Model.Execute.inK (AllocKit.obsW c.s (c.fp + size)) = .ok x :=
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hk1, hk2⟩)
  have hdyn : AllocKit.dynE c.s c.fp nf ptr size = AllocKit.logThen maxCells
      (GetKit.so (X c ptr size)) x fun n s2 ↦ AllocKit.allocE s2 c.fp nf ptr n := by
    rw [AllocKit.dynE_ok hlt hinK, so_X]
  -- `ptr` at `48(%rsp)`, as the cut states it.
  have hptr : ptr < 2 ^ 32 := by simpa using wordAt_lt hh.1
  have h60 : g 60 = BitVec.ofNat 64 ptr := ho.field 0 (by simp [fs])
  have h0 : (glog.envAt k g d).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [regions_rs (k := k) (B := glog) (rest := []) rfl, hg.base]; rfl
  have hptrW : WordAt d.dmem (c.R + 48#64) 4 ptr := by
    refine wordAt_of_digits (by simpa using hptr) fun i hi ↦ ?_
    have hk := hA.m.known ptrW (List.mem_append_right frameWords (List.mem_singleton_self ptrW)) i hi
    have e : c.R + 48#64 + BitVec.ofNat 64 i =
        (glog.envAt k g d).base ptrW.r + BitVec.ofNat 64 (ptrW.off + i) := by
      rw [show ptrW.r = 0 from rfl, Env.base_eq h0, show ptrW.off = 56 from rfl,
        FrameAddress.sub8_add _ _ (by omega), show 56 + i - 8 = 48 + i by omega, BitVec.ofNat_add,
        BitVec.add_assoc]
    rw [e]
    refine Eq.trans hk ?_
    show some (Sym.byteOf ((Sym.un (.bytes 0 4) .W64 (.var 60)).eval (glog.envAt k g d)) i) = _
    rw [Arith.Put.u32v_eval h60 hptr]
    unfold Sym.byteOf
    rw [toNat_ofNat_lt (by omega), Nat.pow_mul]
  refine (GLog.AllocDyn.spec hp.code hp.ok hp.full (hp.at H.sites hs1 hsr1 hroom1).hin hF hI hcs1 HZ ⟨hloc.seg, hloc.cache, HZ.on.held.full.g⟩
    (x := x) hx).bindR
    fun st2 h2 ↦ ?_
  rcases st2 with ⟨d2, pc2⟩
  rcases h2 with ⟨hpc2, e, s', hgl, hres, hend⟩ | ⟨hpc2, hnone, hend⟩ | h2
  · -- The logarithm `e`: the allocation path from 4242.
    rw [at_s, ← maxCells_eq] at hgl
    have he : e < maxCells := gLogBelow_some_lt _ x maxCells hgl
    have hsr2 : SegMem.SameRanges c.s s' := by
      have := SegMem.gLogBelow_ranges (GetKit.so (X c ptr size)) x maxCells
      rw [hgl] at this
      exact hsr1.trans this
    have hown2 := hsr2.1
    have hroom2 : Room ρ s' 1 1 := by
      have := hroom1.uses (n := 1) (k := 0) (r := 1) (j := 0) (gLogBelow_uses (GetKit.so (X c ptr size)) x maxCells)
      rw [hgl] at this
      exact this
    have hcs2 : CacheSound s' := by
      have := hcs1.gLogBelow HI1 x (b := maxCells) (by unfold ProverAsm.Model.Hints.maxIndex maxCells; decide)
      rw [hgl] at this
      exact this
    have hrows2 : s'.seg.rows = c.s.seg.rows := by
      have := gLogBelow_rows (GetKit.so (X c ptr size)) x maxCells
      rw [hgl] at this
      exact this.trans hrows1
    have hdyn2 : AllocKit.dynE c.s c.fp nf ptr size = AllocKit.allocE s' c.fp nf ptr e :=
      hdyn.trans (AllocKit.logThen_some hgl)
    obtain ⟨σ2, h2, tb2, hs12, PC, L2, hr2, hsaved, hkeep, hk⟩ :=
      after_copy H hs1 hown1 (dw_copy H.toHFrame).1 (dw_copy H.toHFrame).2 E1
        (cp := GLog.allocDyn) (fun _ _ h ↦ h) (by simp [GLog.allocDyn])
        hend hown2
    have hr12 : reg d2 .r12 = BitVec.ofNat 64 e := hres
    have he' : e < 268435456 := he
    have PP : Alloc.PathPre (c.at σ2 h2 s' tb2 d2) ptr e nf :=
      { PC with
        r12 := by
          show ((reg d2 .r12).setWidth 32).toNat = e
          rw [hr12, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        locals2 := L2
        alloc := ⟨word_keep HF (B := fun p ↦ InRange (c.R - 8#64) 8 p)
            (fun p hp hn ↦ hend.keep p hp hn fun h ↦ h) (o := 48) (n := 4) (by decide)
            (fun j _ _ ↦ slot_off HF (by omega)) hptrW,
          word_keep HF hk (o := 524) (n := 4) (by decide)
            (fun j h1 h2 ↦ fun h ↦ h.elim (dw_none HF (by omega) (by omega))
              (slot_off HF (by omega))) H.nfW⟩ }
    obtain rfl : pc2 = _ := hpc2
    refine (Alloc.path_spec (c := c.at σ2 h2 s' tb2 d2) (hp.at H.sites hs12 hsr2 hroom2) hE hI hcs2 hO hG hSp PP).monoR fun st3 h3 ↦ ?_
    rcases h3 with ⟨hpc3, hfp, hnf, hN, hNF⟩ | ⟨hpc3, hfp, hEO⟩ | ⟨hpc3, hfp, hnf, hEO⟩ | h3
    · refine .inl ⟨hpc3, nf + e, _, ?_, HandlerNext.of_step HF hs12 hr2 hown2 hsaved hkeep
        (fun p h ↦ .inl h) hN, hNF⟩
      refine hdyn2.trans ?_
      unfold AllocKit.allocE
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show c.fp + ptr < maxCells from hfp)),
        ite_eq_left_of_eq_true _ _ (eq_true hnf)]
      rfl
    · refine .inr (.inl ⟨9593, by simp [AllocKit.dynExits], hpc3, .outOfMemory, 6, s', ?_,
        hrows2, ErrOut.of_step HF hs12 hr2 hown2 hsaved hkeep (fun p h ↦ .inl h) hEO
          fun eb h ↦ ErrAt.pos h.1.1⟩)
      refine hdyn2.trans ?_
      unfold AllocKit.allocE
      rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ c.fp + ptr < maxCells from Nat.not_lt.2 hfp))]
    · refine .inr (.inl ⟨9580, by simp [AllocKit.dynExits], hpc3, .outOfMemory, 6, s', ?_,
        hrows2, ErrOut.of_step HF hs12 hr2 hown2 hsaved hkeep (fun p h ↦ .inl h) hEO
          fun eb h ↦ ErrAt.pos h.1⟩)
      refine hdyn2.trans ?_
      unfold AllocKit.allocE
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show c.fp + ptr < maxCells from hfp)),
        ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.2 hnf))]
    · exact .inr (.inr h3)
  · -- No logarithm: `NotAGPower(x)`.
    rw [at_s, ← maxCells_eq] at hnone hend
    -- Generalize a concrete `gLogBelow` result before using its machine: the kernel evaluates `.2`.
    have hnone' : ((GetKit.so (X c ptr size)).gLogBelow x maxCells).1 = none := hnone
    generalize hq : (GetKit.so (X c ptr size)).gLogBelow x maxCells = q at hend
    obtain ⟨o, s2⟩ := q
    change GLog.GLogEnd _ _ s2 d2 at hend
    have hsr2 : SegMem.SameRanges c.s s2 := by
      have := SegMem.gLogBelow_ranges (GetKit.so (X c ptr size)) x maxCells
      rw [hq] at this
      exact hsr1.trans this
    have hown2 := hsr2.1
    have hroom2 : Room ρ s2 1 1 := by
      have := hroom1.uses (n := 1) (k := 0) (r := 1) (j := 0) (gLogBelow_uses (GetKit.so (X c ptr size)) x maxCells)
      rw [hq] at this
      exact this
    have hrows2 : s2.seg.rows = c.s.seg.rows := by
      have := gLogBelow_rows (GetKit.so (X c ptr size)) x maxCells
      rw [hq] at this
      exact this.trans hrows1
    obtain ⟨σ2, h2, tb2, hs12, PC, L2, hr2, hsaved, hkeep, -⟩ :=
      after_copy H hs1 hown1 (dw_copy H.toHFrame).1 (dw_copy H.toHFrame).2 E1
        (cp := GLog.allocDyn) (fun _ _ h ↦ h) (by simp [GLog.allocDyn])
        hend hown2
    obtain rfl : pc2 = _ := hpc2
    refine (err3_at (z := c.at σ2 h2 _ tb2 d2) (hp.at H.sites hs12 hsr2 hroom2) hE PC L2).monoR fun st3 h3 ↦ ?_
    rcases h3 with ⟨hpc3, tag, hEO⟩ | h3
    · exact .inr (.inl ⟨9896, by simp [AllocKit.dynExits], hpc3, .notAGPower x, tag, _,
        hdyn.trans (AllocKit.logThen_none hnone'), hrows2,
        ErrOut.of_step HF hs12 hr2 hown2 hsaved hkeep (fun p h ↦ h) hEO
          fun eb h ↦ ErrAt.pos h.1.1⟩)
    · exact .inr (.inr h3)
  · exact .done _ (.inr (.inr h2))

/-- **`AllocDyn`'s contract** (`AllocKit.DynSpec`). -/
theorem dyn_spec (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (hF : FindE ρ c.rt c.S)
    (H : Pre c nf)
    (hh : DynAt c.m0.dmem c.q ptr size) : AllocKit.DynSpec ρ k c ptr size nf :=
  (to_glog hp hE hO hG H hh).bindR fun _ h ↦ h.elim (fun h ↦ .done _ h)
    fun ⟨hlt, hk1, hk2, hA⟩ ↦ glog_run hp hroom hE hI hcs hO hG hSp hF H hh hlt hk1 hk2 hA

#guard_axioms dyn_spec

end

end ProverX64V3Clmul.Execute.SegWalk.AllocDyn
