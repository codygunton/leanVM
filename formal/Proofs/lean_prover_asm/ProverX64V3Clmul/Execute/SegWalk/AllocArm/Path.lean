module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Obs
public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Path
public import ProverX64V3Clmul.Execute.SegWalk.GLog.AllocArm.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
import ProverX64V3Clmul.Execute.SegWalk.ModelUses
import Mathlib.Tactic.IntervalCases
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `AllocArm` handler (x86-64): `g_log_below`, the size and the allocation path

From `g_log_below`'s copy (`glog`, 2282) on the machine the observe stepped to, `GLog.allocArm`'s
contract (at the context `c.at …`): the logarithm `e` in EBP at the join 2388; there the sizes'
slice from the hint (`join`, a cut at the context after the copy, `join_at`), `NotAGPower` past its
length (`oob`, `ExecError::new`, the exit 9874), else `sizes[e]` (`pick`) into R12D and the
allocation path at 4242 (`Alloc.path_spec`); the copy's miss at 9681, `NotAGPower` to 9580. Each
end is lifted to the handler's context (`HandlerNext.of_step`, `ErrOut.of_step`).

- `dirty_dw`, `end_dw`: this handler's dirty frame bytes are `AllocDyn.DW`'s;
- `readOk_sub`, `read_kept`: bytes the handler only reads, kept by a step and none of the later
  context's outer memory;
- `fsJ`, `XJ`, `join_at`: the piece at the join, its ghosts the hint's fields, `e`, the slice;
- `err_exit`: a cut after `ExecError::new` at an exit is the error exit;
- `miss_run`, `oob_run`, `pick_run`: the three ends after the copy;
- `glog_run`: from `glog` to the handler's end; `arm_spec`: `AllocArm`'s contract.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocArm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt toNat_ofNat_lt
  known_of_wordAt toNat_ofNat_of_wordAt out_frame out_seg not_out niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP gE regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OD)
open ProverX64V3Clmul.Execute.SegWalk.AllocKit (Pre ArmAt fw kept)
open ProverX64V3Clmul.Execute.SegWalk.AllocDyn (DW QE)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (K)

@[expose] public section

/-- **The join's piece's fields** (`ObsKit`'s ghosts from `60`): `ptr`, `sel`, the logarithm `e`
(`62`), the sizes' length (`63`) and pointer (`64`), `sizes[e]`'s place (`65`), `e` again (`66`,
the index the code forms). -/
def fsJ (ptr sel e len pv : Nat) : List (Nat × Nat × Nat) :=
  [(4, 4, ptr), (8, 4, sel), (0, 0, e), (32, 8, len), (24, 8, pv), (0, 0, pv + 4 * e), (0, 0, e)]

/-- **The piece at the join**: the context after the copy, its ghosts `fsJ`. -/
abbrev XJ (z : HCtx) (ptr sel e len pv : Nat) : PCtx := ObsKit.X z (z.fp + sel) (fsJ ptr sel e len pv)

end

/-! ## The frame -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c z : HCtx} {ptr sel nf : Nat} {sizes : List Nat}

/-- **A dirty frame byte of a cut over `rs` with the dirty ranges `dirtyRs`** is one of
`AllocDyn.DW`. -/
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
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact .inr (.inl (hin 56 4 (by decide) (by decide) h1 (by omega)))
  · exact .inr (.inr (.inl (hin 200 104 (by decide) (by decide) h1 (by omega))))
  · exact .inr (.inr (.inr (.inl (hin 536 104 (by decide) (by decide) h1 (by omega)))))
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

/-- **This handler's dirty frame bytes are the handlers' writes** (`AllocKit.fw`). -/
theorem dirty_fw (H : HFrame c) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dirtyRs)
    {g : Nat → BitVec 64} (hg : QE c g) {d : MachineData}
    {p : BitVec 64} (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : fw c p :=
  AllocDyn.dw_fw H (dirty_dw H hrs hd hg h hp)

/-! ## Bytes the handler only reads -/

/-- **A part of bytes the handler only reads.** -/
theorem readOk_sub {a : BitVec 64} {n : Nat} (h : AllocKit.ReadOk c a n) {o m : Nat}
    (hom : o + m ≤ n) (hm : 0 < m) : AllocKit.ReadOk c (a + BitVec.ofNat 64 o) m := by
  have hnw := h.noWrap
  unfold NoWrap at hnw
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have ap : ∀ {b : BitVec 64} {l : Nat}, Apart a n b l → Apart (a + BitVec.ofNat 64 o) m b l :=
    fun hab ↦ by unfold Apart at hab ⊢; rw [e]; omega
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [e]; omega, fun p ⟨r, hr, hp⟩ ↦ ?_, ap h.frame,
    fun r hr ↦ ap (h.seg r hr), fun r hr ↦ ?_, ap h.stack⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.mapped _ (by omega)
  · rw [List.mem_singleton] at hr
    subst hr
    refine h.notOwned p ⟨_, List.mem_singleton_self _, ?_⟩
    have hnw' : NoWrap (a + BitVec.ofNat 64 o) m := by unfold NoWrap; rw [e]; omega
    change InRange (a + BitVec.ofNat 64 o) m p at hp
    change InRange a n p
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨h1, h2⟩ := h.table _ List.mem_cons_self
    exact ⟨ap h1, fun hb hhb b hb' ↦ ap (h2 hb hhb b hb')⟩

/-- The hint's 40 bytes are bytes the handler only reads. -/
theorem readOk_hint (H : HandlerPre c) : AllocKit.ReadOk c c.q hintBytes :=
  ⟨H.hint.mapped, H.hint.noWrap, H.hint.notOwned, H.hint.frame, H.hint.seg, H.hint.table,
    H.hint.stack⟩

/-- **Bytes the handler only reads, after a step** from the handler's entry (RSP `R`, the own
ranges kept): as at the entry, and none of the later context's outer memory. -/
theorem read_kept (H : HFrame c) {a : BitVec 64} {n : Nat} (hR : AllocKit.ReadOk c a n)
    {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {m1 : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1) (hown : s1.seg.own = c.s.seg.own) :
    ∀ i < n, m1.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) ∧
      ¬ Out (c.at σ1 h1 s1 tb1 m1) (a + BitVec.ofNat 64 i) := by
  intro i hi
  have hq : InRange a n (a + BitVec.ofNat 64 i) := ProverX64V3Clmul.Hints.inRange_off0 hi
  have hO := not_out H hR.noWrap (fun j hj ho ↦ hR.notOwned _ ⟨_, List.mem_singleton_self _,
      ProverX64V3Clmul.Hints.inRange_off0 hj⟩ ho)
    (by have := hR.stack; unfold Apart at *; omega)
    (fun r hr ↦ hR.seg r (List.mem_cons_of_mem _ hr)) hR.table i hi
  have hm := hR.mapped i hi
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  have hnwS : NoWrap c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  have hseg : ¬ SegW c.sa c.h c.s.seg c.pg c.n (a + BitVec.ofNat 64 i) := by
    rintro (h | h | h)
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hR.noWrap hnwS
        (hR.seg _ List.mem_cons_self) hq h
    · exact hO (.inr (.inr (.inl h)))
    · exact hO (.inr (.inr (.inr (.inl h))))
  have hW : ¬ c.W (a + BitVec.ofNat 64 i) := by
    rintro (h | h)
    · have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
        rw [H.rsp, BitVec.ofNat_add]; ring
      have hnw := stack_noWrap H.on.rt.1
      unfold scratchRet at h
      rw [e] at h hnw
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hR.noWrap hnw
        (by have := hR.stack; rwa [show c.S + 8 + 8 = c.S + 16 by omega]) hq h
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hR.noWrap hnwF hR.frame hq h
  have htb : ¬ TableMem c.tb (a + BitVec.ofNat 64 i) := fun h ↦ hO (.inr (.inr (.inr (.inr h))))
  have ho : ¬ c.σ.own (a + BitVec.ofNat 64 i) := fun h ↦ hO (.inl h)
  obtain ⟨ho', hseg', htb'⟩ := hs.fresh_entry hown hm ho hseg htb
  refine ⟨hs.keeps_entry hm ho hseg htb hW, ?_⟩
  rintro (h | h | h | h | h)
  · exact ho' h
  · exact hO (.inr (.inl h))
  · exact hseg' (.inr (.inl h))
  · exact hseg' (.inr (.inr h))
  · exact htb' h

/-! ## The join -/

/-- **The join at the context after the copy**: the frame, the segment and the hint (read-only);
RSP the frame, EBP the logarithm, R15 kept; the frame's words, `ptr` at `48`, the hint at `32`,
the sizes' slice in the hint. -/
theorem join_at (H : HFrame z) (L : HintLocals z.m0.dmem z.R z.sa z.fp z.prog z.pc)
    (L2 : HintLocals2 z.m0.dmem z.R z.prog z.pc) {e len pv : Nat}
    (hqm : Mapped z.m0.dmem z.q 40) (hqw : NoWrap z.q 40)
    (hqF : Apart z.q 40 (z.R - 8#64) 2808) (hqS : Apart z.q 40 z.sa 272)
    (hqO : ∀ i < 40, ¬ Out z (z.q + BitVec.ofNat 64 i))
    (hptr : WordAt z.m0.dmem (z.R + 48#64) 4 ptr) (hhw : WordAt z.m0.dmem (z.R + 32#64) 8 z.q.toNat)
    (hlen : WordAt z.m0.dmem (z.q + 32#64) 8 len) (hpv : WordAt z.m0.dmem (z.q + 24#64) 8 pv)
    (hrbp : reg z.m0 .rbp = BitVec.ofNat 64 e) :
    At2 k z.m0 8 (Out z) NoH join (fun g _ ↦ Gh (XJ z ptr sel e len pv) g)
      (gE (XJ z ptr sel e len pv)) ⟨z.m0, Host.addrOf (k + 2388)⟩ := by
  have hg : Gh (XJ z ptr sel e len pv) (gE (XJ z ptr sel e len pv)) :=
    PutKit.gE_gh H ObsKit.X_exOk
  have ho := ObsKit.ogh hg
  have hreg := regions_rs (k := k) (B := join) (rest := [(50, 40)]) rfl
    (g := gE (XJ z ptr sel e len pv)) (d := z.m0)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_cons, List.map_nil, ho.q] at hreg
  have b0 : (join.envAt k (gE (XJ z ptr sel e len pv)) z.m0).base 0 = z.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have b1 : (join.envAt k (gE (XJ z ptr sel e len pv)) z.m0).base 1 = z.sa :=
    Env.base_eq (by rw [hreg]; rfl)
  have b2 : (join.envAt k (gE (XJ z ptr sel e len pv)) z.m0).base 2 = z.q :=
    Env.base_eq (by rw [hreg]; rfl)
  have A01 := H.frame.seg (z.sa, segBytes) List.mem_cons_self
  exact
  { pc := rfl
    fixed := PutKit.gE_fixed (X := XJ z ptr sel e len pv)
    wf := by
      refine Env.wf_of_ro (by
        rw [hreg]
        exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩,
          ⟨H.on.held.mapped (z.sa, segBytes) List.mem_cons_self,
            H.on.held.disj.1 (z.sa, segBytes) List.mem_cons_self⟩, ⟨hqm, hqw⟩, trivial⟩) ?_
      intro r r' b b' m m' hr hne h1 h2
      rw [hreg] at h1 h2
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      have hr'3 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
      have hro : (join.envAt k (gE (XJ z ptr sel e len pv)) z.m0).roRegions = [2] := rfl
      rw [hro] at hr
      interval_cases r <;> simp at hr <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h1 <;>
        obtain ⟨rfl, rfl⟩ := h1 <;>
        interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
      all_goals first
        | exact absurd rfl hne
        | exact A01 | exact A01.symm | exact hqF.symm | exact hqS.symm
    m := by
      refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
        (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
      · simp only [join, mkCut, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · show rspOf z.m0 = (join.envAt k _ z.m0).base 0 + BitVec.ofInt 64 8
          rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
        · show reg z.m0 .rbp = gE (XJ z ptr sel e len pv) 62
          rw [hrbp, ho.field 2 (by simp [fsJ])]
          rfl
        · exact ((PutKit.gE_fixed (X := XJ z ptr sel e len pv)).regs .r15).symm
      · simp only [join, mkCut, wordsF, frameWords, ptrW, hintW, sliceWords, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        change z.m0.dmem.get? ((join.envAt k _ z.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (Sym.byteOf (w.v.eval (join.envAt k _ z.m0)) i)
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hi ⊢
        · rw [b0]
          refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
          show ((join.envAt k _ z.m0).base 1 + BitVec.ofInt 64 0).toNat = _
          rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L.fpW)
            (by show (gE _ 55).toNat = _; rw [ho.fp]
                exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L2.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L2.progW le_rfl) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L2.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L2.pcW (by decide)) i hi
        · rw [b0]
          have hpt : ptr < 2 ^ 32 := by simpa using wordAt_lt hptr
          exact known_of_wordAt (FrameAddress.frameW (o := 48) hptr)
            (by rw [Arith.Put.u32v_eval (ho.field 0 (by simp [fsJ])) hpt]
                exact toNat_ofNat_lt (by omega)) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW (o := 32) hhw)
            (by show ((join.envAt k _ z.m0).base 2 + BitVec.ofInt 64 0).toNat = _
                rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]) i hi
        · rw [b2]
          exact known_of_wordAt (off := 24) hpv
            (by show (gE _ 64).toNat = _; rw [ho.field 4 (by simp [fsJ])]
                exact toNat_ofNat_of_wordAt hpv le_rfl) i hi
        · rw [b2]
          exact known_of_wordAt (off := 32) hlen
            (by show (gE _ 63).toNat = _; rw [ho.field 3 (by simp [fsJ])]
                exact toNat_ofNat_of_wordAt hlen le_rfl) i hi
    kept := fun _ h ↦ h
    frame := fun _ _ ↦ rfl
    outer := fun r b n hr _ ↦ by
      have hr' : (join.envAt k (gE (XJ z ptr sel e len pv)) z.m0).regions[r]? = some (b, n) := hr
      rw [hreg] at hr'
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr').1
      interval_cases r <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
      · exact out_frame H
      · exact out_seg H
      · exact hqO
    born := fun r hr ↦ by cases hr
    p := hg }

/-! ## An error exit after `ExecError::new` -/

/-- **At an exit cut after `ExecError::new`** (over `rs`, the dirty ranges `dirtyRs`, RSP the
frame, R15 kept): the error exit, the error stored at `192(%rsp)`. -/
theorem err_at (H : HFrame z) {s1 : SegMem GPow} {tag : Nat} {B : Cut2} (hrs : B.rs = rs)
    (hd : B.dirty = dirtyRs) (hrsp : B.S.reg .rsp = some (.ptr 0 8))
    (h15 : B.S.reg .r15 = some (.var 15)) {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k z.m0 8 (Out z) NoH B (PErr z s1 tag (QE z)) g st) :
    ErrOut z (fw z) kept s1 (ErrStored z tag) st.data := by
  obtain ⟨hq, hdf, -, hbody⟩ := hB.p
  have h0 : (B.envAt k g st.data).regions[0]? = some (z.R - 8#64, FrameAddress.frameBytes + 8) := by
    rw [regions_rs (k := k) (B := B) (rest := []) (by rw [hrs]; rfl), hq.1]; rfl
  exact ErrOut.of_body (exit_endG H hB h0 hrsp
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; exact h15) hdf
    fun p hp hpf ↦ dirty_fw H hrs hd hq hp hpf) hbody


/-- **From a cut after `ExecError::new` to an exit cut** (over `rs`, the dirty ranges `dirtyRs`,
RSP the frame, R15 kept) by a leaf that writes nothing: the error exit. -/
theorem err_exit (H : HFrame z) {s1 : SegMem GPow} {tag : Nat} {A E : Cut2} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k z.m0 8 (Out z) NoH A (PErr z s1 tag (QE z)) g st)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + E.i)) (hok : edgeOk2 [] A E 2 S [] = true)
    (hcov : A.dirty.all (covered [] [] A E) = true) (hErs : E.rs = rs) (hEd : E.dirty = dirtyRs)
    (hEal : E.aliases = []) (hEbd : E.bounds = []) (hrsp : E.S.reg .rsp = some (.ptr 0 8))
    (h15 : E.S.reg .r15 = some (.var 15)) : ErrOut z (fw z) kept s1 (ErrStored z tag) st'.data := by
  have e : ∀ j, gOf [] (A.envAt k g st.data) j = g j := fun j ↦ by
    simp only [gOf, sv, List.lookup, Option.getD_none]; rfl
  have hQ : QE z (gOf [] (A.envAt k g st.data)) := ⟨(e 17).trans hA.p.1.1, (e 20).trans hA.p.1.2⟩
  exact (err_out H hA hm hpc hok hcov (by rw [hErs]; decide) hEal
    (fun q hq ↦ by rw [hEbd] at hq; cases hq) hQ
    (by rw [regions_rs (k := k) (B := E) (rest := []) (by rw [hErs]; rfl), hQ.1]; rfl) hrsp
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; exact h15)
    fun p hp hpf ↦ dirty_fw H hErs hEd hQ hp hpf).2

omit [Host] in
/-- **The sizes' bound** as the code tests it (`len ≤ e`, `e` a `u32`). -/
theorem lenLe_eval [Kraken.Labels] {env : Env} {len e : Nat}
    (h63 : env.vars 63 = BitVec.ofNat 64 len) (h62 : env.vars 62 = BitVec.ofNat 64 e)
    (hl : len < 2 ^ 64) (he : e < 2 ^ 32) :
    ((SBool.cmp .ult .W64 (.var 63) (.un .trunc .W32 (.var 62))).or
      (SBool.cmp .eq .W64 (.var 63) (.un .trunc .W32 (.var 62)))).eval env = decide (len ≤ e) := by
  have ht := PutKit.trunc_eval (e := .var 62) (env := env) h62 he
  show (CmpOp.apply .ult .W64 (env.vars 63) ((Sym.un .trunc .W32 (.var 62)).eval env) ||
    CmpOp.apply .eq .W64 (env.vars 63) ((Sym.un .trunc .W32 (.var 62)).eval env)) = _
  rw [ht, h63, FrameAddress.ult_ofNat hl (by omega)]
  have heq : CmpOp.apply .eq .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 e) = decide (len = e) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    by_cases h : len = e
    · subst h; simp
    · have hne : BitVec.ofNat 64 len ≠ BitVec.ofNat 64 e := fun h' ↦ h (by
        have := congrArg BitVec.toNat h'
        rwa [toNat_ofNat_lt hl, toNat_ofNat_lt (by omega)] at this)
      simp [hne, h]
  rw [heq]
  by_cases h1 : len < e
  · simp [h1, show len ≤ e by omega]
  · by_cases h2 : len = e
    · simp [h2]
    · simp [h1, h2, show ¬ len ≤ e by omega]

omit [Host] in
/-- `pv + 4 e` as the code forms it. -/
theorem addMul4 (a e : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BinOp.apply .mul .W64 (BitVec.ofNat 64 e)
      (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (a + 4 * e) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add, Nat.mul_comm 4 e, BitVec.ofNat_mul]

/-! ## The model after the copy -/

omit [Host] in
/-- `g_log_below`'s machine after `observe` of `AllocArm`'s cell. -/
private theorem so_X : GetKit.so (X c ptr sel) = AllocKit.obsS c.s (c.fp + sel) := rfl

omit [Host] in
/-- A context at a later machine holds that machine. -/
private theorem at_s {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    {m : MachineData} : (c.at σ' h' s' tb' m).s = s' := rfl

omit [Host] in
private theorem maxCells_eq : maxCells = 268435456 := rfl

/-- **The step from the entry to a piece's cut**, writing the handler's (`c.W`). -/
theorem stepped_W (H : HFrame c) {s' : SegMem GPow} {Q : SegHdrs → Prop} {m : MachineData}
    (hst : PutKit.Stepped (X c ptr sel) fr s' Q m) :
    ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s' tb' c.m0 m ∧ Q h' := by
  obtain ⟨σ', h', tb', hs, hq⟩ := hst
  have hW : ∀ p, PutKit.WP (X c ptr sel) fr p → c.W p := fun p hp ↦ by
    change scratchRet c.m0 (c.S + 8) p ∨ InRange (c.R - 8#64) 8 p ∨
      ∃ q ∈ fr, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p at hp
    rcases hp with hp | hp | ⟨q, hq, hp⟩
    · exact .inl hp
    · exact .inr (PutKit.slot_frame (X := X c ptr sel) H hp)
    · rw [show q = (48, 4) from List.mem_singleton.1 hq] at hp
      exact .inr ((FrameAddress.frame_sub H (j := 56) (n := 4) (by decide) (by decide)
        (by decide)).2.2 p hp)
  exact ⟨σ', h', tb', hs.mono hW, hq⟩

/-- **A context's machine at its own entry, stepped to memory that reads the same.** -/
theorem step_same (H : HFrame z) {m : MachineData} (he : ∀ p, m.dmem.get? p = z.m0.dmem.get? p) :
    ∃ σ' h' tb', SegStep z.rt (z.S + 8) z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb z.W
      σ' h' z.s tb' z.m0 m := by
  obtain ⟨σ0, h0, tb0, hs0, -⟩ :=
    AllocDyn.stepped_W (c := z) (ptr := 0) (size := 0) H
      (PutKit.stepped_refl (X := AllocDyn.X z 0 0) (fr := AllocDyn.fr) H)
  exact ⟨σ0, h0, tb0, hs0.of_same he⟩

/-- **`ExecError::new` of a fault (tag `tag`, `n` bytes from `528(%rsp)`) from a cut over `rs` at
memory reading as the context's** (RSP the frame, the frame and the segment at ghosts `17`, `20`),
then the cut after it `B`, or a stop entry. -/
theorem err_from (hp : On ρ k z) (hE : ExecErrorNewE ρ z.rt z.S) (H : PieceCore z) {A B : Cut2} (hArs : A.rs = rs)
    (hAb : A.born = []) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k z.m0 8 (Out z) NoH A P g st) (hq : QE z g)
    (he : ∀ p, st.data.dmem.get? p = z.m0.dmem.get? p) (hrsp0 : rspOf st.data = z.R)
    (hdf : st.data.df = false) (h56 : g 56 = BitVec.ofNat 64 z.prog)
    {ret tag n : Nat} {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel ret)) (hBi : B.i = ret)
    (hok : callOk2 [] [] errRes A B 2 S (limFault n) errClim [] = true)
    (hlim : writesWithin S (limFault n) = true)
    (hcov : (A.dirty ++ limFault n ++ errClim).all (covered [] (exOf [] errRes) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 200))
    (hrcx : S.reg .rcx = some (.ptr 0 536)) (hrsi : S.reg .rsi = some (.var 56))
    (htag : ∀ i < 4, findWrite 0 (536 + i) S.mem = some (.lit tag, i)) (hBrs : B.rs = rs)
    (hBal : B.aliases = []) (hBbd : B.bounds = []) (hn : n ≤ 104 := by decide)
    (htagLt : tag < 2 ^ 32 := by decide) (htag5 : tag ≠ 5 := by decide) :
    Eventually ρ.tr (fun st2 ↦
      At2 k z.m0 8 (Out z) NoH B (PErr z z.s tag (QE z))
        (gC [] [] errRes (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  have h0 : (A.envAt k g st.data).regions[0]? = some (z.R - 8#64, 2808) := by
    rw [regions_rs (k := k) (B := A) (rest := []) (by rw [hArs]; rfl), hq.1]; rfl
  obtain ⟨σ0, h0', tb0, hs0⟩ := step_same H.toHFrame he
  exact err_callAt (eo := 192) (fo := 528) (gc := 40) (gp := 42) (tag := tag) (Q := QE z)
    (A := A) (B := B) hp.ok hp.full hp.hin hE H (by decide) (by decide) (.inl (by decide)) hA hAb h0
    (AllocDyn.rs_mapped H.toHFrame (B := A) hArs hq.1 hq.2) hs0 rfl hrsp0 hdf hm hpc hBi hok hlim
    (AllocDyn.lim_frame H.toHFrame h0 fun q hq ↦ by
      simp only [limFault, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨rfl, by dsimp only; omega⟩) hcov hrsp (by rw [hrdi]; rfl)
    (by rw [hrcx]; rfl) ((hm.regs .rsi _ hrsi).trans h56) (fun i hi ↦ htag i hi)
    (by show (BitVec.ofNat 64 tag).toNat % 2 ^ 32 = tag; rw [BitVec.toNat_ofNat]; omega) htagLt
    htag5 (by rw [hBrs]; decide) hBal (fun _ q hq ↦ by rw [hBbd] at hq; cases hq)
    (fun _ ↦ ⟨(AllocDyn.gC_other (by decide) (by decide)).trans hq.1,
      (AllocDyn.gC_other (by decide) (by decide)).trans hq.2⟩)

end

/-! ## `g_log_below`, the size and the path -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr sel nf : Nat} {sizes : List Nat}

/-- **From `g_log_below`'s copy** (`glog`, the observe done, the word in `K`): the logarithm `e`
below `MAX_CELLS`, then `sizes[e]` and the allocation path (`Alloc.path_spec`) to the next hint or
its error exits, or `NotAGPower` past the sizes to 9874; no logarithm, `NotAGPower` to 9580; or a
stop entry. -/
theorem glog_run (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (hF : FindE ρ c.rt c.S) (H : Pre c nf) (hh : ArmAt c ptr sel sizes)
    (hrd : ∀ p : BitVec 64, WordAt c.m0.dmem (c.q + 24#64) 8 p.toNat → Reads ρ (InRange p (4 * sizes.length)))
    (hlt : c.fp + sel < maxCells)
    (hk1 : (AllocKit.obsW c.s (c.fp + sel)).c1 = 0) (hk2 : (AllocKit.obsW c.s (c.fp + sel)).c2 = 0)
    {st : MachineState} (hA : AtP k (X c ptr sel) glog (OD (X c ptr sel) fr) st) :
    Eventually ρ.tr
      (AllocKit.SpecQ ρ k AllocKit.armExits c (AllocKit.armE c.s c.fp nf ptr sel sizes)) st := by
  obtain ⟨g, hA⟩ := hA
  rcases st with ⟨d, pc⟩
  obtain rfl : pc = _ := hA.pc
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have ho := ObsKit.ogh hg
  have HF := H.toHFrame
  obtain ⟨σ1, h1, tb1, hs1, -⟩ := stepped_W HF hst
  have E1 := end_dw HF (B := glog) rfl rfl hA ⟨hg.base, hg.sa⟩ rfl rfl hdf
  have hr1 : rspOf d = c.R := E1.rsp
  have hsr1 : SegMem.SameRanges c.s (GetKit.so (X c ptr sel)) := SegMem.observe_ranges _ _
  have hcs1 : CacheSound (GetKit.so (X c ptr sel)) := hcs.core (SegMem.observe_core _ _)
  have hown1 := hsr1.1
  have hroom1 : Room ρ (GetKit.so (X c ptr sel)) 1 1 :=
    hroom.uses (n := 1) (k := 1) (r := 1) (j := 0) (ProverAsm.Model.Segments.Uses.observe c.s (c.fp + sel))
  have hrows1 : (GetKit.so (X c ptr sel)).seg.rows = c.s.seg.rows :=
    (Arith.Back.keeps_observe c.s (c.fp + sel)).2
  have HZ : HFrame (c.at σ1 h1 (GetKit.so (X c ptr sel)) tb1 d) := HFrame.at HF hs1 hr1 hdf hown1
  have HI1 := HZ.on.held.inv
  have hloc := AllocDyn.locals_keep HF (B := DW c) E1.keep
    (fun j hj ↦ AllocDyn.dw_none HF (by omega) (by omega)) H.locals
  -- The word's first lane, in RBX.
  have hv : AllocKit.obsW c.s (c.fp + sel) = (GetKit.sl (X c ptr sel)).1.word :=
    congrArg ProverAsm.Model.Execute.Cell.word (GetKit.observe_fst (X := X c ptr sel))
  set x : K := (AllocKit.obsW c.s (c.fp + sel)).c0 with hxdef
  have hx : reg d .rbx = x.lane.toBitVec := by
    rw [hxdef, hv]; exact (hA.m.regs .rbx _ rfl).trans hw.1
  have hinK : ProverAsm.Model.Execute.inK (AllocKit.obsW c.s (c.fp + sel)) = .ok x :=
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hk1, hk2⟩)
  have harm := AllocKit.armE_ok (nf := nf) (ptr := ptr) (sizes := sizes) hlt hinK
  rw [← so_X] at harm
  -- `ptr` at `48(%rsp)`, as the cut states it.
  have hptr : ptr < 2 ^ 32 := by simpa using wordAt_lt hh.1.1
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
  refine (GLog.AllocArm.spec hp.code hp.ok hp.full (hp.at H.sites hs1 hsr1 hroom1).hin hF hI hcs1 HZ ⟨hloc.seg, hloc.cache, HZ.on.held.full.g⟩
    (x := x) hx).bindR fun st2 h2 ↦ ?_
  rcases st2 with ⟨d2, pc2⟩
  rcases h2 with ⟨hpc2, e, s', hgl, hres, hend⟩ | ⟨hpc2, hnone, hend⟩ | h2
  · -- The logarithm `e`: the sizes, then the allocation path from 4242.
    rw [at_s, ← maxCells_eq] at hgl
    have he : e < maxCells := gLogBelow_some_lt _ x maxCells hgl
    have hsr2 : SegMem.SameRanges c.s s' := by
      have := SegMem.gLogBelow_ranges (GetKit.so (X c ptr sel)) x maxCells
      rw [hgl] at this
      exact hsr1.trans this
    have hown2 := hsr2.1
    have hroom2 : Room ρ s' 1 1 := by
      have := hroom1.uses (n := 1) (k := 0) (r := 1) (j := 0) (gLogBelow_uses (GetKit.so (X c ptr sel)) x maxCells)
      rw [hgl] at this
      exact this
    have hcs2 : CacheSound s' := by
      have := hcs1.gLogBelow HI1 x (b := maxCells) (by unfold ProverAsm.Model.Hints.maxIndex maxCells; decide)
      rw [hgl] at this
      exact this
    have hrows2 : s'.seg.rows = c.s.seg.rows := by
      have := gLogBelow_rows (GetKit.so (X c ptr sel)) x maxCells
      rw [hgl] at this
      exact this.trans hrows1
    have harm2 := harm.trans (AllocKit.logThen_some hgl)
    obtain ⟨σ2, h2, tb2, hs12, PC, L2, hr2, hsaved, hkeep, hk⟩ :=
      AllocDyn.after_copy H hs1 hown1 (AllocDyn.dw_copy HF).1 (AllocDyn.dw_copy HF).2 E1
        (cp := GLog.allocArm) (fun _ _ h ↦ h)
        (by simp [GLog.allocArm]) hend hown2
    have hpZ := hp.at H.sites hs12 hsr2 hroom2
    obtain rfl : pc2 = _ := hpc2
    have hrbp : reg d2 .rbp = BitVec.ofNat 64 e := hres
    -- The hint and the sizes, as at the entry.
    obtain ⟨-, -, p, hpvW, hlenW, -, -, hsz⟩ := hh.1
    have hq := read_kept HF (readOk_hint H.toHandlerPre) hs12 hown2
    have hag : ∀ {o n : Nat}, o + n ≤ 40 → ∀ i < n, d2.dmem.get? (c.q + BitVec.ofNat 64 o +
        BitVec.ofNat 64 i) = c.m0.dmem.get? (c.q + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun hon i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hq _ (by simp only [hintBytes]; omega)).1
    have hpv2 : WordAt d2.dmem (c.q + 24#64) 8 p.toNat := hpvW.of_agree (hag (o := 24) (by omega))
    have hlen2 : WordAt d2.dmem (c.q + 32#64) 8 sizes.length :=
      hlenW.of_agree (hag (o := 32) (by omega))
    have hhw2 : WordAt d2.dmem (c.R + 32#64) 8 c.q.toNat :=
      AllocDyn.word_keep HF hk (o := 32) (n := 8) (by decide)
        (fun j h1 h2 ↦ fun h ↦ h.elim (AllocDyn.dw_none HF (by omega) (by omega))
          (AllocDyn.slot_off HF (by omega))) H.hintW
    have hptr2 : WordAt d2.dmem (c.R + 48#64) 4 ptr :=
      AllocDyn.word_keep HF (B := fun p ↦ InRange (c.R - 8#64) 8 p)
        (fun p hp hn ↦ hend.keep p hp hn fun h ↦ h) (o := 48) (n := 4) (by decide)
        (fun j _ _ ↦ AllocDyn.slot_off HF (by omega)) hptrW
    have hqm : Mapped d2.dmem c.q 40 := fun i hi ↦ by
      rw [(hq i hi).1]; exact H.hint.mapped i hi
    have JA := join_at (k := k) (z := c.at σ2 h2 s' tb2 d2) (ptr := ptr) (sel := sel) (e := e)
      (len := sizes.length) (pv := p.toNat) PC.toHFrame PC.locals L2 hqm H.hint.noWrap H.hint.frame
      (H.hint.seg _ List.mem_cons_self) (fun i hi ↦ (hq i hi).2) hptr2 hhw2 hlen2 hpv2 hrbp
    have hgJ := JA.p
    have hoJ := ObsKit.ogh hgJ
    -- The join's ghosts.
    set z := c.at σ2 h2 s' tb2 d2 with hzdef
    set gJ := gE (XJ z ptr sel e sizes.length p.toNat) with hgJdef
    have he32 : e < 2 ^ 32 := by unfold maxCells at he; omega
    have hlenLt : sizes.length < 2 ^ 64 := by
      have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
      exact e8 ▸ wordAt_lt hlen2
    have h56 : gJ 56 = BitVec.ofNat 64 z.prog := hoJ.prog
    have h62 : gJ 62 = BitVec.ofNat 64 e := hoJ.field 2 (by simp [fsJ])
    have h63 : gJ 63 = BitVec.ofNat 64 sizes.length := hoJ.field 3 (by simp [fsJ])
    have h64 : gJ 64 = BitVec.ofNat 64 p.toNat := hoJ.field 4 (by simp [fsJ])
    have h65 : gJ 65 = BitVec.ofNat 64 (p.toNat + 4 * e) := hoJ.field 5 (by simp [fsJ])
    have h66 : gJ 66 = BitVec.ofNat 64 e := hoJ.field 6 (by simp [fsJ])
    have hcond := lenLe_eval (env := join.envAt k gJ z.m0) h63 h62 hlenLt he32
    -- A leaf from the join that writes nothing keeps the join's memory.
    have hsameJ : ∀ {S : SState} {st' : MachineState}, Match (join.envAt k gJ z.m0) S st'.data →
        writesWithin S [] = true → ∀ q, st'.data.dmem.get? q = d2.dmem.get? q :=
      fun hm hw q ↦ hm.sameOutside_within JA.wf hw q fun ⟨_, hq, _⟩ ↦ by cases hq
    have hgO : Gh (XJ z ptr sel e sizes.length p.toNat) (gOf [] (join.envAt k gJ z.m0)) :=
      hgJ.over ObsKit.X_exOk (PutKit.lookup_none (ks := []) rfl (by decide))
    refine hpZ.walk JA (On.hintC hgJ hoJ.q hpZ rfl (by decide) _) wJoin ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · -- Past the sizes: `NotAGPower(x)`, `ExecError::new`, the exit 9874.
      obtain ⟨hm, hcd, hpc⟩ := hl
      have hc : ((SBool.cmp .ult .W64 (.var 63) (.un .trunc .W32 (.var 62))).or
          (SBool.cmp .eq .W64 (.var 63) (.un .trunc .W32 (.var 62)))).eval
            (join.envAt k gJ z.m0) = true := hcd.1
      rw [hcond, decide_eq_true_eq] at hc
      have hB : At2 k z.m0 8 (Out z) NoH oob (fun g _ ↦ Gh (XJ z ptr sel e sizes.length p.toNat) g)
          (gOf [] (join.envAt k gJ z.m0)) st' :=
        JA.next (B := oob) (σ := []) (p := 2) (lim := []) hm hpc ok_joinOob.1
          (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
          (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_joinOob.2
            (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim))) hgO
      have hsame := hsameJ hm (FrameAddress.edgeOk2_lim ok_joinOob.1)
      refine hpZ.walk hB (On.rs hB.p hpZ rfl _) wOob ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
      obtain ⟨hm1, -, hpc1⟩ := hl
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_oobErr
      refine (err_from (z := z) hpZ hE PC (A := oob) (B := exitOob) rfl rfl hB ⟨hgO.base, hgO.sa⟩ hsame
        (PutKit.cut_rsp (B := oob) (rest := []) rfl rfl hB hgO) (hm.df.trans PC.on.df)
        (ObsKit.ogh hgO).prog hm1 hpc1 rfl hok hlim hcov hrsp hrdi hrcx hrsi htag rfl rfl
        rfl).monoR fun st2 h2 ↦ ?_
      rcases h2 with hA2 | h2
      · have hEO := err_at PC.toHFrame (B := exitOob) rfl rfl rfl rfl hA2
        have harmO : AllocKit.armE c.s c.fp nf ptr sel sizes = .error (.notAGPower x) := by
          rw [harm2, List.getElem?_eq_none hc]
        exact .inr (.inl ⟨9874, by simp [AllocKit.armExits], hA2.pc, .notAGPower x, 3, _, harmO,
          hrows2, ErrOut.of_step HF hs12 hr2 hown2 hsaved hkeep (fun p h ↦ h) hEO
            fun eb h ↦ ErrAt.pos h.1⟩)
      · exact .inr (.inr h2)
    · -- `sizes[e]`, then the allocation path.
      obtain ⟨hm, hcd, hpc⟩ := hl
      have hc : ((SBool.cmp .ult .W64 (.var 63) (.un .trunc .W32 (.var 62))).or
          (SBool.cmp .eq .W64 (.var 63) (.un .trunc .W32 (.var 62)))).eval
            (join.envAt k gJ z.m0) = false := hcd.1
      rw [hcond, decide_eq_false_iff_not] at hc
      have hlt' : e < sizes.length := by omega
      have hRO := hh.2 p hpvW (by omega)
      obtain ⟨hokP, hcovP, eσ⟩ := ok_joinPick
      rw [eσ] at hokP hcovP
      -- The size's place, kept and none of the later context's outer memory.
      have hR4 := read_kept HF (readOk_sub hRO (o := 4 * e) (m := 4) (by omega) (by decide)) hs12
        hown2
      have hsz2 : WordAt d2.dmem (p + BitVec.ofNat 64 (4 * e)) 4 sizes[e] :=
        (hsz e hlt').of_agree fun i hi ↦ (hR4 i hi).1
      have hplace : BitVec.ofNat 64 (p.toNat + 4 * e) = p + BitVec.ofNat 64 (4 * e) := by
        rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      set σL : List (Nat × Sym) := [(65, .bin .add .W64 (.var 64) (.bin .mul .W64
        (.un .trunc .W32 (.var 62)) (.lit 4))), (66, .un .trunc .W32 (.var 62))] with hσL
      set gP := gOf σL (join.envAt k gJ z.m0) with hgP
      have ht62 : (Sym.un .trunc .W32 (.var 62)).eval (join.envAt k gJ z.m0) =
          BitVec.ofNat 64 e := PutKit.trunc_eval (e := .var 62) h62 he32
      have hP65 : gP 65 = p + BitVec.ofNat 64 (4 * e) := by
        show BinOp.apply .add .W64 (gJ 64) (BinOp.apply .mul .W64
          ((Sym.un .trunc .W32 (.var 62)).eval (join.envAt k gJ z.m0)) (BitVec.ofNat 64 4)) = _
        rw [ht62, h64, addMul4, hplace]
      have hP66 : gP 66 = BitVec.ofNat 64 e := ht62
      have hgP' : Gh (XJ z ptr sel e sizes.length p.toNat) gP := by
        refine hgJ.of_eq (fun j _ ↦ ?_) ObsKit.X_exOk
        by_cases j65 : j = 65
        · subst j65; rw [hP65, show gJ 65 = _ from h65, hplace]
        by_cases j66 : j = 66
        · subst j66; rw [hP66, h66]
        have hl : σL.lookup j = none := by
          have e65 : (j == 65) = false := beq_false_of_ne j65
          have e66 : (j == 66) = false := beq_false_of_ne j66
          simp only [hσL, List.lookup, e65, e66]
        simp only [hgP, gOf, sv, hl, Option.getD_none]; rfl
      have hsame := hsameJ hm (FrameAddress.edgeOk2_lim hokP)
      have hB : At2 k z.m0 8 (Out z) NoH pick
          (fun g _ ↦ Gh (XJ z ptr sel e sizes.length p.toNat) g) gP st' := by
        refine JA.next (B := pick) (σ := σL) (p := 2) (lim := []) hm hpc hokP ?_ ?_
          (fun q hq ↦ by cases hq)
          (fun a ha ↦ .inl (covered_all (σ := σL) (ex := []) (fun _ _ ↦ rfl) hcovP
            (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim))) hgP'
        · have R4 := readOk_sub hRO (o := 4 * e) (m := 4) (by omega) (by decide)
          refine PutKit.fresh3 (B := pick) (j := 65) (n := 4) rfl hgP' ?_ ?_ ?_ ?_ ?_
            (fun h ↦ absurd h (by decide))
          all_goals rw [hP65]
          · exact fun i hi ↦ by rw [hsame, (hR4 i hi).1]; exact R4.mapped i hi
          · exact R4.noWrap
          · exact R4.frame
          · exact R4.seg _ List.mem_cons_self
          · exact fun _ i hi ↦ (hR4 i hi).2
        · intro q hq
          rw [show pick.aliases = [(pickSym, 2, 0)] from rfl, List.mem_singleton] at hq
          subst hq
          rw [ok_pickSym]
          show BinOp.apply .add .W64 (gP 64) (BinOp.apply .mul .W64 (gP 66) (BitVec.ofNat 64 4)) =
            (pick.envAt k gP st'.data).base 2 + BitVec.ofInt 64 0
          rw [PutKit.base2 (k := k) (B := pick) (j := 65) (n := 4) rfl, hP66,
            show gP 64 = gJ 64 from rfl, h64, addMul4, hP65, hplace,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine hpZ.walk hB (On.roC hB.p hP65 hpZ rfl (by decide) (fun d q hq ↦ hrd p hpvW d q (inRange_of_off hRO.noWrap (by omega) hq)) _) wPick ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨hw3, hr12, hrsp3, h153⟩ := ok_pickPath
      have he3 : ∀ q, st3.data.dmem.get? q = d2.dmem.get? q := fun q ↦
        (hm3.sameOutside_within hB.wf hw3 q fun ⟨_, hq, _⟩ ↦ by cases hq).trans (hsame q)
      -- The context at 4242.
      rcases st3 with ⟨d3, pc3⟩
      obtain rfl : pc3 = _ := hpc3
      have hs13 := hs12.of_same he3
      have hr3 : rspOf d3 = c.R := by
        show d3.regs.get64 .rsp = _
        rw [hm3.regs .rsp _ hrsp3]
        show (pick.envAt k gP st'.data).base 0 + BitVec.ofInt 64 8 = c.R
        rw [(PutKit.base_rs (k := k) (B := pick) (rest := [(65, 4)]) rfl).1, hgP'.base]
        exact BitVec.sub_add_cancel _ _
      have hdf3 : d3.df = false := hm3.df.trans (hm.df.trans PC.on.df)
      have hloc3 := AllocDyn.locals_keep HF (d := d2.dmem) (d' := d3.dmem) (B := fun _ ↦ False)
        (fun p _ _ ↦ he3 p) (fun _ _ h ↦ h) PC.locals
      have L23 := AllocDyn.locals2_keep HF (d := d2.dmem) (d' := d3.dmem) (B := fun _ ↦ False)
        (fun p _ _ ↦ he3 p) (fun _ _ h ↦ h) L2
      have PC3 : PieceCore (c.at σ2 h2 s' tb2 d3) :=
        PieceCore.at H.toPieceCore hs13 hr3 hdf3 hown2 hloc3
      have hm42 : sizes[e] < 2 ^ 32 := by simpa using wordAt_lt hsz2
      have hA4 : WordAt st'.data.dmem (gP 65 + BitVec.ofNat 64 0) 4 sizes[e] := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hP65]
        exact hsz2.of_agree fun i _ ↦ hsame _
      have hr12' : reg d3 .r12 = BitVec.ofNat 64 sizes[e] :=
        (hm3.regs .r12 _ hr12).trans (Arith.Put.load_word (E := pick.envAt k gP st'.data)
          (PutKit.base2 (k := k) (B := pick) (j := 65) (n := 4) rfl) hA4)
      have PP : Alloc.PathPre (c.at σ2 h2 s' tb2 d3) ptr sizes[e] nf :=
        { PC3 with
          r12 := by
            show ((reg d3 .r12).setWidth 32).toNat = sizes[e]
            rw [hr12', BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
            exact Nat.mod_eq_of_lt hm42
          locals2 := L23
          alloc := ⟨hptr2.of_agree fun i _ ↦ he3 _,
            (AllocDyn.word_keep HF hk (o := 524) (n := 4) (by decide)
              (fun j h1 h2 ↦ fun h ↦ h.elim (AllocDyn.dw_none HF (by omega) (by omega))
                (AllocDyn.slot_off HF (by omega))) H.nfW).of_agree fun i _ ↦ he3 _⟩ }
      have hsaved3 : ∀ r ∈ kept, reg d3 r = reg c.m0 r := fun r hr ↦ by
        simp only [kept, List.mem_singleton] at hr
        subst hr
        exact (hm3.regs .r15 _ h153).trans ((hB.fixed.regs .r15).trans (hsaved .r15 (by simp [kept])))
      have hkeep3 : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
          d3.dmem.get? p = c.m0.dmem.get? p := fun p hp hn ↦ (he3 p).trans (hkeep p hp hn)
      have harm3 : AllocKit.armE c.s c.fp nf ptr sel sizes =
          AllocKit.allocE s' c.fp nf ptr sizes[e] := by
        rw [harm2, List.getElem?_eq_getElem hlt']
      refine (Alloc.path_spec (c := c.at σ2 h2 s' tb2 d3) (hp.at H.sites hs13 hsr2 hroom2) hE hI hcs2 hO hG hSp PP).monoR
        fun st4 h4 ↦ ?_
      rcases h4 with ⟨hpc4, hfp, hnf, hN, hNF⟩ | ⟨hpc4, hfp, hEO⟩ | ⟨hpc4, hfp, hnf, hEO⟩ | h4
      · refine .inl ⟨hpc4, nf + sizes[e], _, ?_, HandlerNext.of_step HF hs13 hr3 hown2 hsaved3
          hkeep3 (fun p h ↦ .inl h) hN, hNF⟩
        refine harm3.trans ?_
        unfold AllocKit.allocE
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show c.fp + ptr < maxCells from hfp)),
          ite_eq_left_of_eq_true _ _ (eq_true hnf)]
        rfl
      · refine .inr (.inl ⟨9593, by simp [AllocKit.armExits], hpc4, .outOfMemory, 6, s', ?_,
          hrows2, ErrOut.of_step HF hs13 hr3 hown2 hsaved3 hkeep3 (fun p h ↦ .inl h) hEO
            fun eb h ↦ ErrAt.pos h.1.1⟩)
        refine harm3.trans ?_
        unfold AllocKit.allocE
        rw [ite_eq_right_of_eq_false _ _
          (eq_false (show ¬ c.fp + ptr < maxCells from Nat.not_lt.2 hfp))]
      · refine .inr (.inl ⟨9580, by simp [AllocKit.armExits], hpc4, .outOfMemory, 6, s', ?_,
          hrows2, ErrOut.of_step HF hs13 hr3 hown2 hsaved3 hkeep3 (fun p h ↦ .inl h) hEO
            fun eb h ↦ ErrAt.pos h.1⟩)
        refine harm3.trans ?_
        unfold AllocKit.allocE
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show c.fp + ptr < maxCells from hfp)),
          ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.2 hnf))]
      · exact .inr (.inr h4)
  · -- No logarithm: `NotAGPower(x)`.
    rw [at_s, ← maxCells_eq] at hnone hend
    -- Generalize a concrete `gLogBelow` result before using its machine: the kernel evaluates `.2`.
    have hnone' : ((GetKit.so (X c ptr sel)).gLogBelow x maxCells).1 = none := hnone
    generalize hq : (GetKit.so (X c ptr sel)).gLogBelow x maxCells = q at hend
    obtain ⟨o, s2⟩ := q
    change GLog.GLogEnd _ _ s2 d2 at hend
    have hsr2 : SegMem.SameRanges c.s s2 := by
      have := SegMem.gLogBelow_ranges (GetKit.so (X c ptr sel)) x maxCells
      rw [hq] at this
      exact hsr1.trans this
    have hown2 := hsr2.1
    have hroom2 : Room ρ s2 1 1 := by
      have := hroom1.uses (n := 1) (k := 0) (r := 1) (j := 0) (gLogBelow_uses (GetKit.so (X c ptr sel)) x maxCells)
      rw [hq] at this
      exact this
    have hrows2 : s2.seg.rows = c.s.seg.rows := by
      have := gLogBelow_rows (GetKit.so (X c ptr sel)) x maxCells
      rw [hq] at this
      exact this.trans hrows1
    obtain ⟨σ2, h2, tb2, hs12, PC, L2, hr2, hsaved, hkeep, -⟩ :=
      AllocDyn.after_copy H hs1 hown1 (AllocDyn.dw_copy HF).1 (AllocDyn.dw_copy HF).2 E1
        (cp := GLog.allocArm) (fun _ _ h ↦ h)
        (by simp [GLog.allocArm]) hend hown2
    have hpZ := hp.at H.sites hs12 hsr2 hroom2
    obtain rfl : pc2 = _ := hpc2
    have hM := AllocDyn.rs_at (k := k) (ptr := 0) (size := 0) PC.toHFrame PC.locals L2 (B := miss)
      rfl rfl rfl rfl rfl rfl rfl rfl
    have hg0 := PutKit.gE_gh (X := AllocDyn.X (c.at σ2 h2 s2 tb2 d2) 0 0) PC.toHFrame
      ObsKit.X_exOk
    refine hpZ.walk hM (On.fs hpZ rfl hM.p.1 hM.p.2 _) wMiss ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm1, -, hpc1⟩ := hl
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_missErr
    refine (err_from (z := c.at σ2 h2 s2 tb2 d2) hpZ hE PC (A := miss) (B := afterErr3) rfl rfl hM
      hM.p (fun _ ↦ rfl) PC.rsp PC.on.df (ObsKit.ogh hg0).prog hm1 hpc1 rfl hok hlim hcov hrsp hrdi hrcx hrsi htag rfl rfl
      rfl).bindR fun st2 h2 ↦ ?_
    rcases h2 with hA2 | h2
    · refine hpZ.walk hA2 (obs_cut hpZ hA2.p) wAfterErr3 ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      have hEO := err_exit PC.toHFrame (A := afterErr3) (E := exit9580) hA2 hm3 hpc3 ok_err3Exit.1 ok_err3Exit.2 rfl rfl rfl rfl
        rfl rfl
      exact .done _ (.inr (.inl ⟨9580, by simp [AllocKit.armExits], hpc3, .notAGPower x, 3, _,
        harm.trans (AllocKit.logThen_none hnone'), hrows2,
        ErrOut.of_step HF hs12 hr2 hown2 hsaved hkeep (fun p h ↦ h) hEO
          fun eb h ↦ ErrAt.pos h.1⟩))
    · exact .done _ (.inr (.inr h2))
  · exact .done _ (.inr (.inr h2))

/-- **`AllocArm`'s contract** (`AllocKit.ArmSpec`). -/
theorem arm_spec (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (hF : FindE ρ c.rt c.S) (H : Pre c nf) (hh : ArmAt c ptr sel sizes)
    (hrd : ∀ p : BitVec 64, WordAt c.m0.dmem (c.q + 24#64) 8 p.toNat → Reads ρ (InRange p (4 * sizes.length))) :
    AllocKit.ArmSpec ρ k c ptr sel nf sizes :=
  (to_glog hp hE hO hG H hh).bindR fun _ h ↦ h.elim (fun h ↦ .done _ h)
    fun ⟨hlt, hk1, hk2, hA⟩ ↦ glog_run hp hroom hE hI hcs hO hG hSp hF H hh hrd hlt hk1 hk2 hA

#guard_axioms arm_spec

end

end ProverX64V3Clmul.Execute.SegWalk.AllocArm
