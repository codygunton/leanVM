module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `MUL`'s back-solve (x86-64): `MulMid` across the observes' steps

Between their cuts `written(a)`, `written(b)` (`ObsAB`), `get(k)` and `get(c)` (`Get`) write,
beside the segment's machine, only their frame's `64(%rsp)` (`a`'s state code), `144(%rsp)` to
`176` and `472` (`backW`) and, at a call, the callee's stack and the return slot (`stepW`).
`MulMid.of_step` carries `MulMid` across a step of the machine with those writes (`Mid.of_step`);
the steps:

- `step_frame`: the frame's writes alone, the machine kept;
- `step_abandon`: those and `movb $1, 264(sa)`, to `s.abandon` (`SegHeld.abandonFoot`);
- `step_call`: the return slot and the frame's writes, then a callee's `SegCallPost`.

`MulMid.frame_word` keeps a frame word outside `backW`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_sub_of_le toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- The frame's bytes the observes write: a call's return slot (`R - 8`), `64(%rsp)` (`a`'s
state code), `144(%rsp)` to `176` (`k`'s lanes `1`, `2`; `c`'s lanes `0`, `1`), `472` (`c`'s
lane `2`). -/
def backW (c : OpCtx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64) 8 p ∨ InRange (c.R + 64#64) 4 p ∨ InRange (c.R + 144#64) 32 p ∨
    InRange (c.R + 472#64) 8 p

/-- What a step of the piece writes beside the machine: `backW`, a callee's stack and the return
slot (the `S + 8` bytes below `R`). -/
def stepW (c : OpCtx) (p : BitVec 64) : Prop :=
  InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ backW c p

end

/-! ## The frame's bytes -/

section

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {R sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **A frame byte is no read-only byte.** -/
theorem frame_not_ro {rt : Runtime} {S : Nat} {m : MachineData}
    (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) (hF : FrameOk σ d R sa h s pg pgt ga n gh tb)
    {p : BitVec 64} (hp : InRange (frameReg R).1 (frameReg R).2 p) : ¬ RoByte p := by
  have hnwF : NoWrap (frameReg R).1 (frameReg R).2 := hF.noWrap
  rintro (h | h | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
  · exact const_not_frame O.consts hF h hp
  · exact not_inRange_of_apart' hnwF O.vtable.1.2 hF.vtable.symm hp h
  · exact not_inRange_of_apart' hnwF (O.pool_solid (List.mem_append_left _ (List.mem_append_left _ hx))).1
      (hF.pools x (List.mem_append_left _ hx)).symm hp hin
  · exact not_inRange_of_apart' hnwF (O.pool_solid (List.mem_append_left _ (List.mem_append_right _ hx))).1
      (hF.pools x (List.mem_append_right _ hx)).symm hp hin
  · exact not_inRange_of_apart' hnwF (O.pool_solid (List.mem_append_right _ hx)).1
      (hF.segConsts x hx).symm hp hin

end

public section

variable [Host] {ρ : RunCfg} {c : OpCtx}

/-- The frame's numbers: `R - 8` to `R + 2800`, no wrap. -/
theorem frame_nums (H : OpPre c) : 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have hnw : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

/-- A byte of the frame by its address. -/
theorem in_frame (H : OpPre c) {p : BitVec 64} (h1 : c.R.toNat ≤ p.toNat + 8)
    (h2 : p.toNat < c.R.toNat + 2800) : InRange (frameReg c.R).1 (frameReg c.R).2 p :=
  FrameAddress.frame_of H.toHFrame (by omega) (by simp only [frameRegBytes]; omega)
    (frame_nums H).1

/-- `backW`'s bytes by their addresses. -/
theorem backW_nums (H : OpPre c) {p : BitVec 64} (hp : backW c p) :
    (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) ∨
    (c.R.toNat + 64 ≤ p.toNat ∧ p.toNat < c.R.toNat + 68) ∨
    (c.R.toNat + 144 ≤ p.toNat ∧ p.toNat < c.R.toNat + 176) ∨
      (c.R.toNat + 472 ≤ p.toNat ∧ p.toNat < c.R.toNat + 480) := by
  have hfn := frame_nums H
  rcases hp with hp | hp | hp | hp
  · have e : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hp
    exact .inl ⟨hp.1, by omega⟩
  · exact .inr <| .inl (by have := frame_in H.toHFrame (o := 64) (k := 4) (by decide) (by decide) hp; omega)
  · exact .inr <| .inr <| .inl
      (by have := frame_in H.toHFrame (o := 144) (k := 32) (by decide) (by decide) hp; omega)
  · exact .inr <| .inr <| .inr
      (by have := frame_in H.toHFrame (o := 472) (k := 8) (by decide) (by decide) hp; omega)

theorem backW_frame (H : OpPre c) {p : BitVec 64} (hp : backW c p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  have := frame_nums H
  rcases backW_nums H hp with h | h | h | h <;> exact in_frame H (by omega) (by omega)

omit [Host] in
theorem backW_fw (c : OpCtx) {p : BitVec 64} (hp : backW c p) : fw c p := by
  rcases hp with hp | hp | hp | hp
  · exact .inl hp
  · refine .inr ⟨(64, 16), by simp, ?_⟩
    unfold InRange at hp ⊢
    exact Nat.lt_of_lt_of_le hp (by decide)
  · exact .inr ⟨(144, 32), by simp, hp⟩
  · exact .inr ⟨(472, 8), by simp, hp⟩

/-- The callees' window by its addresses: `R - S - 8` to `R`. -/
theorem window_nums (H : OpPre c) {p : BitVec 64} :
    InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ↔
      c.R.toNat - (c.S + 8) ≤ p.toNat ∧ p.toNat < c.R.toNat := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := toNat_sub_of_le hT
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
  constructor <;> intro h <;> omega

/-- **A frame word outside `backW` is kept**, memory changed in the frame only at `backW`. -/
theorem frame_word (H : OpPre c) {d d' : DataMem}
    (hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ backW c p → d'.get? p = d.get? p)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800)
    (hsep : (o + n ≤ 64 ∨ 68 ≤ o) ∧ (o + n ≤ 144 ∨ 176 ≤ o) ∧ (o + n ≤ 472 ∨ 480 ≤ o))
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v := by
  obtain ⟨hnw, he, hin⟩ := frame_range H.toHFrame hn hon
  refine hw.of_agree fun i hi ↦ hfr _ (hin _ (inRange_off0 hi)) fun hg ↦ ?_
  have h1 := backW_nums H hg
  have h2 := frame_in H.toHFrame hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
  omega

/-- The frame's word at `R` (the segment's pointer) outside `backW`. -/
theorem frame_word0 (H : OpPre c) {d d' : DataMem}
    (hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ backW c p → d'.get? p = d.get? p)
    {v : Nat} (hw : WordAt d c.R 8 v) : WordAt d' c.R 8 v := by
  have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  rw [e] at hw ⊢
  exact frame_word H hfr (by decide) (by decide) (by decide) hw

/-! ## `MulMid` across a step -/

variable {aa ab ac : Nat} {s s' : SegMem GPow} {m m' : MachineData}

/-- **`Mid.step`'s facts**, its witnesses `σ1`, `h1`, `tb1` named. -/
def StepW (c : OpCtx) (s : SegMem GPow) (σ1 : RtState) (h1 : SegHdrs) (tb1 : Option GPowHdr)
    (m : MachineData) : Prop :=
  SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1 c.m0 m ∧
    RowsAt σ1 m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m ∧
    FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 ∧
    (∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) ∧ RowsOff c h1 s tb1

/-- **`MulMid` across a step of the machine** from `Mid.step`'s witnesses, whose own writes are
`stepW`'s, keeping the piece's fields (`Keeps`): RSP `R`, the direction flag clear, R12, RBP
and R15 kept, the frame's bytes outside `backW` kept. -/
theorem MulMid.of_step (H : OpPre c) (M : MulMid c aa ab ac s m) {σ1 σ2 : RtState}
    {h1 h2 : SegHdrs} {tb1 tb2 : Option GPowHdr} (hw : StepW c s σ1 h1 tb1 m)
    {W : BitVec 64 → Prop}
    (hst : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (hWs : ∀ p, W p → stepW c p)
    (hK : Keeps s s') (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ backW c p →
      m'.dmem.get? p = m.dmem.get? p)
    (h12 : reg m' .r12 = reg m .r12) (hbp : reg m' .rbp = reg m .rbp)
    (h15 : reg m' .r15 = reg m .r15) :
    MulMid c aa ab ac s' m' := by
  obtain ⟨hs0, hra, hOn, hF, hlk, hro⟩ := hw
  have hrsp0 : rspOf m = c.R := M.rsp
  have hR0 : rspOf c.m0 = c.R := M.entry.1
  have hfn := frame_nums H
  have hT := hOn.rt.1.1
  rw [hrsp0] at hT
  have eW : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
    toNat_sub_of_le hT
  have hW : ∀ p, W p → scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p) := fun p hp ↦ by
    rcases hWs p hp with h | h
    · refine .inl ?_
      unfold scratchRet
      rw [hR0, ProverX64V3Clmul.Runtime.inRange_iff (by rw [eW]; omega), eW]
      rw [window_nums H] at h
      omega
    · refine .inr ⟨backW_frame H h, fun hr ↦ ?_⟩
      have e : (c.R + 1152#64).toNat = c.R.toNat + 1152 := toNat_add_of_lt (by omega)
      have hr := rowsArea_wide hr
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hr
      have := backW_nums H h
      omega
  have hWro : ∀ p, W p → ¬ RoByte p := fun p hp hro' ↦ by
    rcases hWs p hp with h | h
    · obtain ⟨x, hin, -, ⟨hnw, hap, -⟩, -⟩ := hOn.ro hro'
      have hst' := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hOn.rt.1
      refine not_inRange_of_apart' hnw hst' hap hin ?_
      rw [hrsp0, ProverX64V3Clmul.Runtime.inRange_iff (by rw [eW]; omega), eW]
      rw [window_nums H] at h
      omega
    · exact frame_not_ro hOn hF (backW_frame H h) hro'
  have hmid := Mid.of_step M.toMid hs0 hra hOn hF hlk hro hst hW hWro hK.own hK.rows hrsp hdf
    h15 (fun p hp hfw ↦ hfr p hp fun hg ↦ hfw (backW_fw c hg))
    (frame_word H hfr (by decide) (by decide) (by decide) M.acW)
    (frame_word H hfr (by decide) (by decide) (by decide) M.acW48)
    (frame_word H hfr (by decide) (by decide) (by decide) M.tag)
    (frame_word0 H hfr M.segW)
    (frame_word H hfr (by decide) (by decide) (by decide) M.pendW)
    (frame_word H hfr (by decide) (by decide) (by decide) M.fixW)
  exact { hmid with
    aaW := frame_word H hfr (by decide) (by decide) (by decide) M.aaW
    abW := frame_word H hfr (by decide) (by decide) (by decide) M.abW
    r12 := by rw [h12]; exact M.r12
    rbp := by rw [hbp]; exact M.rbp
    aaLt := M.aaLt
    abLt := M.abLt
    nbump := hK.nbump.trans M.nbump
    fit := hK.fit M.fit }

/-! ## The steps -/

variable {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

/-- **The frame's writes alone**: a step to the same machine. -/
theorem step_frame (H : OpPre c)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (backW c)) :
    SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 (backW c) σ1 h1 s tb1 m m' :=
  SegStep.of_writes (X := backW c) hOn.rt.2.1 hOn.rt.2.2.1 hOn.rt.2.2.2.2.1 hOn.held.live hk hs
    (fun _ hp ↦ .inr hp)
    (fun p hp ↦ hF.notOwned p ⟨_, List.mem_singleton_self _, backW_frame H hp⟩)
    (fun l hl i hi hp ↦ hF.got l hl i hi (backW_frame H hp))
    (hOn.held.agree hk fun p hp ↦ hs p fun hq ↦ foot_not_frame hOn.held hF hp (backW_frame H hq))
    rfl fun _ hp ↦ mapped_byte hF.mapped (backW_frame H hp)

/-- A byte of the frame is data memory, not the runtime's, in none of the segment's blocks. -/
theorem frame_byte (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) :
    (m.dmem.get? p).isSome ∧ ¬ σ1.own p ∧ ¬ InRegions h1.blocks p :=
  ⟨mapped_byte hF.mapped hp, hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩,
    fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart' hF.noWrap (hOn.held.disj.1 b (mem_segRegions hb))
      (hF.seg b (mem_segRegions hb)) hp hpb⟩

/-- **A call from a cut**: the frame's writes up to the call (`backW`, the return slot among them),
then the callee's `SegCallPost` (its stack `c.S` bytes below `R - 8`): one step, its writes
`stepW`'s. -/
theorem step_call (hFu : ρ.Full) (hIn : HIn ρ c.toHCtx) (H : OpPre c) (M : MulMid c aa ab ac s m) (hw : StepW c s σ1 h1 tb1 m)
    {m1 m2 : MachineData} (hk : Kept m.dmem m1.dmem) (hs : SameOutside m.dmem m1.dmem (backW c))
    (hr1 : rspOf m1 = c.R - 8#64)
    {s' : SegMem GPow} {ret : SegHdrs → MachineData → Prop}
    (hpost : SegCallPost c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 s' (fun _ ↦ False)
      ret m1 m2) :
    ∃ W σ2 h2 tb2, SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s'
      tb2 m m2 ∧ (∀ p, W p → stepW c p) ∧ Saved m1 m2 ∧ m2.df = false ∧ ret h2 m2 := by
  obtain ⟨-, -, hOn, hF, -, -⟩ := hw
  have hrsp0 : rspOf m = c.R := M.rsp
  have hfn := frame_nums H
  have hT := hOn.rt.1.1
  rw [hrsp0] at hT
  have hs1 := step_frame H hOn hF hk hs
  obtain ⟨σ2, h2, tb2, hsv, hdf2, hs2, hret⟩ := SegStep.of_post hpost
  have hkc : Kept m1.dmem m2.dmem := by
    obtain ⟨-, -, σ', h', tb', hrt, -⟩ := hpost
    exact hFu.kept (hIn.rt ▸ hs1.frame.2.1) (hIn.rt ▸ hrt.2.1) hrt.2.2.1 (G := InRegions h1.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hs1.held.live b hb).1, hin⟩) hrt.1.2
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
  have eS : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [toNat_sub_of_le (by rw [e8]; omega), e8]
  have eW : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
    toNat_sub_of_le hT
  refine ⟨_, σ2, h2, tb2, SegStep.trans hOn.rt.2.2.1 hOn.held.live hs1 hs2 rfl fun p h1' h2' ↦ ?_,
    fun p hp ↦ ?_, ⟨hsv, hkc⟩, hdf2, hret⟩
  · -- a byte of `m`'s window off the call's: the 8 at `R`, the frame's
    unfold scratchRet at h1' h2'
    rw [hrsp0, ProverX64V3Clmul.Runtime.inRange_iff (by rw [eW]; omega), eW] at h1'
    rw [hr1, ProverX64V3Clmul.Runtime.inRange_iff (by rw [eS]; omega), eS] at h2'
    exact frame_byte hOn hF (in_frame H (by omega) (by omega))
  · rcases hp with hp | hp | hp
    · exact .inr hp
    · unfold scratch at hp
      rw [hr1, ProverX64V3Clmul.Runtime.inRange_iff (by rw [eS]; omega), eS] at hp
      exact .inl ((window_nums H).2 (by omega))
    · exact hp.elim

end

/-! ## Giving up -/

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The abandoned flag set** (`movb $1, 264(sa)`), memory on the footprint changed only in that
byte: the machine given up on. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.abandonFoot (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 264#64) 1 p →
      d'.get? p = d.get? p)
    (h1 : d'.get? (sa + 264#64) = some 1) :
    SegHeld σ d' sa h s.abandon pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hseg : ∀ p, InRange sa segBytes p → Foot sa h s pg pgt ga n gh tb p := fun p hp ↦
    .inl ⟨_, List.mem_cons_self, hp⟩
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 264 ∨ 265 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (hseg p (inRange_of_off hnwS hk' hp))
      (not_both_off hnwS (o := o) (o' := 264) (k' := 1) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H.scalars hk (fun p hf hp ↦ hag p hf fun h' ↦ hp ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hout 248 8 (by decide) (by decide)),
      WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      by simpa [SegMem.abandon] using wordAt1_of h1,
      WordAt.of_agree sc.nbump (hout 265 1 (by decide) (by decide))⟩
  have hb : sa + 264#64 = (sa + 248#64) + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc]; rfl
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [toNat_add_of_lt (i := 248) (by omega)]; omega
  rw [hb] at h'
  exact inRange_of_off hnw (by decide) h'

end

public section

variable [Host] {ρ : RunCfg} {c : OpCtx} {s : SegMem GPow} {m m' : MachineData} {σ1 : RtState} {h1 : SegHdrs}
  {tb1 : Option GPowHdr}

/-- **The frame's writes and `movb $1, 264(sa)`**: a step to `s.abandon`. -/
theorem step_abandon (H : OpPre c)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun p ↦ backW c p ∨ InRange (c.sa + 264#64) 1 p)
    (hflag : m'.dmem.get? (c.sa + 264#64) = some 1) :
    SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 (backW c) σ1 h1 s.abandon tb1
      m m' := by
  have hnwS : NoWrap c.sa segBytes := hOn.held.disj.1 _ List.mem_cons_self
  have hseg : ∀ p, InRange (c.sa + 264#64) 1 p → InRange c.sa segBytes p := fun p hp ↦
    inRange_of_off (o := 264) (k := 1) hnwS (by decide) hp
  refine SegStep.of_writes hOn.rt.2.1 hOn.rt.2.2.1 hOn.rt.2.2.2.2.1 hOn.held.live hk hs
    (fun p hp ↦ hp.elim .inr fun h ↦ .inl (.inl (hseg p h)))
    (fun p hp ↦ hp.elim (fun h ↦ hF.notOwned p ⟨_, List.mem_singleton_self _, backW_frame H h⟩)
      fun h ↦ hOn.held.notOwned p ⟨_, List.mem_cons_self, hseg p h⟩)
    (fun l hl i hi hp ↦ hp.elim (fun h ↦ hF.got l hl i hi (backW_frame H h))
      fun h ↦ hOn.held.got _ List.mem_cons_self l hl i hi (hseg _ h))
    (hOn.held.abandonFoot hk (fun p hp hn ↦ hs p fun hq ↦ hq.elim
      (fun hq ↦ foot_not_frame hOn.held hF hp (backW_frame H hq)) hn) hflag) rfl
    fun p hp ↦ hp.elim (fun h ↦ mapped_byte hF.mapped (backW_frame H h))
      fun h ↦ mapped_byte (hOn.held.mapped _ List.mem_cons_self) (hseg p h)

end


/-! ## A frame byte a step does not write -/

section
variable [Kraken.Labels] {rt : Runtime} {S' : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}
  {R : BitVec 64} {d0 : DataMem}

/-- **A frame byte a step does not write is kept.** -/
theorem frame_kept
    (hs : SegStep rt S' σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (H : SegHeld σ m.dmem sa h s pg pgt ga n gh tb)
    (hF : FrameOk σ d0 R sa h s pg pgt ga n gh tb) {p : BitVec 64}
    (hp : InRange (frameReg R).1 (frameReg R).2 p) (hmp : (m.dmem.get? p).isSome)
    (hW : ¬ W p) : m'.dmem.get? p = m.dmem.get? p := by
  have hnwTb : ∀ x, tb = some x → ∀ q ∈ x.blocks babyTable, NoWrap q.1 q.2 := fun x hx q hq ↦ by
    have ht := H.table
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq)
  exact hs.byte_kept H hmp (hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
    (fun r' hr' hpr ↦ not_inRange_of_apart' hF.noWrap (H.disj.1 r' hr') (hF.seg r' hr') hp hpr)
    (not_inRange_of_apart' hF.noWrap H.table.2.1 (hF.table _ (List.mem_singleton_self _)).1 hp)
    (fun x hx ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' hF.noWrap (hnwTb x hx q hq)
      ((hF.table _ (List.mem_singleton_self _)).2 x hx q hq) hp hpq) hW

end

/-! ## A full overlay bucket's cell -/

section

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **A full overlay bucket's cell lies in the overlay's block**, one of the segment's. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.overCell_in
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i : Nat}
    (hi : i ≤ h.x.over.mask) (hf : (h.x.over.ctrl i).toNat < 0x80) :
    ∃ b ∈ h.blocks, ∃ o, o + 32 ≤ b.2 ∧ bucketAt h.x.overCtrl i + 8#64 = b.1 + BitVec.ofNat 64 o := by
  have hF := H.full
  obtain ⟨g, hg, hgm, hgi, hgc, hgk, -, mp, hrep, hiff⟩ := hF.overGen
  have hm0 : h.x.over.mask ≠ 0 := fun h0 ↦ by
    have e := (hrep.empty (by rw [hgm]; exact h0)).2.2 i (by omega)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  have hblk : overBlock h = [(h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16)] :=
    block_of_dvd (show 48 % 16 = 0 by decide) hm0
  have hmem : (h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16) ∈ h.blocks := by
    rw [blocks_over, hblk]; simp
  refine ⟨_, hmem, 48 * (h.x.over.mask - i) + 8, by dsimp only; omega, ?_⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bucket_off hi]

end

/-! ## `MulMid` across a leaf -/

public section

variable [Host] {ρ : RunCfg} {c : OpCtx} {aa ab ac : Nat} {s : SegMem GPow} {m m' m1 : MachineData}

/-- **The frame's writes alone** (`backW`): `MulMid` kept. -/
theorem MulMid.frame (H : OpPre c) (M : MulMid c aa ab ac s m) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (backW c)) (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (h12 : reg m' .r12 = reg m .r12) (hbp : reg m' .rbp = reg m .rbp)
    (h15 : reg m' .r15 = reg m .r15) : MulMid c aa ab ac s m' := by
  obtain ⟨σ1, h1, tb1, hw⟩ := M.step
  exact MulMid.of_step H M hw (step_frame H hw.2.2.1 hw.2.2.2.1 hk hs) (fun _ hp ↦ .inr hp)
    (Keeps.refl s) hrsp hdf (fun p _ hp ↦ hs p hp) h12 hbp h15

/-- **The frame's writes and `movb $1, 264(sa)`**: `MulMid` at `s.abandon`. -/
theorem MulMid.abandon (H : OpPre c) (M : MulMid c aa ab ac s m) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun p ↦ backW c p ∨ InRange (c.sa + 264#64) 1 p)
    (hflag : m'.dmem.get? (c.sa + 264#64) = some 1) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (h12 : reg m' .r12 = reg m .r12) (hbp : reg m' .rbp = reg m .rbp)
    (h15 : reg m' .r15 = reg m .r15) : MulMid c aa ab ac s.abandon m' := by
  obtain ⟨σ1, h1, tb1, hw⟩ := M.step
  have hOn := hw.2.2.1
  have hF := hw.2.2.2.1
  refine MulMid.of_step H M hw (step_abandon H hOn hF hk hs hflag) (fun _ hp ↦ .inr hp)
    (keeps_abandon s) hrsp hdf (fun p hpF hb ↦ hs p fun h ↦ h.elim hb fun h2 ↦ ?_) h12 hbp h15
  have hnwS : NoWrap c.sa segBytes := hOn.held.disj.1 _ List.mem_cons_self
  exact not_inRange_of_apart' hF.noWrap hnwS (hF.seg _ List.mem_cons_self) hpF
    (inRange_of_off (o := 264) (k := 1) hnwS (by decide) h2)

/-- **An event pushed into the events' room** (the capacity `cap` at `0(sa)`, the pointer `ptr`
at `8(sa)`): memory changed only in the length (`16(sa)`), which holds the length plus one, and
the new element, which holds the event: `MulMid` at `s.event e`. -/
theorem MulMid.event (H : OpPre c) (M : MulMid c aa ab ac s m) (hk : Kept m.dmem m'.dmem)
    {e : ProverAsm.Model.Segments.Event} {cap ptr : Nat}
    (hcap : WordAt m.dmem c.sa 8 cap) (hptr : WordAt m.dmem (c.sa + 8#64) 8 ptr)
    (hlt : s.seg.events.size < cap)
    (hs : SameOutside m.dmem m'.dmem fun p ↦ InRange (c.sa + 16#64) 8 p ∨
      InRange (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) 32 p)
    (hlen : WordAt m'.dmem (c.sa + 16#64) 8 (s.seg.events.size + 1))
    (he : EventAt m'.dmem (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (32 * s.seg.events.size)) e)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (h12 : reg m' .r12 = reg m .r12)
    (hbp : reg m' .rbp = reg m .rbp) (h15 : reg m' .r15 = reg m .r15) :
    MulMid c aa ab ac (s.event e) m' := by
  obtain ⟨σ1, h1, tb1, hw⟩ := M.step
  have hOn := hw.2.2.1
  have hF := hw.2.2.2.1
  have hv := hOn.held.full.seg.events
  have ecap : h1.x.events.cap.toNat = cap := hv.1.2.symm.trans hcap.2
  have eptr : h1.x.events.ptr = BitVec.ofNat 64 ptr := by
    have e1 : h1.x.events.ptr.toNat = ptr := hv.2.1.2.symm.trans hptr.2
    apply BitVec.eq_of_toNat_eq
    rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (e1 ▸ h1.x.events.ptr.isLt)]
  have hlt' : s.seg.events.size < h1.x.events.cap.toNat := ecap ▸ hlt
  rw [← eptr] at hs he
  refine MulMid.of_step H M hw (event_step (W := fun _ ↦ False) hOn hk hlt' hs hlen he)
    (fun _ h ↦ h.elim) (keeps_event s e) hrsp hdf (fun p hpF hnb ↦ hs p fun h ↦ ?_) h12 hbp h15
  have hnwS : NoWrap c.sa segBytes := hOn.held.disj.1 _ List.mem_cons_self
  rcases h with h | h
  · exact not_inRange_of_apart' hF.noWrap hnwS (hF.seg _ List.mem_cons_self) hpF
      (inRange_of_off (o := 16) (k := 8) hnwS (by decide) h)
  · obtain ⟨b, hb, hpb⟩ := event_slot_in hOn.held hlt' h
    exact not_inRange_of_apart' hF.noWrap (hOn.held.disj.1 b (mem_segRegions hb))
      (hF.seg b (mem_segRegions hb)) hpF hpb

/-! ## The observes' calls -/

/-- The frame's bytes are the same at `m1` and `m2`. -/
@[expose] def FrameSame (c : OpCtx) (m1 m2 : MachineData) : Prop :=
  ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → m2.dmem.get? p = m1.dmem.get? p

omit [Host] in
/-- **The 32 bytes at `a` lie in a block of the tables** that hold `s` at `d`, the handler's g-power table kept. -/
@[expose] def InBlock [Kraken.Labels] (c : OpCtx) (s : SegMem GPow) (d : MachineData) (a : BitVec 64) : Prop :=
  ∃ σ h tb, c.rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ SegHeld σ d.dmem c.sa h s c.pg c.pgt c.ga c.n c.gh tb ∧ s.mem.g = c.s.mem.g ∧
    ∃ b ∈ h.blocks, ∃ o, o + 32 ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 o

omit [Host] in
theorem InBlock.of_same [Kraken.Labels] {d d' : MachineData} {a : BitVec 64} (h : InBlock c s d a) (he : ∀ p, d'.dmem.get? p = d.dmem.get? p) : InBlock c s d' a := by
  obtain ⟨σ, hd, tb, hinv, hla, H, hg, hb⟩ := h
  have hk : Kept d.dmem d'.dmem := fun p hp ↦ by rw [he]; exact hp
  exact ⟨σ, hd, tb, c.rt.inv_frame σ _ _ hinv fun p _ ↦ he p, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, H.agree hk fun p _ ↦ he p, hg, hb⟩

/-- **After `Segment::over(x)`**, called at `m1`: `MulMid` at the slot's machine, RAX the cell's
place (32 bytes of a block, not wrapping, apart from the frame and the segment) holding the slot's cell,
the callee-saved registers and the frame kept. -/
@[expose] def OverRet (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow) (x : Nat) (m1 m2 : MachineData) :
    Prop :=
  MulMid c aa ab ac (s.slot x).2 m2 ∧ CellAt m2.dmem (reg m2 .rax) (s.slot x).1 ∧ Saved m1 m2 ∧
    FrameSame c m1 m2 ∧ NoWrap (reg m2 .rax) 32 ∧
    Apart (frameReg c.R).1 (frameReg c.R).2 (reg m2 .rax) 32 ∧ Apart c.sa 272 (reg m2 .rax) 32 ∧ InBlock c (s.slot x).2 m2 (reg m2 .rax)

/-- **After `grow_one<Event>`**, called at `m1`: `MulMid` at the same machine with room for one
more event (the capacity at `0(sa)`), the callee-saved registers and the frame kept. -/
@[expose] def GrowRet (c : OpCtx) (aa ab ac : Nat) (s : SegMem GPow) (m1 m2 : MachineData) : Prop :=
  MulMid c aa ab ac s m2 ∧ Saved m1 m2 ∧ FrameSame c m1 m2 ∧
    ∃ cap, WordAt m2.dmem c.sa 8 cap ∧ s.seg.events.size < cap

/-- A frame byte is no callee's stack byte, nor a byte the step writes outside `backW`. -/
theorem frame_not_scratch (H : OpPre c) (hr1 : rspOf m1 = c.R - 8#64) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : ¬ scratch m1 c.S p := by
  have hfn := frame_nums H
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
  have eS : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [toNat_sub_of_le (by rw [e8]; omega), e8]
  have hnw : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [e8] at hnw
  have hp' := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
  unfold frameReg frameRegBytes at hp'
  dsimp only at hp'
  rw [e8] at hp'
  intro hs
  unfold scratch at hs
  rw [hr1, ProverX64V3Clmul.Runtime.inRange_iff (by rw [eS]; omega), eS] at hs
  omega

/-- A frame byte off `backW` is no byte a call's step writes (`stepW`). -/
theorem frame_not_stepW (H : OpPre c) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hb : ¬ backW c p) : ¬ stepW c p := by
  rintro (h | h)
  · refine hb (.inl ?_)
    have hfn := frame_nums H
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
    have hnw : NoWrap (frameReg c.R).1 (frameReg c.R).2 := H.frame.noWrap
    unfold NoWrap frameReg frameRegBytes at hnw
    dsimp only at hnw
    rw [e8] at hnw
    have hp' := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
    unfold frameReg frameRegBytes at hp'
    dsimp only at hp'
    rw [e8] at hp'
    rw [window_nums H] at h
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · exact hb h

/-- **A callee's call from a cut**: the machine `m` at the cut, `m1` at the call (RSP `R - 8`,
memory changed only in `backW`), the callee's `SegCallPost` to `s'`: `MulMid` at `s'` (`Keeps`),
the frame kept from `m1`, and the step's tables. -/
theorem MulMid.call (hFu : ρ.Full) (hIn : HIn ρ c.toHCtx) (H : OpPre c) (M : MulMid c aa ab ac s m) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} (hw : StepW c s σ1 h1 tb1 m) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (backW c)) (hr1 : rspOf m1 = c.R - 8#64)
    (hdf1 : m1.df = false) (h12 : reg m1 .r12 = reg m .r12) (hbp : reg m1 .rbp = reg m .rbp)
    (h15 : reg m1 .r15 = reg m .r15) {s' : SegMem GPow} {ret : SegHdrs → MachineData → Prop}
    {m2 : MachineData}
    (hpost : SegCallPost c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 s' (fun _ ↦ False)
      ret m1 m2)
    (hrsp2 : rspOf m2 = rspOf m1 + 8#64) (hK : Keeps s s') :
    MulMid c aa ab ac s' m2 ∧ Saved m1 m2 ∧ FrameSame c m1 m2 ∧
      ∃ σ2 h2 tb2, SegHeld σ2 m2.dmem c.sa h2 s' c.pg c.pgt c.ga c.n c.gh tb2 ∧
        FrameOk σ2 m2.dmem c.R c.sa h2 s' c.pg c.pgt c.ga c.n c.gh tb2 ∧
        (c.rt.Inv σ2 m2.dmem ∧ LiveApart σ2 m2.dmem ∧ s'.mem.g = c.s.mem.g) ∧ ret h2 m2 := by
  have hOn := hw.2.2.1
  have hF := hw.2.2.2.1
  obtain ⟨W, σ2, h2, tb2, hst, hWs, hsv, hdf2, hret⟩ := step_call hFu hIn H M hw hk hs hr1 hpost
  have hR : rspOf m2 = c.R := by rw [hrsp2, hr1, BitVec.sub_add_cancel]
  -- The callee's own step, from `m1`.
  obtain ⟨σ', h', tb', -, -, hst1, -⟩ := SegStep.of_post hpost
  have hpre : SegCallPre c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m1 :=
    SegOn.call hOn hF M.rsp M.align hr1 hdf1 hk
      (fun p hp ↦ hs p fun hb ↦ hp (backW_frame H hb))
  have hsame : FrameSame c m1 m2 := fun p hp ↦
    frame_kept hst1 hpre.held hF hp (hk _ (mapped_byte hF.mapped hp))
      fun h ↦ h.elim (frame_not_scratch H hr1 hp) id
  -- The frame's bytes off `backW`, from `m`.
  have hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ backW c p →
      m2.dmem.get? p = m.dmem.get? p := fun p hp hb ↦
    (hsame p hp).trans (hs p hb)
  refine ⟨MulMid.of_step H M hw hst hWs hK hR hdf2 hfr
      ((hsv.1 .r12 rfl).trans h12) ((hsv.1 .rbp rfl).trans hbp) ((hsv.1 .r15 rfl).trans h15),
      hsv, hsame,
    σ2, h2, tb2, hst.held, (FrameOk.of_step hOn hF hw.2.2.2.2.1 hst).1, ⟨hst.frame.2.1, hst.frame.2.2.1, hst.g.trans hw.1.g⟩, hret⟩

/-- **`Segment::over(x)` from a cut**, `x` not own: it returns with `OverRet`, or it stops. -/
theorem MulMid.over (hFu : ρ.Full) (hIn : HIn ρ c.toHCtx) (hsr : SegMem.SameRanges c.s s) (hO : OverE ρ c.rt c.S) (H : OpPre c) (M : MulMid c aa ab ac s m)
    (hk : Kept m.dmem m1.dmem) (hs : SameOutside m.dmem m1.dmem (backW c))
    (hr1 : rspOf m1 = c.R - 8#64) (hdf1 : m1.df = false) (h12 : reg m1 .r12 = reg m .r12)
    (hbp : reg m1 .rbp = reg m .rbp) (h15 : reg m1 .r15 = reg m .r15) {x : Nat}
    (hx : s.own x = false)
    (hrdi : reg m1 .rdi = c.sa) (hrsi : u32Arg m1 .rsi = x) :
    Eventually ρ.tr (fun st ↦ (st.pc = retOf m1 ∧
      rspOf st.data = rspOf m1 + 8#64 ∧ OverRet c aa ab ac s x m1 st.data) ∨ ρ.Stp st)
      ⟨m1, Kraken.label! overLabel⟩ := by
  obtain ⟨σ1, h1, tb1, hw⟩ := M.step
  have hOn := hw.2.2.1
  have hF := hw.2.2.2.1
  have hpre : SegCallPre c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m1 :=
    SegOn.call hOn hF M.rsp M.align hr1 hdf1 hk
      (fun p hp ↦ hs p fun hb ↦ hp (backW_frame H hb))
  refine (hO σ1 h1 s c.pg c.pgt c.ga c.n c.gh tb1 m1 (by
      dsimp only
      rw [hrdi]
      exact ⟨hpre, hIn.segIn hr1 hsr.1 hsr.reads hw.1.g hw.1.empty⟩)).monoR
    fun st hst ↦ hst.imp (fun ⟨hpc, hrsp2, hpost⟩ ↦ ⟨hpc, hrsp2, ?_⟩) id
  simp only [hrdi, hrsi] at hpost
  have hsl : s.slot x = s.over x := slot_over_eq hx
  obtain ⟨M2, hsv, hsame, σ2, h2, tb2, hH2, hF2, ⟨hinv, hla, hg⟩, i, hi, hf, -, hrax, hcell⟩ :=
    MulMid.call hFu hIn H M hw hk hs hr1 hdf1 h12 hbp h15 hpost hrsp2 (keeps_over hx)
  obtain ⟨b, hb, o, ho, heq⟩ := hH2.overCell_in hi hf
  have hbR := mem_segRegions (sa := c.sa) (ga := c.ga) (pgt := c.pgt) (n := c.n) (pg := c.pg)
    (gh := c.gh) (t := ((s.over x).2).mem.g) hb
  have hnwb : NoWrap b.1 b.2 := hH2.disj.1 _ hbR
  unfold NoWrap at hnwb
  have e : (reg st.data .rax).toNat = b.1.toNat + o := by
    rw [hrax, heq, toNat_add_of_lt (by omega)]
  have hap : ∀ a n, Apart a n b.1 b.2 → Apart a n (reg st.data .rax) 32 := by
    intro a n hab
    unfold Apart at hab ⊢
    omega
  unfold OverRet
  rw [hsl]
  exact ⟨M2, hcell, hsv, hsame, by unfold NoWrap; omega, hap _ _ (hF2.seg _ hbR),
    hap _ _ ((List.pairwise_cons.1 hH2.disj.2).1 _ (by simp [hb])), σ2, h2, tb2, hinv, hla, hH2, hg, b, hb, o, ho, hrax.trans heq⟩

/-- **`grow_one<Event>` from a cut** (RDI the segment, its events' `RawVecInner`): it returns with
`GrowRet`, or it stops. `hcap`: the events' `Vec` is full; `hroom`: the segment's lists have room. -/
theorem MulMid.grow {align : Nat} (hFu : ρ.Full) (hIn : HIn ρ c.toHCtx)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align c.rt c.S)
    (hroom : Room ρ s 1 1) (H : OpPre c) (M : MulMid c aa ab ac s m) (hcap : WordAt m.dmem c.sa 8 s.seg.events.size)
    (hk : Kept m.dmem m1.dmem) (hs : SameOutside m.dmem m1.dmem (backW c))
    (hr1 : rspOf m1 = c.R - 8#64) (hdf1 : m1.df = false) (h12 : reg m1 .r12 = reg m .r12)
    (hbp : reg m1 .rbp = reg m .rbp) (h15 : reg m1 .r15 = reg m .r15) (hrdi : reg m1 .rdi = c.sa) :
    Eventually ρ.tr (fun st ↦ (st.pc = retOf m1 ∧
      rspOf st.data = rspOf m1 + 8#64 ∧ GrowRet c aa ab ac s m1 st.data) ∨ ρ.Stp st)
      ⟨m1, Kraken.label! ProverAsm.Statement.RawVec.eventGrowOneSym⟩ := by
  obtain ⟨σ1, h1, tb1, hw⟩ := M.step
  have hOn := hw.2.2.1
  have hF := hw.2.2.2.1
  have hpre : SegCallPre c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m1 :=
    SegOn.call hOn hF M.rsp M.align hr1 hdf1 hk
      (fun p hp ↦ hs p fun hb ↦ hp (backW_frame H hb))
  refine (growVec_seg .events hG σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m1
    ⟨⟨hpre, by rw [hrdi]; exact (BitVec.add_zero _).symm⟩, hIn.growIn (hOn.held.disj.1 _ List.mem_cons_self) hr1 .events
      (by rw [hrdi]; exact (BitVec.add_zero _).symm) hpre.toSegOn hw.1.g
        (hroom.eventsFit (n := 0) rfl (hOn.held.full.seg.events.1.2.symm.trans hcap.2))⟩).monoR
    fun st hst ↦ hst.imp (fun ⟨hpc, hrsp2, hpost⟩ ↦ ⟨hpc, hrsp2, ?_⟩) id
  obtain ⟨M2, hsv, hsame, σ2, h2, tb2, hH2, -, -, y, rfl, -, hlt⟩ :=
    MulMid.call hFu hIn H M hw hk hs hr1 hdf1 h12 hbp h15 hpost hrsp2 (Keeps.refl s)
  exact ⟨M2, hsv, hsame, y.cap.toNat, hH2.full.seg.events.1, hlt⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
