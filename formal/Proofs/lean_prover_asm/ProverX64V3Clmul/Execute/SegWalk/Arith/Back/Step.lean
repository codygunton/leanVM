module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Slot
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call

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
open ProverAsm.Model.Hints (GPow)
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

variable [Host] {c : OpCtx}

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
`stepW`'s, keeping the piece's fields (`Keeps`): RSP `R`, the direction flag clear, R12 and RBP
kept, the frame's bytes outside `backW` kept. -/
theorem MulMid.of_step (H : OpPre c) (M : MulMid c aa ab ac s m) {σ1 σ2 : RtState}
    {h1 h2 : SegHdrs} {tb1 tb2 : Option GPowHdr} (hw : StepW c s σ1 h1 tb1 m)
    {W : BitVec 64 → Prop}
    (hst : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (hWs : ∀ p, W p → stepW c p)
    (hK : Keeps s s') (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hfr : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ backW c p →
      m'.dmem.get? p = m.dmem.get? p)
    (h12 : reg m' .r12 = reg m .r12) (hbp : reg m' .rbp = reg m .rbp) :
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
      rw [rowsArea, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hr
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
    (fun p hp hfw ↦ hfr p hp fun hg ↦ hfw (backW_fw c hg))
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
    rfl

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
theorem step_call (H : OpPre c) (M : MulMid c aa ab ac s m) (hw : StepW c s σ1 h1 tb1 m)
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
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) hfn.1
  have eS : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [toNat_sub_of_le (by rw [e8]; omega), e8]
  have eW : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
    toNat_sub_of_le hT
  refine ⟨_, σ2, h2, tb2, SegStep.trans hOn.rt.2.2.1 hOn.held.live hs1 hs2 rfl fun p h1' h2' ↦ ?_,
    fun p hp ↦ ?_, hsv, hdf2, hret⟩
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

variable [Host] {c : OpCtx} {s : SegMem GPow} {m m' : MachineData} {σ1 : RtState} {h1 : SegHdrs}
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

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
