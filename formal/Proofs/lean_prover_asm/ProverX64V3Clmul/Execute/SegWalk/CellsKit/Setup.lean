module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup

/-!
# `walk::<Segment>`'s cell-address checks (x86-64): the cuts' frame

A piece's cuts (`CellsKit.Cuts`) run as `At2` over the piece's entry `z.m0` (`z : HCtx`, the
handler's entry or a later state rebased), with `fsz = 8` (ghost 17, region 0's base, is `R - 8`)
and `FrameAddress.Out` for what `ExecError::new` writes outside the frame.

- `gE z x`: the entry's ghosts (`fp`, the program, the pc, `x` as ghost 33), `Gh` what every cut
  keeps;
- `CW z cw`: the frame ranges `cw` the piece writes on its way through; `PF`: the ghosts, the
  direction flag, memory changed only in `CW` since the entry;
- `ErrReads z`: what `ExecError::new` reads, kept by the frame's writes (`HCore.errReads`);
- `entry_at`: the entry is at a cut of `mkCut` whose registers are the entry's and whose words
  are the loop's locals and `xWord xo`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame)

@[expose] public section

/-- **The entry's ghosts**: the fixed ones of `z.m0` with `fsz = 8`; `fp`, the program, the pc,
`x`. -/
def gE [Kraken.Labels] (z : HCtx) (x : Nat) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG z.m0 8 j
  else if j = 30 then BitVec.ofNat 64 z.fp else if j = 31 then BitVec.ofNat 64 z.prog
  else if j = 32 then BitVec.ofNat 64 z.pc else if j = 33 then BitVec.ofNat 64 x else 0

/-- **The ghosts every cut keeps.** -/
structure Gh (z : HCtx) (x : Nat) (g : Nat → BitVec 64) : Prop where
  base : g 17 = z.R - 8#64
  fp : g 30 = BitVec.ofNat 64 z.fp
  prog : g 31 = BitVec.ofNat 64 z.prog
  pc : g 32 = BitVec.ofNat 64 z.pc
  hi : g 33 = BitVec.ofNat 64 x

/-- **The frame ranges `cw` from `R`.** -/
def CW (z : HCtx) (cw : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ cw, InRange (z.R + BitVec.ofNat 64 q.1) q.2 p

/-- **The facts on the piece's path**: the ghosts, the direction flag, memory changed only in
`CW z cw` since the entry. -/
def PF (z : HCtx) (x : Nat) (cw : List (Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  Gh z x g ∧ d.df = false ∧ ∀ p, ¬ CW z cw p → d.dmem.get? p = z.m0.dmem.get? p

/-- **What `ExecError::new` reads, kept by the frame's writes**: at a call (RSP `R - 8`) from
memory that agrees with `z.m0` outside the frame, the program's sites (`SitesAt`), their bytes
(`SitesOff`) and the strings (`ErrConstsAt`), under `z.σ`. -/
def ErrReads [Kraken.Labels] (z : HCtx) : Prop :=
  ∀ m : MachineData, rspOf m = z.R - 8#64 →
    (∀ p, ¬ InRange (frameReg z.R).1 (frameReg z.R).2 p → m.dmem.get? p = z.m0.dmem.get? p) →
    SitesAt m.dmem (BitVec.ofNat 64 z.prog) ∧ SitesOff z.σ m z.S (BitVec.ofNat 64 z.prog) ∧
      ErrConstsAt z.σ m z.S

end

public section

/-- **A handler's entry has what `ExecError::new` reads.** -/
theorem HCore.errReads [Kraken.Labels] {z : HCtx} (H : HCore z) : ErrReads z := fun _ hr hd ↦
  ⟨H.sitesAt_off _ hd, H.sitesOff hr hd, H.errConstsAt hr hd⟩

/-- A byte of `CW z [(o, n)]` is the range's. -/
theorem cw_single {z : HCtx} {o n : Nat} {p : BitVec 64} :
    CW z [(o, n)] p ↔ InRange (z.R + BitVec.ofNat 64 o) n p := by
  simp [CW]

variable [Host] {k : Nat} {z : HCtx}

/-- The regions of a cut over `rs`. -/
theorem regions_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes + 8)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs]

/-- The base of a cut over `rs`. -/
theorem base_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 := by
  simp [Env.base, regions_rs (k := k) hrs]

theorem gE_gh (H : HFrame z) (x : Nat) : Gh z x (gE z x) where
  base := by
    show fixedG z.m0 8 17 = _
    simp [fixedG, H.rsp]
  fp := rfl
  prog := rfl
  pc := rfl
  hi := rfl

theorem gE_fixed (H : HFrame z) (x : Nat) : Fixed z.m0 8 (gE z x) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg z.m0 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh H x).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- **The environment of a cut over `rs` is well formed**: one region, the frame. -/
theorem wf_rs (H : HFrame z) {B : Cut2} (hrs : B.rs = rs) {x : Nat} {g : Nat → BitVec 64}
    (hg : Gh z x g) {d : MachineData} (hmap : Mapped d.dmem (z.R - 8#64) (frameBytes + 8)) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_rs (k := k) hrs (g := g) (d := d)
  rw [hg.base] at hreg
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmap, H.frame.noWrap⟩, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
  omega

/-- **The entry's state matches a cut of `mkCut`** whose registers are RSP `R` or the entry's
(`(r, .var r.idx)`) and whose words are the loop's locals or the frame's word at `xo(%rsp)`,
`x`. -/
theorem entry_match (H : HFrame z) (L : HintLocals z.m0.dmem z.R z.sa z.fp z.prog z.pc)
    {xo x : Nat} {ws : List Write}
    (hx : xWord xo ∈ ws → WordAt z.m0.dmem (z.R + BitVec.ofNat 64 xo) 8 x)
    {dl : List (Nat × Nat × Nat)} {i ret : Nat} {regs : List (Reg64 × Sym)}
    (hregs : ∀ p ∈ regs, p = (.rsp, .ptr 0 8) ∨ p.2 = .var p.1.idx)
    (hws : ∀ w ∈ ws, w ∈ knownWords xo) :
    Match ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0) (mkCut dl i regs ws ret).S z.m0 := by
  have hg := gE_gh H x
  have hfx := gE_fixed H x
  have b0 : ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).base 0 = z.R - 8#64 := by
    rw [base_rs (k := k) rfl]; exact hg.base
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ by simp [mkCut] at hp)
    (fun p hp ↦ by simp [mkCut] at hp) (fun p hp ↦ by simp [mkCut] at hp)
    (fun p hp ↦ by simp [mkCut] at hp)
  · obtain ⟨r, s⟩ := p
    have hp' : (r, s) ∈ regs ∨ (r = .r15 ∧ s = .var 15) := by
      simpa [mkCut, List.mem_append] using hp
    rcases hp' with hp' | ⟨rfl, rfl⟩
    · rcases hregs _ hp' with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        show rspOf z.m0 = ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).base 0 +
          BitVec.ofInt 64 8
        rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · dsimp only at h
        subst h
        exact (hfx.regs r).symm
    · exact (hfx.regs .r15).symm
  · have hw' := hws w (by simpa [mkCut] using hw)
    simp only [knownWords, frameWords, xWord, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw'
    change z.m0.dmem.get? (((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).base w.r +
        BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0)) j)
    rcases hw' with (rfl | rfl | rfl) | rfl <;> dsimp only at hj ⊢ <;> rw [b0]
    · exact known_of_wordAt (FrameAddress.frameW L.fpW)
        (by show (gE z x 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) j hj
    · exact known_of_wordAt (FrameAddress.frameW L.progW)
        (by show (gE z x 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt L.progW le_rfl)
        j hj
    · exact known_of_wordAt (FrameAddress.frameW L.pcW)
        (by show (gE z x 32).toNat = _; rw [hg.pc]
            exact toNat_ofNat_of_wordAt L.pcW (by decide)) j hj
    · have hxw := hx (by simpa [mkCut, xWord] using hw)
      exact known_of_wordAt (FrameAddress.frameW hxw)
        (by show (gE z x 33).toNat = _; rw [hg.hi]; exact toNat_ofNat_of_wordAt hxw le_rfl) j hj

/-- **The entry is at a cut of `mkCut`** (`entry_match`'s), with `PF`. -/
theorem entry_at (H : HFrame z) (L : HintLocals z.m0.dmem z.R z.sa z.fp z.prog z.pc)
    {xo x : Nat} {ws : List Write}
    (hx : xWord xo ∈ ws → WordAt z.m0.dmem (z.R + BitVec.ofNat 64 xo) 8 x)
    {dl : List (Nat × Nat × Nat)} {i ret : Nat} {regs : List (Reg64 × Sym)}
    (hregs : ∀ p ∈ regs, p = (.rsp, .ptr 0 8) ∨ p.2 = .var p.1.idx)
    (hws : ∀ w ∈ ws, w ∈ knownWords xo) (cw : List (Nat × Nat)) :
    At2 k z.m0 8 (Out z) NoH (mkCut dl i regs ws ret) (PF z x cw) (gE z x)
      ⟨z.m0, Host.addrOf (k + i)⟩ where
  pc := rfl
  fixed := gE_fixed H x
  wf := wf_rs H rfl (gE_gh H x) H.frame.mapped
  m := entry_match H L hx hregs hws
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := mkCut dl i regs ws ret) rfl (g := gE z x) (d := z.m0)
    rw [(gE_gh H x).base] at hreg
    have hr' : ((mkCut dl i regs ws ret).envAt k (gE z x) z.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp hr').1
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact out_frame H
  born r hr := by cases hr
  p := ⟨gE_gh H x, H.on.df.df, fun _ _ ↦ rfl⟩

end

end ProverX64V3Clmul.Execute.SegWalk.CellsKit
