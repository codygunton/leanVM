module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Arith
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the cuts' frame

The piece's cuts (`Cells.Cuts`) run as `At2` over the handler's entry `c.m0`, with `fsz = 8`
(ghost 17, region 0's base, is `R - 8`) and `FrameAddress.Out` for what `ExecError::new` writes
outside the frame.

- `gE`: the entry's ghosts (`fp`, the program, the pc, the op's `c`), `Gh` what every cut keeps;
- `PF`: the facts on the cells' path: the ghosts, the direction flag, memory changed only in
  `cellsW` since the entry;
- `entry_at`: the entry is at the cut `entry`;
- `vals`: the numbers the entry's ghosts and registers hold.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame)

@[expose] public section

/-- The op's word at `8`'s high `u32`, `48(%rsp)` at the entry (`OpRegs.hi`). -/
def hiOf (c : OpCtx) : Nat := opWord c 8 8 / 2 ^ 32

/-- **The entry's ghosts**: the fixed ones of `c.m0` with `fsz = 8`; `fp`, the program, the pc,
the word at `48(%rsp)`. -/
def gE [Kraken.Labels] (c : OpCtx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG c.m0 8 j
  else if j = 30 then BitVec.ofNat 64 c.fp else if j = 31 then BitVec.ofNat 64 c.prog
  else if j = 32 then BitVec.ofNat 64 c.pc else if j = 33 then BitVec.ofNat 64 (hiOf c) else 0

/-- **The ghosts every cut keeps.** -/
structure Gh (c : OpCtx) (g : Nat → BitVec 64) : Prop where
  base : g 17 = c.R - 8#64
  fp : g 30 = BitVec.ofNat 64 c.fp
  prog : g 31 = BitVec.ofNat 64 c.prog
  pc : g 32 = BitVec.ofNat 64 c.pc
  hi : g 33 = BitVec.ofNat 64 (hiOf c)

/-- **The facts on the cells' path**: the ghosts, the direction flag, memory changed only in
`cellsW` (`48(%rsp)` and the tag) since the entry. -/
def PF (c : OpCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c g ∧ d.df = false ∧ ∀ p, ¬ cellsW c p → d.dmem.get? p = c.m0.dmem.get? p

end

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- The regions of a cut over `rs`. -/
theorem regions_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes + 8)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs]

/-- The base of a cut over `rs`. -/
theorem base_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 := by
  simp [Env.base, regions_rs (k := k) hrs]

theorem gE_gh (H : OpPre c) : Gh c (gE c) where
  base := by
    show fixedG c.m0 8 17 = _
    simp [fixedG, H.rsp]
  fp := rfl
  prog := rfl
  pc := rfl
  hi := rfl

theorem gE_fixed (H : OpPre c) : Fixed c.m0 8 (gE c) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg c.m0 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh H).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- **The environment of a cut over `rs` is well formed**: one region, the frame. -/
theorem wf_rs (H : OpPre c) {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64}
    (hg : Gh c g) {d : MachineData} (hmap : Mapped d.dmem (c.R - 8#64) (frameBytes + 8)) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_rs (k := k) hrs (g := g) (d := d)
  rw [hg.base] at hreg
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmap, H.frame.noWrap⟩, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
  omega

/-- The numbers of the entry: `fp`, the op's `a`, its word at `8`, the high `u32` of that word,
the tag. -/
theorem vals (H : OpPre c) :
    c.fp < 2 ^ 32 ∧ opWord c 4 4 < 2 ^ 32 ∧ opWord c 8 8 < 2 ^ 64 ∧ hiOf c < 2 ^ 32 := by
  have h8 : opWord c 8 8 < 2 ^ 64 := by
    have := FrameAddress.wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 8) 8
    unfold opWord; omega
  refine ⟨H.locals.fpLt, ?_, h8, ?_⟩
  · have := FrameAddress.wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 4) 4
    unfold opWord; omega
  · unfold hiOf; omega

/-- A register of the entry as a ghost. -/
theorem reg_ghost (H : OpPre c) (r : Reg64) {v : Nat} (hv : (reg c.m0 r).toNat = v) :
    gE c r.idx = BitVec.ofNat 64 v := by
  rw [(gE_fixed H).regs r]
  apply BitVec.eq_of_toNat_eq
  rw [show c.m0.regs.get64 r = reg c.m0 r from rfl, hv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hv ▸ (reg c.m0 r).isLt)]

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : OpPre c) : Match (entry.envAt k (gE c) c.m0) entry.S c.m0 := by
  have hg := gE_gh H
  have hfx := gE_fixed H
  have b0 : (entry.envAt k (gE c) c.m0).base 0 = c.R - 8#64 := by
    rw [base_rs (k := k) rfl]; exact hg.base
  have L := H.locals
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf c.m0 = (entry.envAt k (gE c) c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact (hfx.regs .r8).symm
    · exact (hfx.regs .r13).symm
    · exact (hfx.regs .rdi).symm
    · exact (hfx.regs .r10).symm
    · exact (hfx.regs .r15).symm
  · simp only [entry, mkCut, frameWords, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    change c.m0.dmem.get? ((entry.envAt k (gE c) c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k (gE c) c.m0)) i)
    rcases hw with (rfl | rfl | rfl) | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
    · exact known_of_wordAt (FrameAddress.frameW L.fpW)
        (by show (gE c 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW L.progW)
        (by show (gE c 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW L.pcW)
        (by show (gE c 32).toNat = _; rw [hg.pc]
            exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
    · exact known_of_wordAt (FrameAddress.frameW H.regs.hi)
        (by show (gE c 33).toNat = _; rw [hg.hi]; exact toNat_ofNat_of_wordAt H.regs.hi le_rfl) i hi

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (H : OpPre c) :
    At2 k c.m0 8 (Out c.toHCtx) NoH entry (PF c) (gE c) ⟨c.m0, Host.addrOf (k + 4510)⟩ where
  pc := rfl
  fixed := gE_fixed H
  wf := wf_rs H rfl (gE_gh H) H.frame.mapped
  m := entry_match H
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) rfl (g := gE c) (d := c.m0)
    rw [(gE_gh H).base] at hreg
    have hr' : (entry.envAt k (gE c) c.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp hr').1
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact out_frame H.toHFrame
  born r hr := by cases hr
  p := ⟨gE_gh H, H.on.df, fun _ _ ↦ rfl⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
