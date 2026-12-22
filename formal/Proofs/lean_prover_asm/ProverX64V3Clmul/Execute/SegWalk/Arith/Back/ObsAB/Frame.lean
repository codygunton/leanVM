module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Setup
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the observes' cuts as `At2`

- `regions_mk`, `base_mk`: a cut's regions, the frame (ghost 17) and the segment (20) first;
- `gE_gh`, `gE_fixed`, `entry_at`: the entries 6275 and 6287 are at `E1`, `E2`;
- `out_or_seg`: what a step of the machine writes or hands out, from the piece's entry, is the
  callees' outer memory, unmapped at the entry, or the segment.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : PC}

namespace PC

/-- The regions of a cut over the frame and the segment, then `more`. -/
theorem regions_mk {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = (g 17, 2808) :: (g 20, 272) :: more.map fun p ↦ (g p.1, p.2) := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsFS]

/-- The regions of such a cut under the ghosts every cut keeps. -/
theorem regions_gh {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).regions =
      (r.c.R - 8#64, 2808) :: (r.c.sa, 272) :: more.map fun p ↦ (g p.1, p.2) := by
  rw [regions_mk hrs, hg.base, hg.sa]

theorem base0 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).base 0 = r.c.R - 8#64 :=
  Env.base_eq (by rw [regions_gh hrs hg]; rfl)

theorem base1 {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).base 1 = r.c.sa :=
  Env.base_eq (by rw [regions_gh hrs hg]; rfl)

theorem gE_gh (P : r.Pre) : r.Gh r.gE where
  base := by
    show fixedG r.m 8 17 = _
    simp [fixedG, P.pre.rsp]
  sa := rfl
  aa := rfl
  ab := rfl

theorem gE_fixed (P : r.Pre) : Fixed r.m 8 r.gE where
  regs q := by
    have : q.idx < 18 := by cases q <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg r.m 8 q
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh P).base
    rw [this, P.pre.rsp, BitVec.sub_add_cancel]

/-- The frame's region and the segment's: mapped, not wrapping, apart. -/
theorem fs_ok (P : r.Pre) :
    (Mapped r.m.dmem (r.c.R - 8#64) 2808 ∧ NoWrap (r.c.R - 8#64) 2808) ∧
      (Mapped r.m.dmem r.c.sa 272 ∧ NoWrap r.c.sa 272) ∧ Apart (r.c.R - 8#64) 2808 r.c.sa 272 :=
  ⟨⟨P.fr.mapped, P.fr.noWrap⟩, ⟨P.on.held.mapped _ List.mem_cons_self,
    P.on.held.disj.1 _ List.mem_cons_self⟩, P.fr.seg _ List.mem_cons_self⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (P : r.Pre) {B : Cut2} (hrs : B.rs = rsFS) {g : Nat → BitVec 64}
    (hg : r.Gh g) : (B.envAt k g r.m).WFRo := by
  have hreg := regions_gh (k := k) (B := B) (more := []) (by rw [hrs]; rfl) hg (d := r.m)
  obtain ⟨hF, hS, hap⟩ := fs_ok P
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨hF, hS, trivial⟩) ?_
  intro q q' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hq : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hq' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases q <;> interval_cases q' <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first | exact absurd rfl hne | exact hap | exact hap.symm

/-- **The entry's state matches an entry cut** (`E1`, `E2`). -/
theorem entry_match (P : r.Pre) {B : Cut2} (hB : B = E1 ∨ B = E2) :
    Match (B.envAt k r.gE r.m) B.S r.m := by
  have hg := gE_gh P
  have hfx := gE_fixed P
  have hrs : B.rs = rsFS ++ [] := by rcases hB with rfl | rfl <;> rfl
  have b0 := base0 (k := k) hrs hg (d := r.m)
  have b1 := base1 (k := k) hrs hg (d := r.m)
  have hregs : B.regs = (.rsp, .ptr 0 8) :: (.r10, .ptr 1 0) :: keepR := by
    rcases hB with rfl | rfl <;> rfl
  have hws : B.words = eW := by rcases hB with rfl | rfl <;> rfl
  have hal : B.aliases = [] := by rcases hB with rfl | rfl <;> rfl
  have hlb : B.labels = [] := by rcases hB with rfl | rfl <;> rfl
  have hvr : B.vregs = [] := by rcases hB with rfl | rfl <;> rfl
  have hbd : B.bounds = [] := by rcases hB with rfl | rfl <;> rfl
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by rw [hlb] at hp; cases hp)
    (fun p hp ↦ by rw [hal] at hp; cases hp) (fun p hp ↦ by rw [hvr] at hp; cases hp)
    (fun p hp ↦ by rw [hbd] at hp; cases hp)
  · rw [hregs] at hp
    simp only [keepR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf r.m = (B.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.pre.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg r.m .r10 = (B.envAt k _ r.m).base 1 + BitVec.ofInt 64 0
      rw [b1, P.pre.r10]; exact (BitVec.add_zero _).symm
    · exact (hfx.regs .r12).symm
    · exact (hfx.regs .rbp).symm
  · rw [hws] at hw
    simp only [eW, List.mem_cons, List.not_mem_nil, or_false] at hw
    change r.m.dmem.get? ((B.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (B.envAt k _ r.m)) i)
    rcases hw with rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
    · refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.pre.segW)) ?_ i hi
      show ((B.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact known_of_wordAt (FrameAddress.frameW P.pre.aaW)
        (by show (r.gE 56).toNat = _; rw [hg.aa]
            exact toNat_ofNat_of_wordAt P.pre.aaW le_rfl) i hi
    · exact known_of_wordAt (FrameAddress.frameW P.pre.abW)
        (by show (r.gE 57).toNat = _; rw [hg.ab]
            exact toNat_ofNat_of_wordAt P.pre.abW le_rfl) i hi

/-- **The entry is at an entry cut** (`E1` at 6275, `E2` at 6287), the facts `Q` given. -/
theorem entry_at (P : r.Pre) {B : Cut2} (hB : B = E1 ∨ B = E2)
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hQ : Q r.gE r.m) :
    At2 k r.m 8 (Out r.ctx) Hh B Q r.gE ⟨r.m, Host.addrOf (k + B.i)⟩ where
  pc := rfl
  fixed := gE_fixed P
  wf := entry_wf P (by rcases hB with rfl | rfl <;> rfl) (gE_gh P)
  m := entry_match P hB
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer q b n hq _ := by
    have hrs : B.rs = rsFS ++ [] := by rcases hB with rfl | rfl <;> rfl
    have hreg := regions_gh (k := k) hrs (gE_gh P) (d := r.m)
    have hq' : (B.envAt k r.gE r.m).regions[q]? = some (b, n) := hq
    rw [hreg] at hq'
    have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp hq').1
    interval_cases q <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hq' <;> obtain ⟨rfl, rfl⟩ := hq'
    · exact out_frame P.hf
    · exact out_seg P.hf
  born q hq := by rcases hB with rfl | rfl <;> cases hq
  p := hQ

end PC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
