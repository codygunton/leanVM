module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Contract
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Walks
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the cuts' frame

The handler's proof runs its cuts (`CellAddress.Cuts`) as `At2` over its own entry `c.m0`, with
`fsz = 8`, the outer memory `FrameAddress.Out` (what the callees write outside the cuts' regions).
The slot and the event are born regions: their bytes are the callees' outer memory (`OutU`).

- `gE`: the entry's ghosts, `Gh` what every cut knows of them;
- `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open FrameAddress (Out frameBytes spillLabel known_of_wordAt toNat_ofNat_of_wordAt frameW z0
  apart_shrink out_frame out_seg out_ga out_hint out_lookup)

@[expose] public section

/-- The heap part of the cuts: the callees' outer memory and the bytes that were not data memory
at the entry, where a born region's bytes lie. -/
def OutU [Kraken.Labels] (c : HCtx) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ p ↦ Out c p ∨ Unm c.m0 p

/-- **The entry's ghosts**: the fixed ones of `c.m0` with `fsz = 8`; the segment, the hint, the
g-power table, the lookup; `fp`, the program, the pc, the hint's `cell` and `ptr`, the strides'
count and pointer, the page table's pointer and length. -/
def gE [Kraken.Labels] (c : HCtx) (ptr cell : Nat) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG c.m0 8 j
  else if j = 20 then c.sa else if j = 21 then c.q else if j = 22 then c.ga
  else if j = 23 then addrOf spillLabel else if j = 30 then BitVec.ofNat 64 c.fp
  else if j = 31 then BitVec.ofNat 64 c.prog else if j = 32 then BitVec.ofNat 64 c.pc
  else if j = 33 then BitVec.ofNat 64 cell
  else if j = 34 then BitVec.ofNat 64 c.s.mem.g.strides.size
  else if j = 35 then c.gh.strides
  else if j = 36 then BitVec.ofNat 64 ptr
  else if j = 43 then c.pgt
  else if j = 46 then BitVec.ofNat 64 c.n else 0

/-- **The ghosts every cut keeps.** -/
structure Gh [Kraken.Labels] (c : HCtx) (ptr cell : Nat) (g : Nat → BitVec 64) : Prop where
  base : g 17 = c.R - 8#64
  sa : g 20 = c.sa
  q : g 21 = c.q
  ga : g 22 = c.ga
  lk : g 23 = addrOf spillLabel
  fp : g 30 = BitVec.ofNat 64 c.fp
  prog : g 31 = BitVec.ofNat 64 c.prog
  pc : g 32 = BitVec.ofNat 64 c.pc
  cell : g 33 = BitVec.ofNat 64 cell
  ns : g 34 = BitVec.ofNat 64 c.s.mem.g.strides.size
  sp : g 35 = c.gh.strides
  ptr : g 36 = BitVec.ofNat 64 ptr
  pgt : g 43 = c.pgt
  n : g 46 = BitVec.ofNat 64 c.n

end

public section

variable [Host] {k : Nat} {c : HCtx} {ptr cell : Nat}

/-- The regions of a cut over `rs`. -/
theorem regions_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes + 8), (g 20, 272), (g 21, hintRead), (g 22, 648),
      (g 23, 16)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs]

/-- The bases of a cut over `rs`. -/
theorem base_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 1 = g 20 ∧
      (B.envAt k g d).base 2 = g 21 ∧ (B.envAt k g d).base 3 = g 22 ∧
      (B.envAt k g d).base 4 = g 23 := by
  simp [Env.base, regions_rs (k := k) hrs]

theorem gE_gh (H : HandlerPre c) : Gh c ptr cell (gE c ptr cell) where
  base := by
    show fixedG c.m0 8 17 = _
    simp [fixedG, H.rsp]
  sa := rfl
  q := rfl
  ga := rfl
  lk := rfl
  fp := rfl
  prog := rfl
  pc := rfl
  cell := rfl
  ns := rfl
  sp := rfl
  ptr := rfl
  pgt := rfl
  n := rfl

theorem gE_fixed (H : HandlerPre c) : Fixed c.m0 8 (gE c ptr cell) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg c.m0 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh (ptr := ptr) (cell := cell) H).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- The entry's region facts: mapped, not wrapping. -/
theorem entry_regions_ok (H : HandlerPre c) :
    AllOf (fun e : BitVec 64 × Nat ↦ Mapped c.m0.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
      [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, hintRead), (c.ga, 648),
        (addrOf spillLabel, 16)] := by
  have hlk := H.on.consts.1 spillLabel (by simp [lookupLabels, spillLabel])
  have hmS := H.on.held.mapped (c.sa, segBytes) List.mem_cons_self
  have hmG := H.on.held.mapped (c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnS := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnG := H.on.held.disj.1 (c.ga, gpowBytes)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnQ := H.hint.noWrap
  refine ⟨⟨H.frame.mapped, H.frame.noWrap⟩, ⟨hmS, hnS⟩,
    ⟨fun i hi ↦ H.hint.mapped i (by simp only [hintBytes, hintRead] at *; omega),
      by simp only [NoWrap, hintBytes, hintRead] at *; omega⟩, ⟨hmG, hnG⟩,
    ⟨fun i hi ↦ ?_, hlk.2.2.1⟩, trivial⟩
  have := hlk.1 i (by simp [Field.Inv.spillBytes]; omega)
  rw [this]; rfl

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : HandlerPre c) {g : Nat → BitVec 64} (hg : Gh c ptr cell g) :
    (entry.envAt k g c.m0).WFRo := by
  have hreg := regions_rs (k := k) (B := entry) rfl (g := g) (d := c.m0)
  rw [hg.base, hg.sa, hg.q, hg.ga, hg.lk] at hreg
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
  have A02 := (apart_shrink H.hint.frame (n' := hintRead) (by decide)).symm
  have A03 := H.frame.seg (c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have A04 := (H.frame.lookups spillLabel hl _ List.mem_cons_self).symm
  have A12 := (apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self) (n' := hintRead)
    (by decide)).symm
  have A13 := (List.pairwise_cons.1 H.on.held.disj.2).1 (c.ga, gpowBytes) List.mem_cons_self
  have A14 := ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel hl).symm
  refine Env.wf_of_ro (by rw [hreg]; exact entry_regions_ok H) ?_
  intro r r' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'5 : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
  have hro : (entry.envAt k g c.m0).roRegions = [2, 3, 4] := rfl
  rw [hro] at hr
  interval_cases r <;> simp at hr <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact A01 | exact A02 | exact A03 | exact A04 | exact A01.symm | exact A12 | exact A13
    | exact A14

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell)
    {g : Nat → BitVec 64} (hg : Gh c ptr cell g) (hfx : Fixed c.m0 8 g) :
    Match (entry.envAt k g c.m0) entry.S c.m0 := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := base_rs (k := k) (B := entry) rfl (g := g) (d := c.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  rw [hg.q] at b2
  rw [hg.ga] at b3
  rw [hg.lk] at b4
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have hlk := H.on.consts.1 spillLabel hl
  have L := H.locals
  have hG := H.on.held.gpow
  have hF := H.on.held.full
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [entry, mkCut, saved0, savedOf, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨r, hr, rfl⟩
    · show rspOf c.m0 = (entry.envAt k g c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg c.m0 .rdi = (entry.envAt k g c.m0).base 2 + BitVec.ofInt 64 0
      rw [b2, H.rdi]; exact (BitVec.add_zero _).symm
    · show reg c.m0 .r10 = (entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, H.r10]; exact (BitVec.add_zero _).symm
    · exact (hfx.regs r).symm
  · simp only [entry, mkCut, words, frameWords, FrameAddress.frameWords, pageWords, roWords,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw
    change c.m0.dmem.get? ((entry.envAt k g c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k g c.m0)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
      show ((entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, z0, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (frameW L.fpW)
        (by show (g 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
    · rw [b0]; exact known_of_wordAt (frameW L.c27.1) rfl i hi
    · rw [b0]; exact known_of_wordAt (frameW L.c27.2) rfl i hi
    · rw [b0]
      exact known_of_wordAt (frameW L.progW)
        (by show (g 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (frameW L.pcW)
        (by show (g 32).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
    · rw [b0]
      refine known_of_wordAt (frameW L.cache) ?_ i hi
      show ((entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 192).toNat = _
      rw [b1]; rfl
    · rw [b0]
      refine known_of_wordAt (frameW H.hintW) ?_ i hi
      show ((entry.envAt k g c.m0).base 2 + BitVec.ofInt 64 0).toNat = _
      rw [b2, z0, BitVec.add_zero]
    · rw [b1]
      refine known_of_wordAt hF.g ?_ i hi
      show ((entry.envAt k g c.m0).base 3 + BitVec.ofInt 64 0).toNat = _
      rw [b3, z0, BitVec.add_zero]
    · rw [b1]
      exact known_of_wordAt hF.pages.1 (by show (g 43).toNat = _; rw [hg.pgt]) i hi
    · rw [b1]
      exact known_of_wordAt hF.pages.2
        (by show (g 46).toNat = _; rw [hg.n]; exact toNat_ofNat_of_wordAt hF.pages.2 le_rfl) i hi
    · rw [b2]
      exact known_of_wordAt hh.2
        (by show (g 33).toNat = _; rw [hg.cell]; exact toNat_ofNat_of_wordAt hh.2 (by decide)) i hi
    · rw [b2]
      exact known_of_wordAt hh.1
        (by show (g 36).toNat = _; rw [hg.ptr]; exact toNat_ofNat_of_wordAt hh.1 (by decide)) i hi
    · rw [b3]
      exact known_of_wordAt hG.1.2.2.1
        (by show (g 34).toNat = _; rw [hg.ns]; exact toNat_ofNat_of_wordAt hG.1.2.2.1 le_rfl) i hi
    · rw [b3]
      exact known_of_wordAt hG.1.2.1 (by show (g 35).toNat = _; rw [hg.sp]) i hi
    · rw [b4]
      show c.m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
      rw [hlk.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl
    · rw [b4]
      show c.m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
      rw [hlk.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl
  · simp only [entry, mkCut, List.mem_singleton] at hp
    subst hp
    exact b4
  · simp only [entry, mkCut, List.mem_singleton] at hp
    subst hp
    show (BinOp.apply .and .W64 ((entry.envAt k g c.m0).base 4 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    rw [z0, BitVec.add_zero]
    rw [b4]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hlk.2.1
    omega

/-- The facts at the entry: the ghosts, the entry's memory, the direction flag. -/
def P0 [Kraken.Labels] (c : HCtx) (ptr cell : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  Gh c ptr cell g ∧ d.dmem = c.m0.dmem ∧ d.df = false

/-- **The entry is at the cut `entry`**, the ghosts `gE`. -/
theorem entry_at (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell) :
    At2 k c.m0 8 (Out c) (OutU c) entry (P0 c ptr cell) (gE c ptr cell)
      ⟨c.m0, Host.addrOf (k + 803)⟩ where
  pc := rfl
  fixed := gE_fixed H
  wf := entry_wf H (gE_gh H)
  m := entry_match H hh (gE_gh H) (gE_fixed H)
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) rfl (g := gE c ptr cell) (d := c.m0)
    have hg := gE_gh (ptr := ptr) (cell := cell) H
    rw [hg.base, hg.sa, hg.q, hg.ga, hg.lk] at hreg
    have hr' : (entry.envAt k (gE c ptr cell) c.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H.toHFrame
    · exact out_seg H.toHFrame
    · exact fun i hi ↦ out_hint H i (by simp only [hintBytes, hintRead] at *; omega)
    · exact out_ga H.toHFrame
    · exact out_lookup H.toHFrame
  born r hr := by cases hr
  p := ⟨gE_gh H, rfl, H.on.df⟩

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
