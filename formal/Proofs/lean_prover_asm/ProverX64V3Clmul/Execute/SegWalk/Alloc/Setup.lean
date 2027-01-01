module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Walks
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Setup
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s allocation path (x86-64): the cuts' frame

The path's proof runs its cuts (`Alloc.Cuts`) as `At2` over its own entry `c.m0` (directive
4242, `PathPre`), with `fsz = 8`, the outer memory `FrameAddress.Out`.

- `gE`: the entry's ghosts, `Gh` what every cut knows of them;
- `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt z0 out_frame out_seg out_ga
  out_lookup)

@[expose] public section

/-- **The entry's ghosts**: the fixed ones of `c.m0` with `fsz = 8`; the segment, the g-power
table, the lookup; `fp`, the program and the pc (both copies), the offset `ptr`, the strides'
count and pointer, R12 (the size), `next_free`, the page table and its length, RBP. -/
def gE [Kraken.Labels] (c : HCtx) (ptr nf : Nat) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG c.m0 8 j
  else if j = 20 then c.sa else if j = 22 then c.ga
  else if j = 23 then addrOf spillLabel else if j = 30 then BitVec.ofNat 64 c.fp
  else if j = 31 then BitVec.ofNat 64 c.prog else if j = 32 then BitVec.ofNat 64 c.pc
  else if j = 33 then BitVec.ofNat 64 ptr
  else if j = 34 then BitVec.ofNat 64 c.s.mem.g.strides.size
  else if j = 35 then c.gh.strides
  else if j = 36 then reg c.m0 .r12
  else if j = 37 then BitVec.ofNat 64 nf
  else if j = 38 then BitVec.ofNat 64 c.prog else if j = 39 then BitVec.ofNat 64 c.pc
  else if j = 44 then c.pgt
  else if j = 45 then BitVec.ofNat 64 c.n
  else if j = 47 then reg c.m0 .rbp else 0

/-- **The ghosts every cut keeps.** -/
structure Gh [Kraken.Labels] (c : HCtx) (ptr size nf : Nat) (g : Nat → BitVec 64) : Prop where
  base : g 17 = c.R - 8#64
  sa : g 20 = c.sa
  ga : g 22 = c.ga
  lk : g 23 = addrOf spillLabel
  fp : g 30 = BitVec.ofNat 64 c.fp
  prog : g 31 = BitVec.ofNat 64 c.prog
  pc : g 32 = BitVec.ofNat 64 c.pc
  ptr : g 33 = BitVec.ofNat 64 ptr
  ns : g 34 = BitVec.ofNat 64 c.s.mem.g.strides.size
  sp : g 35 = c.gh.strides
  size : ((g 36).setWidth 32).toNat = size
  nf : g 37 = BitVec.ofNat 64 nf
  prog2 : g 38 = BitVec.ofNat 64 c.prog
  pc2 : g 39 = BitVec.ofNat 64 c.pc
  pgt : g 44 = c.pgt
  n : g 45 = BitVec.ofNat 64 c.n

/-- The ghosts `Gh` names. -/
def ghK : List Nat := [17, 20, 22, 23, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 44, 45]

/-- The facts at the entry: the ghosts, the entry's memory, the direction flag. -/
def P0 [Kraken.Labels] (c : HCtx) (ptr size nf : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  Gh c ptr size nf g ∧ (∀ p, d.dmem.get? p = c.m0.dmem.get? p) ∧ d.df = false

end

public section

variable [Host] {k : Nat} {c : HCtx} {ptr size nf : Nat}

theorem Gh.of_eq {g g' : Nat → BitVec 64} (hg : Gh c ptr size nf g) (he : ∀ j ∈ ghK, g' j = g j) :
    Gh c ptr size nf g' :=
  ⟨(he 17 (by decide)).trans hg.base, (he 20 (by decide)).trans hg.sa,
    (he 22 (by decide)).trans hg.ga, (he 23 (by decide)).trans hg.lk,
    (he 30 (by decide)).trans hg.fp, (he 31 (by decide)).trans hg.prog,
    (he 32 (by decide)).trans hg.pc, (he 33 (by decide)).trans hg.ptr,
    (he 34 (by decide)).trans hg.ns, (he 35 (by decide)).trans hg.sp,
    by rw [he 36 (by decide)]; exact hg.size, (he 37 (by decide)).trans hg.nf,
    (he 38 (by decide)).trans hg.prog2, (he 39 (by decide)).trans hg.pc2,
    (he 44 (by decide)).trans hg.pgt, (he 45 (by decide)).trans hg.n⟩

/-- The regions of a cut over `rs`. -/
theorem regions_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes), (g 20, 272), (g 22, 648), (g 23, 16)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs]

/-- The regions of a cut over `rs` at ghosts `Gh` holds of. -/
theorem regions_gh {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g)
    {d : MachineData} :
    (B.envAt k g d).regions = [(c.R - 8#64, frameBytes), (c.sa, 272), (c.ga, 648),
      (addrOf spillLabel, 16)] := by
  rw [regions_rs (k := k) hrs, hg.base, hg.sa, hg.ga, hg.lk]

theorem gE_gh (H : PathPre c ptr size nf) : Gh c ptr size nf (gE c ptr nf) where
  base := by
    show fixedG c.m0 8 17 = _
    simp [fixedG, H.rsp]
  sa := rfl
  ga := rfl
  lk := rfl
  fp := rfl
  prog := rfl
  pc := rfl
  ptr := rfl
  ns := rfl
  sp := rfl
  size := H.r12
  nf := rfl
  prog2 := rfl
  pc2 := rfl
  pgt := rfl
  n := rfl

theorem gE_fixed (H : PathPre c ptr size nf) : Fixed c.m0 8 (gE c ptr nf) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg c.m0 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh H).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- The entry's region facts: mapped, not wrapping. -/
theorem entry_regions_ok (H : PathPre c ptr size nf) :
    AllOf (fun e : BitVec 64 × Nat ↦ Mapped c.m0.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
      [(c.R - 8#64, frameBytes), (c.sa, 272), (c.ga, 648), (addrOf spillLabel, 16)] := by
  have hlk := H.on.consts.1 spillLabel (by simp [lookupLabels, spillLabel])
  have hmS := H.on.held.mapped (c.sa, segBytes) List.mem_cons_self
  have hmG := H.on.held.mapped (c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnS := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnG := H.on.held.disj.1 (c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨⟨H.frame.mapped, H.frame.noWrap⟩, ⟨hmS, hnS⟩, ⟨hmG, hnG⟩,
    ⟨fun i hi ↦ ?_, hlk.2.2.1⟩, trivial⟩
  have := hlk.1 i (by simp [Field.Inv.spillBytes]; omega)
  rw [this]; rfl

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : PathPre c ptr size nf) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g) :
    (entry.envAt k g c.m0).WFRo := by
  have hreg := regions_gh (k := k) (B := entry) rfl hg (d := c.m0)
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
  have A02 := H.frame.seg (c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have A03 := (H.frame.lookups spillLabel hl _ List.mem_cons_self).symm
  have A12 := (List.pairwise_cons.1 H.on.held.disj.2).1 (c.ga, gpowBytes) List.mem_cons_self
  have A13 := ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel hl).symm
  refine Env.wf_of_ro (by rw [hreg]; exact entry_regions_ok H) ?_
  intro r r' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  have hro : (entry.envAt k g c.m0).roRegions = [2, 3] := rfl
  rw [hro] at hr
  interval_cases r <;> simp at hr <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact A01 | exact A02 | exact A03 | exact A01.symm | exact A12 | exact A13

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : PathPre c ptr size nf) {g : Nat → BitVec 64} (hg : Gh c ptr size nf g)
    (hfx : Fixed c.m0 8 g) (h36 : g 36 = reg c.m0 .r12) (h47 : g 47 = reg c.m0 .rbp) :
    Match (entry.envAt k g c.m0) entry.S c.m0 := by
  have hb : ∀ r b n, (entry.envAt k g c.m0).regions[r]? = some (b, n) →
      (entry.envAt k g c.m0).base r = b := fun _ _ _ h ↦ Env.base_eq h
  have hreg := regions_gh (k := k) (B := entry) rfl hg (d := c.m0)
  have b0 : (entry.envAt k g c.m0).base 0 = c.R - 8#64 := hb 0 _ _ (by rw [hreg]; rfl)
  have b1 : (entry.envAt k g c.m0).base 1 = c.sa := hb 1 _ _ (by rw [hreg]; rfl)
  have b2 : (entry.envAt k g c.m0).base 2 = c.ga := hb 2 _ _ (by rw [hreg]; rfl)
  have b3 : (entry.envAt k g c.m0).base 3 = addrOf spillLabel := hb 3 _ _ (by rw [hreg]; rfl)
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have hlk := H.on.consts.1 spillLabel hl
  have L := H.locals
  have L2 := H.locals2
  have AL := H.alloc
  have hG := H.on.held.gpow
  have hF := H.on.held.full
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [entry, mkCut, bp, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with (rfl | rfl | rfl) | rfl
    · show rspOf c.m0 = (entry.envAt k g c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact h36.symm
    · exact h47.symm
    · exact (hfx.regs .r15).symm
  · simp only [entry, mkCut, words, frameWords, nfW, roWords, pgW, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw
    change c.m0.dmem.get? ((entry.envAt k g c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k g c.m0)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
      show ((entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, z0, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L2.pcW)
        (by show (g 39).toNat = _; rw [hg.pc2]; exact toNat_ofNat_of_wordAt L2.pcW (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW AL.ptr)
        (by show (g 33).toNat = _; rw [hg.ptr]; exact toNat_ofNat_of_wordAt AL.ptr (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.fpW)
        (by show (g 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L2.progW)
        (by show (g 38).toNat = _; rw [hg.prog2]; exact toNat_ofNat_of_wordAt L2.progW le_rfl) i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW L.c27.1) rfl i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW L.c27.2) rfl i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.progW)
        (by show (g 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.pcW)
        (by show (g 32).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW L.cache) ?_ i hi
      show ((entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 192).toNat = _
      rw [b1]; rfl
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW AL.nf)
        (by show (g 37).toNat = _; rw [hg.nf]; exact toNat_ofNat_of_wordAt AL.nf (by decide)) i hi
    · rw [b1]
      refine known_of_wordAt hF.g ?_ i hi
      show ((entry.envAt k g c.m0).base 2 + BitVec.ofInt 64 0).toNat = _
      rw [b2, z0, BitVec.add_zero]
    · rw [b2]
      exact known_of_wordAt hG.1.2.2.1
        (by show (g 34).toNat = _; rw [hg.ns]; exact toNat_ofNat_of_wordAt hG.1.2.2.1 le_rfl) i hi
    · rw [b2]
      exact known_of_wordAt hG.1.2.1 (by show (g 35).toNat = _; rw [hg.sp]) i hi
    · rw [b3]
      show c.m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
      rw [hlk.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl
    · rw [b3]
      show c.m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
      rw [hlk.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl
    · rw [b1]
      exact known_of_wordAt hF.pages.1 (by show (g 44).toNat = _; rw [hg.pgt]) i hi
    · rw [b1]
      exact known_of_wordAt hF.pages.2
        (by show (g 45).toNat = _; rw [hg.n]; exact toNat_ofNat_of_wordAt hF.pages.2 le_rfl) i hi
  · simp only [entry, mkCut, List.mem_singleton] at hp
    subst hp
    exact b3
  · simp only [entry, mkCut, List.mem_singleton] at hp
    subst hp
    show (BinOp.apply .and .W64 ((entry.envAt k g c.m0).base 3 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    rw [z0, BitVec.add_zero, b3]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := hlk.2.1
    omega

/-- **The entry is at the cut `entry`**, the ghosts `gE`. -/
theorem entry_at (H : PathPre c ptr size nf) :
    At2 k c.m0 8 (Out c) NoH entry (P0 c ptr size nf) (gE c ptr nf)
      ⟨c.m0, Host.addrOf (k + 4242)⟩ where
  pc := rfl
  fixed := gE_fixed H
  wf := entry_wf H (gE_gh H)
  m := entry_match H (gE_gh H) (gE_fixed H) rfl rfl
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_gh (k := k) (B := entry) rfl (gE_gh H) (d := c.m0)
    have hr' : (entry.envAt k (gE c ptr nf) c.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H.toHFrame
    · exact out_seg H.toHFrame
    · exact out_ga H.toHFrame
    · exact out_lookup H.toHFrame
  born r hr := by cases hr
  p := ⟨gE_gh H, fun _ ↦ rfl, H.on.df.df⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
