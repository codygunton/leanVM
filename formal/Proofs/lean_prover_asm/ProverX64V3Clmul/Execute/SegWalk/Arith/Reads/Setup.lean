module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Walks
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the cuts' frame

The piece runs its cuts (`Reads.Cuts`) as `At2` over its own entry `m` (`ReadsPre`), with
`fsz = 8` (ghost 17 is `R - 8`). `Mid`'s machine at `m`, on its segment in the runtime `σ'` and
the tables `h'`, `TABLE` `tb'`, is a handler's context (`pctx`) with `HFrame`, so `FrameAddress`'s
outer memory `Out` and its lemmas serve.

- `pctx`, `hframe`: the piece's context and its frame;
- `gE`, `Gh`: the entry's ghosts (`aa`, `ab`, `ac`, the tag), what every cut keeps;
- `wf_fs`, `bounds_ok`: a cut's frame and segment regions, the alignment facts;
- `entry_at`: the entry is at the cut `E`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg frameW)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The piece's context**: `c`'s, the machine `s` on its segment at `m` in the runtime `σ'`, the
tables `h'` and `TABLE` `tb'`. -/
def pctx (c : OpCtx) (σ' : RtState) (h' : SegHdrs) (s : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c.toHCtx with σ := σ', h := h', s := s, tb := tb', m0 := m }

/-- **The entry's ghosts**: the fixed ones of `m` with `fsz = 8`; the segment; `aa`, `ab`, `ac`,
the tag. -/
def gE [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (m : MachineData) (j : Nat) :
    BitVec 64 :=
  if j < 18 then fixedG m 8 j
  else if j = 20 then c.sa else if j = 56 then BitVec.ofNat 64 aa
  else if j = 57 then BitVec.ofNat 64 ab else if j = 58 then BitVec.ofNat 64 ac
  else if j = 59 then BitVec.ofNat 64 (tagOf isXor) else 0

/-- **The ghosts every cut keeps.** -/
structure Gh (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (g : Nat → BitVec 64) : Prop where
  base : g 17 = c.R - 8#64
  sa : g 20 = c.sa
  aa : g 56 = BitVec.ofNat 64 aa
  ab : g 57 = BitVec.ofNat 64 ab
  ac : g 58 = BitVec.ofNat 64 ac
  tag : g 59 = BitVec.ofNat 64 (tagOf isXor)

end

public section

variable [Host] {k : Nat} {c : OpCtx} {isXor : Bool} {aa ab ac : Nat} {s : SegMem GPow}
  {m : MachineData} {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}

/-- **`Mid`'s machine is a handler's frame**: its context `pctx`, on its segment. -/
theorem hframe (M : Mid c isXor ac s m)
    (hon : SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m)
    (hfr : FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb')
    (hlk : ∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) :
    HFrame (pctx c σ' h' s tb' m) where
  rsp := M.rsp
  on := hon
  align := M.align
  frame := hfr
  lookupsOff := hlk

/-- The regions of a cut over the frame and the segment, then `rest`. -/
theorem regions_fs {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rsFS ++ rest)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = (g 17, 2808) :: (g 20, 272) :: rest.map fun p ↦ (g p.1, p.2) := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsFS]

/-- The bases of the frame and the segment. -/
theorem base_fs {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rsFS ++ rest)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 1 = g 20 := by
  simp [Env.base, regions_fs (k := k) hrs]

theorem gE_gh (M : Mid c isXor ac s m) : Gh c isXor aa ab ac (gE c isXor aa ab ac m) where
  base := by
    show fixedG m 8 17 = _
    simp [fixedG, M.rsp]
  sa := rfl
  aa := rfl
  ab := rfl
  ac := rfl
  tag := rfl

theorem gE_fixed (M : Mid c isXor ac s m) : Fixed m 8 (gE c isXor aa ab ac m) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg m 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh (aa := aa) (ab := ab) M).base
    rw [this, M.rsp, BitVec.sub_add_cancel]

/-- The frame's region and the segment's: mapped, not wrapping, apart. -/
theorem fs_ok (H : HFrame (pctx c σ' h' s tb' m)) {d : DataMem}
    (hmF : Mapped d (c.R - 8#64) 2808) (hmS : Mapped d c.sa 272) :
    (Mapped d (c.R - 8#64) 2808 ∧ NoWrap (c.R - 8#64) 2808) ∧
      (Mapped d c.sa 272 ∧ NoWrap c.sa 272) ∧ Apart (c.R - 8#64) 2808 c.sa 272 :=
  ⟨⟨hmF, H.frame.noWrap⟩, ⟨hmS, H.on.held.disj.1 _ List.mem_cons_self⟩,
    H.frame.seg _ List.mem_cons_self⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : HFrame (pctx c σ' h' s tb' m)) {g : Nat → BitVec 64}
    (hg : Gh c isXor aa ab ac g) : (E.envAt k g m).WFRo := by
  have hreg := regions_fs (k := k) (B := E) (rest := []) rfl (g := g) (d := m)
  rw [hg.base, hg.sa] at hreg
  obtain ⟨hF, hS, hap⟩ := fs_ok H H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨hF, hS, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases r <;> interval_cases r' <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first | exact absurd rfl hne | exact hap | exact hap.symm

/-- **The alignment facts**: the frame's `72` and `40` (`64(%rsp)`, `32(%rsp)`) are 16-aligned. -/
theorem bounds_ok (hal : c.R.toNat % 16 = 0) {env : Env} (hb : env.base 0 = c.R - 8#64) :
    ∀ q ∈ [alignFactAt 0 72 16, alignFactAt 0 40 16], (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
  · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofInt]
    omega

/-- **The entry's state matches the cut `E`.** -/
theorem entry_match (M : Mid c isXor ac s m) (H : HFrame (pctx c σ' h' s tb' m))
    (hr10 : reg m .r10 = c.sa) (haa : WordAt m.dmem (c.R + 32#64) 8 aa)
    (hab : WordAt m.dmem (c.R + 24#64) 8 ab) :
    Match (E.envAt k (gE c isXor aa ab ac m) m) E.S m := by
  have hg := gE_gh (aa := aa) (ab := ab) M
  have hfx := gE_fixed (aa := aa) (ab := ab) M
  obtain ⟨b0, b1⟩ := base_fs (k := k) (B := E) (rest := []) rfl (g := gE c isXor aa ab ac m) (d := m)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [E, mk, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf m = (E.envAt k _ m).base 0 + BitVec.ofInt 64 8
      rw [b0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .r10 = (E.envAt k _ m).base 1 + BitVec.ofInt 64 0
      rw [b1, hr10]; exact (BitVec.add_zero _).symm
    · exact (hfx.regs .r12).symm
    · exact (hfx.regs .rbp).symm
  · simp only [E, mk, eW, List.mem_cons, List.not_mem_nil, or_false] at hw
    change m.dmem.get? ((E.envAt k _ m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (E.envAt k _ m)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
    · refine known_of_wordAt (frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)) ?_ i hi
      show ((E.envAt k _ m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact known_of_wordAt (frameW haa)
        (by show (gE c isXor aa ab ac m 56).toNat = _; rw [hg.aa]
            exact toNat_ofNat_of_wordAt haa le_rfl) i hi
    · exact known_of_wordAt (frameW hab)
        (by show (gE c isXor aa ab ac m 57).toNat = _; rw [hg.ab]
            exact toNat_ofNat_of_wordAt hab le_rfl) i hi
    · exact known_of_wordAt (frameW M.acW48)
        (by show (gE c isXor aa ab ac m 58).toNat = _; rw [hg.ac]
            exact toNat_ofNat_of_wordAt M.acW48 le_rfl) i hi
    · exact known_of_wordAt (frameW M.tag)
        (by show (gE c isXor aa ab ac m 59).toNat = _; rw [hg.tag]
            exact toNat_ofNat_of_wordAt M.tag (by decide)) i hi
    · refine known_of_wordAt (frameW M.pendW) ?_ i hi
      show ((E.envAt k _ m).base 1 + BitVec.ofInt 64 48).toNat = _
      rw [b1]; rfl
  · exact bounds_ok M.align b0 p hp

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
