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

Every cut has three regions: the frame (`R - 8`), the segment and the product's lookup
`.LCPI520_1` (`SegOn.segConsts`).

- `pctx`, `hframe`: the piece's context and its frame;
- `gE`, `Gh`: the entry's ghosts (`aa`, `ab`, `ac`, the tag, the lookup), what every cut keeps;
- `lk_facts`: the lookup's bytes, alignment and place;
- `entry_wf`, `bounds_ok`, `entry_match`, `entry_at`: the entry is at the cut `E`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg not_out below_of_window)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The piece's context**: `c`'s, the machine `s` on its segment at `m` in the runtime `σ'`, the
tables `h'` and `TABLE` `tb'`. -/
def pctx (c : OpCtx) (σ' : RtState) (h' : SegHdrs) (s : SegMem GPow) (tb' : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c.toHCtx with σ := σ', h := h', s := s, tb := tb', m0 := m }

/-- **What the piece's callees write outside its cuts' regions**: `FrameAddress.Out` of the
piece's context. -/
abbrev Out [Kraken.Labels] (c : OpCtx) (σ' : RtState) (h' : SegHdrs) (s : SegMem GPow)
    (tb' : Option GPowHdr) (m : MachineData) : BitVec 64 → Prop :=
  FrameAddress.Out (pctx c σ' h' s tb' m)

/-- The lookup's 16 bytes, `.LCPI520_1` (`segConsts`). -/
def lkBytes : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- **The entry's ghosts**: the fixed ones of `m` with `fsz = 8`; the segment; `aa`, `ab`, `ac`,
the tag; the lookup. -/
def gE [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (m : MachineData) (j : Nat) :
    BitVec 64 :=
  if j < 18 then fixedG m 8 j
  else if j = 20 then c.sa else if j = 56 then BitVec.ofNat 64 aa
  else if j = 57 then BitVec.ofNat 64 ab else if j = 58 then BitVec.ofNat 64 ac
  else if j = 59 then BitVec.ofNat 64 (tagOf isXor) else if j = 62 then addrOf spill1Label
  else 0

/-- **The ghosts every cut keeps.** -/
structure Gh [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (g : Nat → BitVec 64) :
    Prop where
  base : g 17 = c.R - 8#64
  sa : g 20 = c.sa
  aa : g 56 = BitVec.ofNat 64 aa
  ab : g 57 = BitVec.ofNat 64 ab
  ac : g 58 = BitVec.ofNat 64 ac
  tag : g 59 = BitVec.ofNat 64 (tagOf isXor)
  lk : g 62 = addrOf spill1Label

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
  ownPaged := ownPaged_of_own M.ownPaged M.own

/-- The regions of a cut over the frame, the segment and the lookup, then `rest`. -/
theorem regions_fs {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rsFS ++ rest)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions =
      (g 17, 2808) :: (g 20, 272) :: (g 62, 16) :: rest.map fun p ↦ (g p.1, p.2) := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsFS]

/-- The bases of the frame, the segment and the lookup. -/
theorem base_fs {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rsFS ++ rest)
    {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 1 = g 20 ∧ (B.envAt k g d).base 2 = g 62 := by
  simp [Env.base, regions_fs (k := k) hrs]

/-- The regions of a cut with the ghosts `Gh`. -/
theorem regions_gh {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rsFS ++ rest)
    {g : Nat → BitVec 64} (hg : Gh c isXor aa ab ac g) {d : MachineData} :
    (B.envAt k g d).regions =
      (c.R - 8#64, 2808) :: (c.sa, 272) :: (addrOf spill1Label, 16) ::
        rest.map fun p ↦ (g p.1, p.2) := by
  rw [regions_fs hrs, hg.base, hg.sa, hg.lk]

theorem gE_gh (M : Mid c isXor ac s m) : Gh c isXor aa ab ac (gE c isXor aa ab ac m) where
  base := by
    show fixedG m 8 17 = _
    simp [fixedG, M.rsp]
  sa := rfl
  aa := rfl
  ab := rfl
  ac := rfl
  tag := rfl
  lk := rfl

theorem gE_fixed (M : Mid c isXor ac s m) : Fixed m 8 (gE c isXor aa ab ac m) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg m 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh (aa := aa) (ab := ab) M).base
    rw [this, M.rsp, BitVec.sub_add_cancel]

/-- The lookup's region is one of `segConsts`'. -/
theorem lk_mem : (addrOf spill1Label, 16) ∈ HashTable.poolRegions SegWalk.segConsts := by
  simp [HashTable.poolRegions, SegWalk.segConsts, addrOf, spill1Label]

/-- **The lookup**: its bytes, 16-aligned, not wrapping, apart from the frame and the segment, not
the callees' outer memory. -/
theorem lk_facts (H : HFrame (pctx c σ' h' s tb' m)) :
    BytesAt m.dmem (addrOf spill1Label) lkBytes ∧ (addrOf spill1Label).toNat % 16 = 0 ∧
      NoWrap (addrOf spill1Label) 16 ∧ Apart (c.R - 8#64) 2808 (addrOf spill1Label) 16 ∧
      Apart c.sa 272 (addrOf spill1Label) 16 ∧
      ∀ i < 16, ¬ Out c σ' h' s tb' m (addrOf spill1Label + BitVec.ofNat 64 i) := by
  obtain ⟨hpa, hca⟩ := H.on.segConsts
  obtain ⟨hb, hal⟩ := hpa (spill1Label, lkBytes) (by simp [SegWalk.segConsts, spill1Label, lkBytes])
  obtain ⟨⟨hnw, hst, hown⟩, hseg⟩ := hca _ lk_mem
  refine ⟨hb, hal, hnw, (H.frame.segConsts _ lk_mem).symm, (hseg _ List.mem_cons_self).symm, ?_⟩
  exact not_out H hnw hown (below_of_window H (by rw [H.rsp] at hst ⊢; exact hst))
    (fun r hr ↦ hseg r (by rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h]))
    (fun r hr ↦ H.on.poolsOff r (by
      rw [List.mem_singleton.1 hr]
      exact List.mem_append_right _ lk_mem))

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : HFrame (pctx c σ' h' s tb' m)) {g : Nat → BitVec 64}
    (hg : Gh c isXor aa ab ac g) : (E.envAt k g m).WFRo := by
  have hreg := regions_gh (k := k) (B := E) (rest := []) rfl hg (d := m)
  obtain ⟨hlb, -, hlnw, hFL, hSL, -⟩ := lk_facts H
  have hFS : Apart (c.R - 8#64) 2808 c.sa 272 := H.frame.seg _ List.mem_cons_self
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩,
      ⟨H.on.held.mapped _ List.mem_cons_self, H.on.held.disj.1 _ List.mem_cons_self⟩,
      ⟨fun i hi ↦ Option.isSome_iff_exists.2 ⟨_, hlb i (by simpa [lkBytes] using hi)⟩, hlnw⟩,
      trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases r <;> interval_cases r' <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne | exact hFS | exact hFS.symm | exact hFL | exact hFL.symm
    | exact hSL | exact hSL.symm

/-- **The bounds**: the frame's `72` and `40` (`64(%rsp)`, `32(%rsp)`) are 16-aligned, and so is
the lookup. -/
theorem bounds_ok (hal : c.R.toNat % 16 = 0) (hlk : (addrOf spill1Label).toNat % 16 = 0)
    {env : Env} (hb : env.base 0 = c.R - 8#64) (hb2 : env.base 2 = addrOf spill1Label) :
    ∀ q ∈ [alignFactAt 0 72 16, alignFactAt 0 40 16, alignFact 2 16],
      (q.1.eval env).toNat < q.2 := by
  -- An address `16`-aligned passes `alignFact`'s mask.
  have mask : ∀ x : BitVec 64, x.toNat % 16 = 0 →
      (BinOp.apply .and .W64 x (BitVec.ofNat 64 (16 - 1))).toNat < 1 := fun x hx ↦ by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hR8 : ∀ o : Nat, o < 2 ^ 32 → o % 16 = 8 →
      (c.R - 8#64 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 := fun o ho h8 ↦ by
    rw [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    have := c.R.isLt
    omega
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact mask _ (by show (env.base 0 + BitVec.ofInt 64 ((72 : Nat) : Int)).toNat % 16 = 0
                     rw [hb]; exact hR8 72 (by decide) rfl)
  · exact mask _ (by show (env.base 0 + BitVec.ofInt 64 ((40 : Nat) : Int)).toNat % 16 = 0
                     rw [hb]; exact hR8 40 (by decide) rfl)
  · exact mask _ (by show (env.base 2 + BitVec.ofInt 64 ((0 : Nat) : Int)).toNat % 16 = 0
                     rw [hb2, show BitVec.ofInt 64 ((0 : Nat) : Int) = 0#64 from rfl, BitVec.add_zero]
                     exact hlk)

/-- The lookup's words, as `lkW` states them. -/
theorem lk_words {d : DataMem} (hb : BytesAt d (addrOf spill1Label) lkBytes) :
    ∀ o v, (o = 0 ∧ v = gSpillLo ∨ o = 8 ∧ v = gSpillHi) → ∀ i < 8,
      d.get? (addrOf spill1Label + BitVec.ofNat 64 (o + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 v) i) := by
  rintro o v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) i hi
  · rw [hb (0 + i) (by simp [lkBytes]; omega)]
    interval_cases i <;> rfl
  · rw [hb (8 + i) (by simp [lkBytes]; omega)]
    interval_cases i <;> rfl

/-- **The entry's state matches the cut `E`.** -/
theorem entry_match (M : Mid c isXor ac s m) (H : HFrame (pctx c σ' h' s tb' m))
    (hr10 : reg m .r10 = c.sa) (haa : WordAt m.dmem (c.R + 32#64) 8 aa)
    (hab : WordAt m.dmem (c.R + 24#64) 8 ab) :
    Match (E.envAt k (gE c isXor aa ab ac m) m) E.S m := by
  have hg := gE_gh (aa := aa) (ab := ab) M
  have hfx := gE_fixed (aa := aa) (ab := ab) M
  obtain ⟨b0, b1, b2⟩ := base_fs (k := k) (B := E) (rest := []) rfl (g := gE c isXor aa ab ac m)
    (d := m)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  rw [hg.lk] at b2
  obtain ⟨hlb, hla, -⟩ := lk_facts H
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [E, mk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf m = (E.envAt k _ m).base 0 + BitVec.ofInt 64 8
      rw [b0, M.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .r10 = (E.envAt k _ m).base 1 + BitVec.ofInt 64 0
      rw [b1, hr10]; exact (BitVec.add_zero _).symm
    · exact (hfx.regs .r12).symm
    · exact (hfx.regs .rbp).symm
    · exact (hfx.regs .r15).symm
  · simp only [E, mk, eW, lkW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    change m.dmem.get? ((E.envAt k _ m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (E.envAt k _ m)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)) ?_ i hi
      show ((E.envAt k _ m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW haa)
        (by show (gE c isXor aa ab ac m 56).toNat = _; rw [hg.aa]
            exact toNat_ofNat_of_wordAt haa le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW hab)
        (by show (gE c isXor aa ab ac m 57).toNat = _; rw [hg.ab]
            exact toNat_ofNat_of_wordAt hab le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW M.acW48)
        (by show (gE c isXor aa ab ac m 58).toNat = _; rw [hg.ac]
            exact toNat_ofNat_of_wordAt M.acW48 le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW M.tag)
        (by show (gE c isXor aa ab ac m 59).toNat = _; rw [hg.tag]
            exact toNat_ofNat_of_wordAt M.tag (by decide)) i hi
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW M.pendW) ?_ i hi
      show ((E.envAt k _ m).base 1 + BitVec.ofInt 64 48).toNat = _
      rw [b1]; rfl
    · rw [b2]; exact lk_words hlb 0 gSpillLo (.inl ⟨rfl, rfl⟩) i hi
    · rw [b2]; exact lk_words hlb 8 gSpillHi (.inr ⟨rfl, rfl⟩) i hi
  · simp only [E, mk, List.mem_singleton] at hp
    subst hp
    exact b2
  · exact bounds_ok M.align hla b0 b2 p hp

/-- **The entry is at the cut `E`**, the ghosts `gE`, the facts `P` given. -/
theorem entry_at (M : Mid c isXor ac s m) (H : HFrame (pctx c σ' h' s tb' m))
    (hr10 : reg m .r10 = c.sa) (haa : WordAt m.dmem (c.R + 32#64) 8 aa)
    (hab : WordAt m.dmem (c.R + 24#64) 8 ab) {P : (Nat → BitVec 64) → MachineData → Prop}
    {Hp : (Nat → BitVec 64) → BitVec 64 → Prop} (hP : P (gE c isXor aa ab ac m) m) :
    At2 k m 8 (Out c σ' h' s tb' m) Hp E P (gE c isXor aa ab ac m)
      ⟨m, Host.addrOf (k + 8895)⟩ where
  pc := rfl
  fixed := gE_fixed M
  wf := entry_wf H (gE_gh M)
  m := entry_match M H hr10 haa hab
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_gh (k := k) (B := E) (rest := []) rfl (gE_gh (aa := aa) (ab := ab) M)
      (d := m)
    have hr' : (E.envAt k (gE c isXor aa ab ac m) m).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H
    · exact out_seg H
    · exact (lk_facts H).2.2.2.2.2
  born r hr := by cases hr
  p := hP

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
