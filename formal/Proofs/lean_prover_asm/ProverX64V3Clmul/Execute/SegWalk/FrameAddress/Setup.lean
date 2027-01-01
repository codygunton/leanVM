module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Contract
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Glue
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the cuts' frame

The handler's proof runs its cuts (`FrameAddress.Cuts`) as `At2` over its own entry `c.m0`,
with `fsz = 8`: ghost 17, region 0's base, is `R - 8`, the frame from a callee's return slot.

- `Out`: what the callees write outside the cuts' regions: the runtime's memory, the callees'
  stack below the frame, the segment's blocks and own cells, `TABLE` and its blocks;
- `gE`: the entry's ghosts, `Gh` what every cut knows of them;
- `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

@[expose] public section

/-- What the handler's callees write outside its cuts' regions. -/
def Out [Kraken.Labels] (c : HCtx) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ c.below p ∨ InRegions c.h.blocks p ∨ OwnCells c.s.seg c.pg c.n p ∨ TableMem c.tb p

/-- No heap part. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- **The entry's ghosts**: the fixed ones of `c.m0` with `fsz = 8`; the segment, the hint, the
g-power table, the lookup; `fp`, the program, the pc, the offset `o`, the strides' count and
pointer. -/
def gE [Kraken.Labels] (c : HCtx) (o : Nat) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG c.m0 8 j
  else if j = 20 then c.sa else if j = 21 then c.q else if j = 22 then c.ga
  else if j = 23 then addrOf spillLabel else if j = 30 then BitVec.ofNat 64 c.fp
  else if j = 31 then BitVec.ofNat 64 c.prog else if j = 32 then BitVec.ofNat 64 c.pc
  else if j = 33 then BitVec.ofNat 64 o
  else if j = 34 then BitVec.ofNat 64 c.s.mem.g.strides.size
  else if j = 35 then c.gh.strides else 0

/-- **The ghosts every cut keeps.** -/
structure Gh [Kraken.Labels] (c : HCtx) (o : Nat) (g : Nat → BitVec 64) : Prop where
  base : g 17 = c.R - 8#64
  sa : g 20 = c.sa
  q : g 21 = c.q
  ga : g 22 = c.ga
  lk : g 23 = addrOf spillLabel
  fp : g 30 = BitVec.ofNat 64 c.fp
  prog : g 31 = BitVec.ofNat 64 c.prog
  pc : g 32 = BitVec.ofNat 64 c.pc
  o : g 33 = BitVec.ofNat 64 o
  ns : g 34 = BitVec.ofNat 64 c.s.mem.g.strides.size
  sp : g 35 = c.gh.strides

/-- The facts at the entry and at the product: the ghosts, the entry's memory, the direction
flag. -/
def P0 [Kraken.Labels] (c : HCtx) (o : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c o g ∧ (∀ p, d.dmem.get? p = c.m0.dmem.get? p) ∧ d.df = false

end

public section

/-! ## Words -/

theorem wordOfN_lt (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  unfold wordOf
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.pow_zero, Nat.lt_one_iff]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    have h := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ this)
    omega

theorem wordAt_lt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 256 ^ n :=
  h.2 ▸ wordOfN_lt d a n

/-- **A known word from a word in memory**: the bytes of `x` at offset `off` of a region based at
`b`, `x` the word's value. -/
theorem known_of_wordAt {d : DataMem} {b x : BitVec 64} {off n v : Nat}
    (h : WordAt d (b + BitVec.ofNat 64 off) n v) (hx : x.toNat = v) :
    ∀ i < n, d.get? (b + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf x i) := by
  intro i hi
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ProverX64V3Clmul.Hints.get?_of_wordAt h hi, Sym.byteOf, hx,
    Nat.pow_mul]

theorem toNat_ofNat_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hn : n ≤ 8) : (BitVec.ofNat 64 v).toNat = v := by
  have := wordAt_lt h
  have : 256 ^ n ≤ 2 ^ 64 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

public section

variable [Host] {k : Nat} {c : HCtx} {o : Nat}

/-- The regions of a cut over `rs`. -/
theorem regions_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes + 8), (g 20, 272), (g 21, 8), (g 22, 648),
      (g 23, 16)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rs]

theorem gE_gh (H : HandlerPre c) : Gh c o (gE c o) where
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
  o := rfl
  ns := rfl
  sp := rfl

theorem gE_fixed (H : HandlerPre c) : Fixed c.m0 8 (gE c o) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg c.m0 8 r
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh (o := o) H).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

omit [Host] in
theorem apart_shrink {a b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (hn : n' ≤ n) :
    Apart a n' b m := by
  unfold Apart at *; omega

/-- The entry's region facts: mapped, not wrapping. -/
theorem entry_regions_ok (H : HandlerPre c) :
    AllOf (fun e : BitVec 64 × Nat ↦ Mapped c.m0.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
      [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, 8), (c.ga, 648), (addrOf spillLabel, 16)] := by
  have hlk := H.on.consts.1 spillLabel (by simp [lookupLabels, spillLabel])
  have hmS := H.on.held.mapped (c.sa, segBytes) List.mem_cons_self
  have hmG := H.on.held.mapped (c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnS := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnG := H.on.held.disj.1 (c.ga, gpowBytes)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnQ := H.hint.noWrap
  refine ⟨⟨H.frame.mapped, H.frame.noWrap⟩, ⟨hmS, hnS⟩,
    ⟨fun i hi ↦ H.hint.mapped i (by simp only [hintBytes]; omega),
      by simp only [NoWrap, hintBytes] at *; omega⟩, ⟨hmG, hnG⟩,
    ⟨fun i hi ↦ ?_, hlk.2.2.1⟩, trivial⟩
  have := hlk.1 i (by simp [Field.Inv.spillBytes]; omega)
  rw [this]; rfl

/-- The bases of a cut over `rs`. -/
theorem base_rs {B : Cut2} (hrs : B.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 0 = g 17 ∧ (B.envAt k g d).base 1 = g 20 ∧
      (B.envAt k g d).base 2 = g 21 ∧ (B.envAt k g d).base 3 = g 22 ∧
      (B.envAt k g d).base 4 = g 23 := by
  simp [Env.base, regions_rs (k := k) hrs]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : HandlerPre c) {g : Nat → BitVec 64} (hg : Gh c o g) :
    (entry.envAt k g c.m0).WFRo := by
  have hreg := regions_rs (k := k) (B := entry) rfl (g := g) (d := c.m0)
  rw [hg.base, hg.sa, hg.q, hg.ga, hg.lk] at hreg
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
  have A02 := (apart_shrink H.hint.frame (n' := 8) (by decide)).symm
  have A03 := H.frame.seg (c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have A04 := (H.frame.lookups spillLabel hl _ List.mem_cons_self).symm
  have A12 := (apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self) (n' := 8)
    (by decide)).symm
  have A13 := (List.pairwise_cons.1 H.on.held.disj.2).1 (c.ga, gpowBytes) List.mem_cons_self
  have A14 := ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel hl).symm
  refine Env.wf_of_ro (by rw [hreg]; exact entry_regions_ok H) ?_
  intro r r' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'5 : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
  have hro : (entry.envAt k g c.m0).roRegions = [2, 3, 4, 5, 6] := rfl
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


omit [Host] in
theorem z0 : BitVec.ofInt 64 0 = 0#64 := rfl

omit [Host] in
/-- A word of the frame at `R + o`, as region 0's (based at `R - 8`) at `o + 8`. -/
theorem frameW {d : DataMem} {R : BitVec 64} {o n v : Nat} (h : WordAt d (R + BitVec.ofNat 64 o) n v) :
    WordAt d (R - 8#64 + BitVec.ofNat 64 (o + 8)) n v := by
  rwa [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) {g : Nat → BitVec 64}
    (hg : Gh c o g) (hfx : Fixed c.m0 8 g) :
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
  · simp only [entry, mkCut, savedRegs, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨r, hr, rfl⟩
    · show rspOf c.m0 = (entry.envAt k g c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg c.m0 .rdi = (entry.envAt k g c.m0).base 2 + BitVec.ofInt 64 0
      rw [b2, H.rdi]; exact (BitVec.add_zero _).symm
    · show reg c.m0 .r10 = (entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, H.r10]; exact (BitVec.add_zero _).symm
    · exact (hfx.regs r).symm
  · simp only [entry, mkCut, words, frameWords, roWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change c.m0.dmem.get? ((entry.envAt k g c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k g c.m0)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
    · rw [b1]
      refine known_of_wordAt hF.g ?_ i hi
      show ((entry.envAt k g c.m0).base 3 + BitVec.ofInt 64 0).toNat = _
      rw [b3, z0, BitVec.add_zero]
    · rw [b2]
      exact known_of_wordAt hh
        (by show (g 33).toNat = _; rw [hg.o]; exact toNat_ofNat_of_wordAt hh (by decide)) i hi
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

/-- The callees' window below the frame does not wrap. -/
theorem below_nw (H : HFrame c) : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  unfold NoWrap
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
  have := c.R.isLt
  omega

/-- **No byte of a region is the callees' outer memory**: a region that does not wrap, none of
it the runtime's, apart from the callees' window, the pages, the segment's blocks, `TABLE` and its
blocks. -/
theorem not_out (H : HFrame c) {b : BitVec 64} {len : Nat} (hnw : NoWrap b len)
    (hown : ∀ i < len, ¬ c.σ.own (b + BitVec.ofNat 64 i))
    (hbelow : Apart b len (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S)
    (hreg : ∀ r ∈ pageRegs c.pg c.n ++ c.h.blocks, Apart b len r.1 r.2)
    (htab : OffTable c.tb [(b, len)]) : ∀ i < len, ¬ Out c (b + BitVec.ofNat 64 i) := by
  intro i hi hO
  have hq : InRange b len (b + BitVec.ofNat 64 i) := ProverX64V3Clmul.Hints.inRange_off0 hi
  have hd := H.on.held.disj.1
  have hnwR : ∀ r ∈ pageRegs c.pg c.n ++ c.h.blocks, NoWrap r.1 r.2 := fun r hr ↦
    hd r (by rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h])
  rcases hO with h | h | ⟨r, hr, hin⟩ | ⟨kc, hkc, -, hin⟩ | h | ⟨x, hx, r, hr, hin⟩
  · exact hown i hi h
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw (below_nw H) hbelow hq h
  · have hr' : r ∈ pageRegs c.pg c.n ++ c.h.blocks := List.mem_append_right _ hr
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw (hnwR r hr') (hreg r hr') hq hin
  · have hj : kc / pageCells < c.n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
    have hpm : (c.pg (kc / pageCells), cellBytes * pageCells) ∈ pageRegs c.pg c.n ++ c.h.blocks :=
      List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)
    have hin' := inRange_of_off (hnwR _ hpm)
      (o := cellBytes * (kc % pageCells)) (k := cellBytes) (by
        have := Nat.mod_lt kc (show 0 < pageCells by decide)
        simp only [cellBytes] at *; omega) hin
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw (hnwR _ hpm) (hreg _ hpm) hq hin'
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw H.on.held.table.2.1
      (htab _ List.mem_cons_self).1 hq h
  · have ht := H.on.held.table
    rw [hx] at ht
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw
      (ht.2.2.2.2.2.2.2.2.1.1 r (List.mem_cons_of_mem _ hr))
      ((htab _ List.mem_cons_self).2 x hx r hr) hq hin

/-- A region the precondition puts apart from the callees' window and the return slot. -/
theorem below_of_window (H : HFrame c) {b : BitVec 64} {len : Nat}
    (h : Apart b len (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8)) :
    Apart b len (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S := by
  have := apart_window (r := rspOf c.m0) h
  rw [H.rsp] at this
  unfold Apart at *; omega

theorem out_frame (H : HFrame c) :
    ∀ i < frameBytes + 8, ¬ Out c (c.R - 8#64 + BitVec.ofNat 64 i) := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  refine not_out H H.frame.noWrap (fun i hi ho ↦ H.frame.notOwned _
    ⟨_, List.mem_singleton_self _, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho) ?_
    (fun r hr ↦ H.frame.seg r (by
      rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h])) H.frame.table
  unfold Apart
  right
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega),
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
  omega

theorem out_seg (H : HFrame c) : ∀ i < 272, ¬ Out c (c.sa + BitVec.ofNat 64 i) :=
  not_out H (H.on.held.disj.1 _ List.mem_cons_self)
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨_, List.mem_cons_self,
      ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (below_of_window H (H.on.stack _ List.mem_cons_self))
    (fun r hr ↦ (List.pairwise_cons.1 H.on.held.disj.2).1 r (by
      rcases List.mem_append.1 hr with h | h <;> simp [h]))
    (fun r hr ↦ H.on.held.offTable r (by rw [List.mem_singleton.1 hr]; exact List.mem_cons_self))

theorem out_ga (H : HFrame c) : ∀ i < 648, ¬ Out c (c.ga + BitVec.ofNat 64 i) :=
  not_out H (H.on.held.disj.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (below_of_window H (H.on.stack _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun r hr ↦ (List.pairwise_cons.1 (List.pairwise_cons.1 H.on.held.disj.2).2).1 r (by
      rcases List.mem_append.1 hr with h | h <;> simp [h]))
    (fun r hr ↦ H.on.held.offTable r (by
      rw [List.mem_singleton.1 hr]; exact List.mem_cons_of_mem _ List.mem_cons_self))

theorem out_hint (H : HandlerPre c) : ∀ i < hintBytes, ¬ Out c (c.q + BitVec.ofNat 64 i) :=
  not_out H.toHFrame H.hint.noWrap
    (fun i hi ho ↦ H.hint.notOwned _ ⟨_, List.mem_singleton_self _,
      ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (by have := H.hint.stack; unfold Apart at *; omega)
    (fun r hr ↦ H.hint.seg r (List.mem_cons_of_mem _ hr)) H.hint.table

theorem out_lookup (H : HFrame c) :
    ∀ i < 16, ¬ Out c (addrOf spillLabel + BitVec.ofNat 64 i) := by
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  obtain ⟨-, -, hnw, hst, hown⟩ := H.on.consts.1 spillLabel hl
  exact not_out H hnw hown (below_of_window H (by rw [H.rsp] at hst ⊢; exact hst))
    (fun r hr ↦ (H.on.held.consts r (by
      rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h])).1 spillLabel hl)
    (H.lookupsOff spillLabel hl)

/-- **The entry is at the cut `entry`**, the ghosts `gE`. -/
theorem entry_at (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) :
    At2 k c.m0 8 (Out c) NoH entry (P0 c o) (gE c o) ⟨c.m0, Host.addrOf (k + 269)⟩ where
  pc := rfl
  fixed := gE_fixed H
  wf := entry_wf H (gE_gh H)
  m := entry_match H hh (gE_gh H) (gE_fixed H)
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry) rfl (g := gE c o) (d := c.m0)
    have hg := gE_gh (o := o) H
    rw [hg.base, hg.sa, hg.q, hg.ga, hg.lk] at hreg
    have hr' : (entry.envAt k (gE c o) c.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H.toHFrame
    · exact out_seg H.toHFrame
    · exact fun i hi ↦ out_hint H i (by simp only [hintBytes]; omega)
    · exact out_ga H.toHFrame
    · exact out_lookup H.toHFrame
  born r hr := by cases hr
  p := ⟨gE_gh H, fun _ ↦ rfl, H.on.df.df⟩

/-! ## Sub-ranges -/

omit [Host] in
theorem sub_toNat {b : BitVec 64} {n off n' : Nat} (hnw : NoWrap b n) (hle : off + n' ≤ n)
    (h0 : 0 < n') : (b + BitVec.ofNat 64 off).toNat = b.toNat + off :=
  ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold NoWrap at hnw; omega)

omit [Host] in
theorem nw_sub {b : BitVec 64} {n off n' : Nat} (hnw : NoWrap b n) (hle : off + n' ≤ n)
    (h0 : 0 < n') : NoWrap (b + BitVec.ofNat 64 off) n' := by
  unfold NoWrap at *; rw [sub_toNat hnw hle h0]; omega

omit [Host] in
theorem apart_sub' {b X : BitVec 64} {n m off n' : Nat} (hnw : NoWrap b n) (hle : off + n' ≤ n)
    (h0 : 0 < n') (h : Apart b n X m) : Apart (b + BitVec.ofNat 64 off) n' X m := by
  unfold Apart at *; rw [sub_toNat hnw hle h0]; omega

theorem not_out_sub {b : BitVec 64} {n off n' : Nat} (hle : off + n' ≤ n)
    (hbig : ∀ i < n, ¬ Out c (b + BitVec.ofNat 64 i)) :
    ∀ i < n', ¬ Out c (b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hbig _ (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
