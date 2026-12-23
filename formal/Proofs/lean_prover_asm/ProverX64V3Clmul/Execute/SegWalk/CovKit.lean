module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Arith
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Pool.Basic
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s edge to a g-power product (x86-64)

Several handlers inline the table's power `g^x` as the product of the stride `strides[x / 64]`
and the first power `first[x % 64]` once the cover test `x / 64 < strides.len()` passed
(`FrameAddress`, `CellAddress`, the allocation path's `g_note` and `g_pow`). At the edge to the
product the two words become read-only regions of the cut, new at the edge. This is that edge,
for any cut whose regions are some regions `pre`, the frame first and the segment second, then
the stride and the first power:

- `strideAt`, `firstAt`: their addresses; `stride_word`, `first_word`: their words wherever the
  table is held (`GPowAt`); `stride_facts`, `first_facts`: those at the entry, in the table's
  blocks;
- `pow_eval`: the code's product of the two words is the table's power `pow x`;
- `fresh_cov`: the two regions are new at the edge (`Fresh2`);
- `alias_cov`: the cut's aliases, given that the code's two addresses are the regions' bases.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CovKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out not_out below_of_window out_ga nw_sub apart_sub' not_out_sub)

@[expose] public section

/-- The stride's address, `strides + 8 (x / 64)`. -/
abbrev strideAt (c : HCtx) (x : Nat) : BitVec 64 := c.gh.strides + BitVec.ofNat 64 (8 * (x / 64))

/-- The first power's address, `g + 136 + 8 (x % 64)`. -/
abbrev firstAt (c : HCtx) (x : Nat) : BitVec 64 := c.ga + BitVec.ofNat 64 (136 + 8 * (x % 64))

end

public section

variable [Host] {c : HCtx}

/-- A block of the g-power table is no byte of the callees' outer memory. -/
theorem out_gblock (H : HFrame c) {r : Region} (hr : r ∈ c.gh.blocks c.s.mem.g) :
    ∀ i < r.2, ¬ Out c (r.1 + BitVec.ofNat 64 i) := by
  have hm : r ∈ c.regs := by simp [segRegions, hr]
  have hd : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((((c.sa, segBytes) :: (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n) ++
        c.h.blocks) ++ c.gh.blocks c.s.mem.g) := H.on.held.disj.2
  exact not_out H (H.on.held.disj.1 r hm)
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨r, hm, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (below_of_window H (H.on.stack r hm))
    (fun r' hr' ↦ ((List.pairwise_append.1 hd).2.2 r' (by
      rcases List.mem_append.1 hr' with h | h <;> simp [h]) r hr).symm)
    (fun x hx ↦ by rw [List.mem_singleton.1 hx]; exact H.on.held.offTable r hm)

omit [Host] in
/-- **The stride's word** where the table `t` is held at `c.ga`. -/
theorem stride_word {d : DataMem} {t : GPow} (hG : GPowAt d c.ga c.gh t) {x : Nat}
    (hj : x / 64 < t.strides.size) : WordAt d (strideAt c x) 8 t.strides[x / 64].lane.toNat :=
  hG.2.2.1 _ hj

omit [Host] in
/-- **The first power's word** where the table `t` is held at `c.ga`. -/
theorem first_word {d : DataMem} {t : GPow} (hG : GPowAt d c.ga c.gh t) (x : Nat) :
    WordAt d (firstAt c x) 8 t.first[x % 64]!.lane.toNat := by
  have hi : x % 64 < t.first.size := by rw [hG.2.2.2.2.2.1]; exact Nat.mod_lt _ (by decide)
  have := hG.2.2.2.2.2.2 _ hi
  rw [getElem!_pos t.first _ hi]
  simpa [firstOff] using this

/-- **The code's product is the table's power**: the stride and the first power in regions `r` and
`r'`, the table held in the environment's memory, covering `x`. -/
theorem pow_eval {env : Env} {t : GPow} (hG : GPowAt env.mem0 c.ga c.gh t) {x : Nat}
    (hj : x / 64 < t.strides.size) {r r' : Nat} (hr : env.base r = strideAt c x)
    (hr' : env.base r' = firstAt c x) :
    ProverAsm.FieldE.kOf ((ProverX64V3Clmul.Field.Inv.mulT (.load r 0 8) (.load r' 0 8)).eval env) =
      t.pow x := by
  have hl : ∀ {q : Nat} {b : BitVec 64} {v : Nat}, env.base q = b → WordAt env.mem0 b 8 v →
      (Sym.load q 0 8).eval env = BitVec.ofNat 64 v := fun {q} _ _ hb hw ↦ by
    show env.load q 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, hw.2]
  rw [ProverX64V3Clmul.Field.Inv.eval_mulT, hl hr (stride_word hG hj), hl hr' (first_word hG x)]
  refine FrameAddress.pow_of_words ?_ ?_
  · rw [getElem!_pos t.strides _ hj, FrameAddress.toNat_ofNat_lt (UInt64.toNat_lt_size _)]
  · rw [FrameAddress.toNat_ofNat_lt (UInt64.toNat_lt_size _)]

/-- The stride's 8 bytes: in the strides' block. -/
theorem stride_facts (H : HFrame c) {x : Nat} (hj : x / 64 < c.s.mem.g.strides.size) :
    WordAt c.m0.dmem (strideAt c x) 8 c.s.mem.g.strides[x / 64].lane.toNat ∧
      NoWrap (strideAt c x) 8 ∧ Apart (strideAt c x) 8 (frameReg c.R).1 (frameReg c.R).2 ∧
      Apart (strideAt c x) 8 c.sa 272 ∧ ∀ i < 8, ¬ Out c (strideAt c x + BitVec.ofNat 64 i) := by
  have hG := H.on.held.gpow
  have hb : (c.gh.strides, 8 * c.gh.cap.toNat) ∈ c.gh.blocks c.s.mem.g := List.mem_cons_self
  have hm : (c.gh.strides, 8 * c.gh.cap.toNat) ∈ c.regs := by simp [segRegions, hb]
  have hnw := H.on.held.disj.1 _ hm
  have hcap : c.s.mem.g.strides.size ≤ c.gh.cap.toNat := hG.1.2.2.2
  have hle : 8 * (x / 64) + 8 ≤ 8 * c.gh.cap.toNat := by omega
  refine ⟨stride_word hG hj, nw_sub hnw hle (by decide),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm (H.frame.seg _ hm)),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
      ((List.pairwise_cons.1 H.on.held.disj.2).1 (c.gh.strides, 8 * c.gh.cap.toNat)
        (by simp [hb]))),
    not_out_sub hle (out_gblock H hb)⟩

/-- The first power's 8 bytes: in the g-power table. -/
theorem first_facts (H : HFrame c) (x : Nat) :
    WordAt c.m0.dmem (firstAt c x) 8 c.s.mem.g.first[x % 64]!.lane.toNat ∧
      NoWrap (firstAt c x) 8 ∧ Apart (firstAt c x) 8 (frameReg c.R).1 (frameReg c.R).2 ∧
      Apart (firstAt c x) 8 c.sa 272 ∧ ∀ i < 8, ¬ Out c (firstAt c x + BitVec.ofNat 64 i) := by
  have hm : (c.ga, gpowBytes) ∈ c.regs := by simp [segRegions]
  have hnw := H.on.held.disj.1 _ hm
  have hle : 136 + 8 * (x % 64) + 8 ≤ gpowBytes := by
    have := Nat.mod_lt x (show 0 < 64 by decide); simp only [gpowBytes]; omega
  exact ⟨first_word H.on.held.gpow x, nw_sub hnw hle (by decide),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm (H.frame.seg _ hm)),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
      ((List.pairwise_cons.1 H.on.held.disj.2).1 (c.ga, gpowBytes) (by simp))),
    not_out_sub hle (out_ga H)⟩

/-- **The stride and the first power, new at the edge**: a cut whose regions are `pre` (the frame
first, the segment second, the others read-only), then the stride and the first power, read-only,
none born; the entry's data memory still mapped. -/
theorem fresh_cov (H : HFrame c) {x : Nat} (hj : x / 64 < c.s.mem.g.strides.size) {B : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} {pre : List (BitVec 64 × Nat)}
    (hreg : B.regions g = pre ++ [(strideAt c x, 8), (firstAt c x, 8)])
    (h0 : pre[0]? = some (c.R - 8#64, frameRegBytes)) (h1 : pre[1]? = some (c.sa, 272))
    (hro : ∀ r, 2 ≤ r → r < pre.length + 2 → r ∈ B.ro) (hborn : B.born = [])
    (hk : Kept c.m0.dmem d.dmem) : Fresh2 c.m0 d (Out c) B g pre.length := by
  obtain ⟨hwS, hnS, haSF, haSS, hoS⟩ := stride_facts H hj
  obtain ⟨hwF, hnF, haFF, haFS, hoF⟩ := first_facts H x
  have hlen : (B.regions g).length = pre.length + 2 := by rw [hreg]; simp
  have hp1 : 1 < pre.length := (List.getElem?_eq_some_iff.mp h1).1
  -- One of the two: read-only, so apart from the regions that are not, the frame and the segment.
  have one : ∀ {a : BitVec 64} {v : Nat}, WordAt c.m0.dmem a 8 v → NoWrap a 8 →
      Apart a 8 (frameReg c.R).1 (frameReg c.R).2 → Apart a 8 c.sa 272 →
      (∀ i < 8, ¬ Out c (a + BitVec.ofNat 64 i)) → ∀ r, r ∈ B.ro →
      Mapped d.dmem a 8 ∧ NoWrap a 8 ∧
      (∀ r2 b2 n2, r2 ≠ r → (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
        Apart a 8 b2 n2) ∧
      (r ∉ B.born → ∀ i < 8, ¬ Out c (a + BitVec.ofNat 64 i)) ∧
      (r ∈ B.born → ∀ i < 8, Out c (a + BitVec.ofNat 64 i) ∨
        c.m0.dmem.get? (a + BitVec.ofNat 64 i) = none) := by
    intro a v hw hn hF hS ho r hr
    refine ⟨fun i hi ↦ hk _ (hw.1 i hi), hn, fun r2 b2 n2 _ hb2 hor ↦ ?_,
      fun _ ↦ ho, fun h ↦ by rw [hborn] at h; cases h⟩
    have hr2 : r2 ∉ B.ro := hor.resolve_left (not_not.2 hr)
    have hlt : r2 < pre.length + 2 := by
      rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hb2).1
    have h2 : r2 < 2 := by
      by_contra h
      exact hr2 (hro r2 (by omega) hlt)
    rw [hreg, List.getElem?_append_left (by omega)] at hb2
    interval_cases r2
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact hF
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact hS
  intro r hr b n hb
  have hlt : r < pre.length + 2 := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hb).1
  have hb' := hb
  rw [hreg, List.getElem?_append_right hr] at hb'
  obtain rfl | rfl : r = pre.length ∨ r = pre.length + 1 := by omega
  · rw [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact one hwS hnS haSF haSS hoS _ (hro _ (by omega) (by omega))
  · rw [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact one hwF hnF haFF haFS hoF _ (hro _ (by omega) (by omega))

/-- **The aliases at the edge**: the code's addresses of the stride and the first power, regions
`p` and `p + 1`, are their bases. -/
theorem alias_cov {B : Cut2} {env : Env} {s1 s2 : Sym} {p : Nat}
    (hal : B.aliases = [(s1, p, 0), (s2, p + 1, 0)]) (h1 : s1.eval env = env.base p)
    (h2 : s2.eval env = env.base (p + 1)) :
    ∀ q ∈ B.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h1
  · rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h2

end

end ProverX64V3Clmul.Execute.SegWalk.CovKit
