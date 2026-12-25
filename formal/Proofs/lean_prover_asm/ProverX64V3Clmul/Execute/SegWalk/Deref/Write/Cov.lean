module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Eval
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.CovEdge
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: the edge to a product

`Pc`'s and `Fp`'s product `g^k` reads the stride `strides[k / 64]` and the first power
`first[k % 64]` (`GPow::pow`), new read-only regions 4 and 5 at the edge to the product's cut
(`cov_next`): data memory that does not wrap, apart from the frame and the segment, no outer
memory (`stride_facts`, `first_facts`, as `FrameAddress`'s at any `k` of a write).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH not_out below_of_window nw_sub
  apart_sub' out_ga)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Gh)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {W : WCtx}

/-- The stride's address. -/
abbrev strideA (W : WCtx) (j : Nat) : BitVec 64 := W.c.gh.strides + BitVec.ofNat 64 (8 * (j / 64))

/-- The first power's address. -/
abbrev firstA (W : WCtx) (j : Nat) : BitVec 64 := W.c.ga + BitVec.ofNat 64 (136 + 8 * (j % 64))

/-- A block of the g-power table is no byte of the callees' outer memory. -/
theorem out_gblock (H : WPre W) {r : Region} (hr : r ∈ W.c.gh.blocks W.s.mem.g) :
    ∀ i < r.2, ¬ Out (pctx W) (r.1 + BitVec.ofNat 64 i) := by
  have HF := hframe H
  have hm : r ∈ (pctx W).regs := by simp [HCtx.regs, pctx, segRegions, hr]
  have hd : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((((W.c.sa, segBytes) :: (W.c.ga, gpowBytes) :: (W.c.pgt, 8 * W.c.n) ::
        pageRegs W.c.pg W.c.n) ++ W.h1.blocks) ++ W.c.gh.blocks W.s.mem.g) := H.on.held.disj.2
  exact not_out HF (H.on.held.disj.1 r hm)
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨r, hm, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (below_of_window HF (H.on.stack r hm))
    (fun r' hr' ↦ ((List.pairwise_append.1 hd).2.2 r' (by
      have hr'' : r' ∈ pageRegs W.c.pg W.c.n ++ W.h1.blocks := hr'
      rcases List.mem_append.1 hr'' with h | h <;> simp [h]) r hr).symm)
    (fun x hx ↦ by rw [List.mem_singleton.1 hx]; exact H.on.held.offTable r hm)

/-- **The stride's 8 bytes**: in the strides' block. -/
theorem stride_facts (H : WPre W) {j : Nat} (hj : j / 64 < W.s.mem.g.strides.size) :
    WordAt W.m.dmem (strideA W j) 8 W.s.mem.g.strides[j / 64].lane.toNat ∧
      NoWrap (strideA W j) 8 ∧ Apart (strideA W j) 8 (frameReg W.c.R).1 (frameReg W.c.R).2 ∧
      Apart (strideA W j) 8 W.c.sa 272 ∧ ∀ i < 8, ¬ Out (pctx W) (strideA W j + BitVec.ofNat 64 i) := by
  have hG := H.on.held.gpow
  have hb : (W.c.gh.strides, 8 * W.c.gh.cap.toNat) ∈ W.c.gh.blocks W.s.mem.g := List.mem_cons_self
  have hm : (W.c.gh.strides, 8 * W.c.gh.cap.toNat) ∈ (pctx W).regs := by
    simp [HCtx.regs, pctx, segRegions, hb]
  have hnw := H.on.held.disj.1 _ hm
  have hcap : W.s.mem.g.strides.size ≤ W.c.gh.cap.toNat := hG.1.2.2.2
  have hle : 8 * (j / 64) + 8 ≤ 8 * W.c.gh.cap.toNat := by omega
  refine ⟨by simpa using hG.2.2.1 _ hj, nw_sub hnw hle (by decide),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm (H.frame.seg _ hm)),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
      ((List.pairwise_cons.1 H.on.held.disj.2).1 (W.c.gh.strides, 8 * W.c.gh.cap.toNat)
        (by simp [hb]))), fun i hi ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact out_gblock H hb _ (by omega)

/-- **The first power's 8 bytes**: in the g-power table. -/
theorem first_facts (H : WPre W) (j : Nat) :
    WordAt W.m.dmem (firstA W j) 8 W.s.mem.g.first[j % 64]!.lane.toNat ∧
      NoWrap (firstA W j) 8 ∧ Apart (firstA W j) 8 (frameReg W.c.R).1 (frameReg W.c.R).2 ∧
      Apart (firstA W j) 8 W.c.sa 272 ∧ ∀ i < 8, ¬ Out (pctx W) (firstA W j + BitVec.ofNat 64 i) := by
  have hG := H.on.held.gpow
  have hm : (W.c.ga, gpowBytes) ∈ (pctx W).regs := by simp [HCtx.regs, pctx, segRegions]
  have hnw := H.on.held.disj.1 _ hm
  have h64 := hG.2.2.2.2.2.1
  have hi : j % 64 < W.s.mem.g.first.size := by rw [h64]; exact Nat.mod_lt _ (by decide)
  have hle : 136 + 8 * (j % 64) + 8 ≤ gpowBytes := by
    have := Nat.mod_lt j (show 0 < 64 by decide); simp only [gpowBytes]; omega
  refine ⟨?_, nw_sub hnw hle (by decide),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm (H.frame.seg _ hm)),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
      ((List.pairwise_cons.1 H.on.held.disj.2).1 (W.c.ga, gpowBytes) (by simp))),
    fun i hi' ↦ ?_⟩
  · have := hG.2.2.2.2.2.2 _ hi
    rw [getElem!_pos W.s.mem.g.first _ hi]
    simpa [firstOff] using this
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact out_ga (hframe H) _ (by omega)

/-- The regions of a cut over `rsCov`. -/
theorem regions_rsCov {B : Cut2} (hrs : B.rs = rsCov) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, 2808), (g 20, 272), (g 50, 648), (g 51, 16), (g 59, 8),
      (g 60, 8)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsCov, rsW]

/-- The regions of a cut over `rsCov` at the kit's ghosts, the stride and the first power of
`j`. -/
theorem regions_rsCov' {B : Cut2} (hrs : B.rs = rsCov) {g : Nat → BitVec 64} (hg : Gh (px W) g)
    {j : Nat} (h59 : g 59 = strideA W j) (h60 : g 60 = firstA W j) {d : MachineData} :
    (B.envAt k g d).regions = [(W.c.R - 8#64, 2808), (W.c.sa, 272), (W.c.ga, 648),
      (addrOf spillLabel, 16), (strideA W j, 8), (firstA W j, 8)] := by
  rw [regions_rsCov (k := k) hrs, hg.base, hg.sa, (wgh hg).ga, (wgh hg).lk, h59, h60]
  rfl

/-- **The stride and the first power, new** at a product's edge (index 4 on). -/
theorem cov_fresh (H : WPre W) {B : Cut2} (hrs : B.rs = rsCov) (hro : B.ro = [2, 3, 4, 5])
    (hBorn : B.born = [])
    {g : Nat → BitVec 64} (hg : Gh (px W) g) {j : Nat} (hj : j / 64 < W.s.mem.g.strides.size)
    (h59 : g 59 = strideA W j) (h60 : g 60 = firstA W j) {d : MachineData}
    (hk : Kept W.m.dmem d.dmem) : Fresh2 W.m d (Out (pctx W)) B g 4 := by
  obtain ⟨hwS, hnS, haSF, haSS, hoS⟩ := stride_facts H hj
  obtain ⟨hwF, hnF, haFF, haFS, hoF⟩ := first_facts H j
  have hreg : (B.regions g) = _ := regions_rsCov' (k := 0) (d := d) hrs hg h59 h60
  have hmap : ∀ {a : BitVec 64} {v : Nat}, WordAt W.m.dmem a 8 v → Mapped d.dmem a 8 :=
    fun hw i hi ↦ hk _ (hw.1 i hi)
  intro r hr b n hb
  rw [hreg] at hb
  have hr6 : r < 6 := (List.getElem?_eq_some_iff.mp hb).1
  have hapart : ∀ {a : BitVec 64}, Apart a 8 (W.c.R - 8#64) 2808 → Apart a 8 W.c.sa 272 →
      ∀ r, r ∈ B.ro → ∀ r2 b2 n2, r2 ≠ r → (B.regions g)[r2]? = some (b2, n2) →
        (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart a 8 b2 n2 := by
    intro a h0 h1 r hrro r2 b2 n2 _ hb2 hor
    rw [hreg] at hb2
    have hr26 : r2 < 6 := (List.getElem?_eq_some_iff.mp hb2).1
    rcases hor with h | h
    · exact absurd hrro h
    rw [hro] at h
    interval_cases r2 <;> simp at h <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · exact h0
    · exact h1
  interval_cases r <;> try omega
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨hmap hwS, hnS, hapart haSF haSS 4 (by rw [hro]; decide), fun _ ↦ hoS,
      fun h ↦ absurd h (by rw [hBorn]; simp)⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨hmap hwF, hnF, hapart haFF haFS 5 (by rw [hro]; decide), fun _ ↦ hoF,
      fun h ↦ absurd h (by rw [hBorn]; simp)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
