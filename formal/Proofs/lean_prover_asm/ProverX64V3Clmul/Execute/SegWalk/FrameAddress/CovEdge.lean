module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Steps
public import ProverX64V3Clmul.Execute.SegWalk.CovKit
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the edge to the product

`cov_at`: the entry walk's leaf at 292, `k < MAX_CELLS` and the table covering `k`, is at the
cut `cov`: the stride `strides[k / 64]` (region 5, ghost 24) and the first power `first[k % 64]`
(region 6, ghost 25), read-only, new at the edge (`σCov`; the edge's facts are `CovKit`'s).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : HCtx} {o : Nat}

/-! ## The new regions -/

/-- The ghosts after the edge. -/
abbrev gC1 (k : Nat) (c : HCtx) (o : Nat) : Nat → BitVec 64 := gOf σCov (E0 k c o)

theorem gC1_eq {j : Nat} (h24 : j ≠ 24) (h25 : j ≠ 25) : gC1 k c o j = gE c o j := by
  show (sv σCov j).eval (E0 k c o) = _
  rw [σCov_eq]
  simp only [sv, List.lookup, beq_false_of_ne h24, beq_false_of_ne h25, Option.getD_none]
  rfl

theorem gC1_gh (H : HandlerPre c) : Gh c o (gC1 k c o) := by
  have hg := gE_gh (o := o) H
  exact ⟨(gC1_eq (by decide) (by decide)).trans hg.base, (gC1_eq (by decide) (by decide)).trans hg.sa,
    (gC1_eq (by decide) (by decide)).trans hg.q, (gC1_eq (by decide) (by decide)).trans hg.ga,
    (gC1_eq (by decide) (by decide)).trans hg.lk, (gC1_eq (by decide) (by decide)).trans hg.fp,
    (gC1_eq (by decide) (by decide)).trans hg.prog, (gC1_eq (by decide) (by decide)).trans hg.pc,
    (gC1_eq (by decide) (by decide)).trans hg.o, (gC1_eq (by decide) (by decide)).trans hg.ns,
    (gC1_eq (by decide) (by decide)).trans hg.sp⟩

/-- The stride's address. -/
abbrev strideA (c : HCtx) (o : Nat) : BitVec 64 := CovKit.strideAt c (c.fp + o)

/-- The first power's address. -/
abbrev firstA (c : HCtx) (o : Nat) : BitVec 64 := CovKit.firstAt c (c.fp + o)

theorem gC1_24 (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456) :
    gC1 k c o 24 = strideA c o := by
  obtain ⟨h30, h33, -⟩ := E0_vars (k := k) (o := o) H
  obtain ⟨hfp, ho, -⟩ := nums H hh
  show (sv σCov 24).eval (E0 k c o) = _
  rw [σCov_eq]
  simp only [sv, List.lookup, beq_self_eq_true, Option.getD_some]
  rw [strideSym_eval h30 h33 hfp ho hk]
  rw [show (E0 k c o).vars 35 = c.gh.strides from (gE_gh (o := o) H).sp]

theorem gC1_25 (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456) :
    gC1 k c o 25 = firstA c o := by
  obtain ⟨h30, h33, -⟩ := E0_vars (k := k) (o := o) H
  obtain ⟨hfp, ho, -⟩ := nums H hh
  show (sv σCov 25).eval (E0 k c o) = _
  rw [σCov_eq]
  simp only [sv, List.lookup, show (25 == 24) = false from rfl, beq_self_eq_true,
    Option.getD_some]
  rw [firstSym_eval h30 h33 hfp ho hk]
  rw [show (E0 k c o).base 3 = c.ga by simp [Env.base, E0_regions (k := k) (o := o) H]]

/-- The regions of a cut over `covRs`. -/
theorem regions_covRs {B : Cut2} (hrs : B.rs = covRs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes + 8), (g 20, 272), (g 21, 8), (g 22, 648),
      (g 23, 16), (g 24, 8), (g 25, 8)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, covRs, rs]

/-- The lookup's alignment, as the cuts' bound states it. -/
theorem lk_bound (H : HandlerPre c) {env : Env} (hb : env.base 4 = addrOf spillLabel) :
    ((alignFact 4 16).1.eval env).toNat < (alignFact 4 16).2 := by
  have hlk := H.on.consts.1 spillLabel (by simp [lookupLabels, spillLabel])
  show (BinOp.apply .and .W64 (env.base 4 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := hlk.2.1
  omega

/-! ## The edge -/

omit [Host] in
theorem cov_ro : cov.ro = [2, 3, 4, 5, 6] := rfl

omit [Host] in
theorem cov_aliases : cov.aliases = covAliases := rfl

omit [Host] in
theorem cov_bounds : cov.bounds = [alignFact 4 16] := rfl

/-- The regions of `cov` at the edge's ghosts. -/
theorem cov_regions (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456)
    {d : MachineData} :
    (cov.envAt k (gC1 k c o) d).regions = [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, 8),
      (c.ga, 648), (addrOf spillLabel, 16), (strideA c o, 8), (firstA c o, 8)] := by
  have hg := gC1_gh (k := k) (o := o) H
  rw [regions_covRs (k := k) (B := cov) rfl, hg.base, hg.sa, hg.q, hg.ga, hg.lk,
    gC1_24 H hh hk, gC1_25 H hh hk]

/-- The stride and the first power, new at the edge. -/
theorem cov_fresh (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456)
    (hj : (c.fp + o) / 64 < c.s.mem.g.strides.size) {d : MachineData}
    (hsame : ∀ p, d.dmem.get? p = c.m0.dmem.get? p) :
    Fresh2 c.m0 d (Out c) cov (gC1 k c o) 5 :=
  CovKit.fresh_cov (B := cov) (g := gC1 k c o) (pre := [(c.R - 8#64, frameBytes + 8), (c.sa, 272),
      (c.q, 8), (c.ga, 648), (addrOf spillLabel, 16)]) H.toHFrame hj
    (cov_regions (k := k) (d := d) H hh hk) rfl rfl
    (fun r h2 h7 ↦ by have h7 : r < 7 := h7; rw [cov_ro]; interval_cases r <;> decide) rfl
    fun p hp ↦ by rw [hsame]; exact hp

/-- The aliases at the edge: the new regions' bases are the addresses the code forms. -/
theorem cov_alias (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456)
    {d : MachineData} : ∀ q ∈ cov.aliases, q.1.eval (cov.envAt k (gC1 k c o) d) =
      (cov.envAt k (gC1 k c o) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨hfp, ho, -⟩ := nums H hh
  have hg := gC1_gh (k := k) (o := o) H
  have hreg := cov_regions (k := k) (d := d) H hh hk
  have hb : ∀ r b n, (cov.envAt k (gC1 k c o) d).regions[r]? = some (b, n) →
      (cov.envAt k (gC1 k c o) d).base r = b := fun _ _ _ h ↦ Env.base_eq h
  have g30 : (cov.envAt k (gC1 k c o) d).vars 30 = BitVec.ofNat 64 c.fp := hg.fp
  have g33 : (cov.envAt k (gC1 k c o) d).vars 33 = BitVec.ofNat 64 o := hg.o
  exact CovKit.alias_cov (p := 5) (by rw [cov_aliases, covAliases_eq])
    (by
      rw [strideSym_eval g30 g33 hfp ho hk, hb 5 _ 8 (by rw [hreg]; rfl)]
      show gC1 k c o 35 + _ = _
      rw [hg.sp])
    (by
      rw [firstSym_eval g30 g33 hfp ho hk, hb 6 _ 8 (by rw [hreg]; rfl), hb 3 _ 648
        (by rw [hreg]; rfl)])

theorem cov_bound (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456)
    {d : MachineData} :
    ∀ q ∈ cov.bounds, (q.1.eval (cov.envAt k (gC1 k c o) d)).toNat < q.2 := by
  intro q hq
  rw [cov_bounds, List.mem_singleton] at hq
  subst hq
  exact lk_bound H (Env.base_eq (by rw [cov_regions H hh hk]; rfl))

/-- **The edge to the product**: the entry walk's leaf at 292, the table covering `k`, is at
`cov`. -/
theorem cov_at (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) {st' : MachineState}
    (hm : Match (E0 k c o) wEntry.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + 292))
    (hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c o) = true)
    (hc2 : (SBool.cmp .ult .W64 kSum (.lit 268435456)).eval (E0 k c o) = true) :
    (c.fp + o) / 64 < c.s.mem.g.strides.size ∧ c.fp + o < 268435456 ∧
      At2 k c.m0 8 (Out c) NoH cov (P0 c o) (gC1 k c o) st' := by
  obtain ⟨h30, h33, h34⟩ := E0_vars (k := k) (o := o) H
  obtain ⟨hfp, ho, hns⟩ := nums H hh
  rw [kLt_eval h30 h33 hfp ho] at hc2
  have hk : c.fp + o < 268435456 := of_decide_eq_true hc2
  rw [cover_eval h30 h33 hfp ho hk h34 hns] at hc1
  have hj : (c.fp + o) / 64 < c.s.mem.g.strides.size := of_decide_eq_true hc1
  refine ⟨hj, hk, ?_⟩
  have hwf : (E0 k c o).WFRo := entry_wf H (gE_gh H)
  have hsame : ∀ p, st'.data.dmem.get? p = c.m0.dmem.get? p := fun p ↦
    hm.sameOutside_within (lim := []) hwf (by rw [writesWithin, ok_entryCov_mem]; rfl) p
      fun ⟨q, hq, _⟩ ↦ by cases hq
  exact (entry_at (k := k) H hh).next (B := cov) (σ := σCov) (p := 5) (lim := []) hm hpc
    ok_entryCov.1 (cov_fresh H hh hk hj hsame) (cov_alias H hh hk) (cov_bound H hh hk)
    (fun a ha ↦ .inl (covered_all (σ := σCov) (ex := []) (fun _ _ ↦ rfl) ok_entryCov.2
      (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
    ⟨gC1_gh H, hsame, hm.df.trans H.on.df.df⟩

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
