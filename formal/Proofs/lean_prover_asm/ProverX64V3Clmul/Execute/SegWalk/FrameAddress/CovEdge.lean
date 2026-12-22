module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Steps
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the edge to the product

`cov_at`: the entry walk's leaf at 292, `k < MAX_CELLS` and the table covering `k`, is at the
cut `cov`: the stride `strides[k / 64]` (region 5, ghost 24) and the first power `first[k % 64]`
(region 6, ghost 25), read-only, new at the edge (`σCov`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells)

public section

/-! ## Sub-ranges -/

theorem sub_toNat {b : BitVec 64} {n off n' : Nat} (hnw : NoWrap b n) (hle : off + n' ≤ n)
    (h0 : 0 < n') : (b + BitVec.ofNat 64 off).toNat = b.toNat + off :=
  ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold NoWrap at hnw; omega)

theorem nw_sub {b : BitVec 64} {n off n' : Nat} (hnw : NoWrap b n) (hle : off + n' ≤ n)
    (h0 : 0 < n') : NoWrap (b + BitVec.ofNat 64 off) n' := by
  unfold NoWrap at *; rw [sub_toNat hnw hle h0]; omega

theorem apart_sub' {b X : BitVec 64} {n m off n' : Nat} (hnw : NoWrap b n) (hle : off + n' ≤ n)
    (h0 : 0 < n') (h : Apart b n X m) : Apart (b + BitVec.ofNat 64 off) n' X m := by
  unfold Apart at *; rw [sub_toNat hnw hle h0]; omega

variable [Host] {k : Nat} {c : HCtx} {o : Nat}

theorem not_out_sub {b : BitVec 64} {n off n' : Nat} (hle : off + n' ≤ n)
    (hbig : ∀ i < n, ¬ Out c (b + BitVec.ofNat 64 i)) :
    ∀ i < n', ¬ Out c (b + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hbig _ (by omega)

/-- A block of the g-power table is no byte of the callees' outer memory. -/
theorem out_gblock (H : HandlerPre c) {r : Region} (hr : r ∈ c.gh.blocks c.s.mem.g) :
    ∀ i < r.2, ¬ Out c (r.1 + BitVec.ofNat 64 i) := by
  have hm : r ∈ c.regs := by simp [segRegions, hr]
  have hd : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((((c.sa, segBytes) :: (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) :: pageRegs c.pg c.n) ++
        c.h.blocks) ++ c.gh.blocks c.s.mem.g) := H.on.held.disj.2
  exact not_out H.toHFrame (H.on.held.disj.1 r hm)
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨r, hm, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (below_of_window H.toHFrame (H.on.stack r hm))
    (fun r' hr' ↦ ((List.pairwise_append.1 hd).2.2 r' (by
      rcases List.mem_append.1 hr' with h | h <;> simp [h]) r hr).symm)
    (fun x hx ↦ by rw [List.mem_singleton.1 hx]; exact H.on.held.offTable r hm)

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
abbrev strideA (c : HCtx) (o : Nat) : BitVec 64 :=
  c.gh.strides + BitVec.ofNat 64 (8 * ((c.fp + o) / 64))

/-- The first power's address. -/
abbrev firstA (c : HCtx) (o : Nat) : BitVec 64 :=
  c.ga + BitVec.ofNat 64 (136 + 8 * ((c.fp + o) % 64))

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

/-- The stride's 8 bytes: in the strides' block. -/
theorem stride_facts (H : HandlerPre c) (hj : (c.fp + o) / 64 < c.s.mem.g.strides.size) :
    WordAt c.m0.dmem (strideA c o) 8 c.s.mem.g.strides[(c.fp + o) / 64].lane.toNat ∧
      NoWrap (strideA c o) 8 ∧ Apart (strideA c o) 8 (frameReg c.R).1 (frameReg c.R).2 ∧
      Apart (strideA c o) 8 c.sa 272 ∧ ∀ i < 8, ¬ Out c (strideA c o + BitVec.ofNat 64 i) := by
  have hG := H.on.held.gpow
  have hb : (c.gh.strides, 8 * c.gh.cap.toNat) ∈ c.gh.blocks c.s.mem.g := List.mem_cons_self
  have hm : (c.gh.strides, 8 * c.gh.cap.toNat) ∈ c.regs := by simp [segRegions, hb]
  have hnw := H.on.held.disj.1 _ hm
  have hcap : c.s.mem.g.strides.size ≤ c.gh.cap.toNat := hG.1.2.2.2
  have hle : 8 * ((c.fp + o) / 64) + 8 ≤ 8 * c.gh.cap.toNat := by omega
  refine ⟨by simpa using hG.2.2.1 _ hj, nw_sub hnw hle (by decide),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm (H.frame.seg _ hm)),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
      ((List.pairwise_cons.1 H.on.held.disj.2).1 (c.gh.strides, 8 * c.gh.cap.toNat)
        (by simp [hb]))),
    not_out_sub hle (out_gblock H hb)⟩

/-- The first power's 8 bytes: in the g-power table. -/
theorem first_facts (H : HandlerPre c) :
    WordAt c.m0.dmem (firstA c o) 8 c.s.mem.g.first[(c.fp + o) % 64]!.lane.toNat ∧
      NoWrap (firstA c o) 8 ∧ Apart (firstA c o) 8 (frameReg c.R).1 (frameReg c.R).2 ∧
      Apart (firstA c o) 8 c.sa 272 ∧ ∀ i < 8, ¬ Out c (firstA c o + BitVec.ofNat 64 i) := by
  have hG := H.on.held.gpow
  have hm : (c.ga, gpowBytes) ∈ c.regs := by simp [segRegions]
  have hnw := H.on.held.disj.1 _ hm
  have h64 := hG.2.2.2.2.2.1
  have hi : (c.fp + o) % 64 < c.s.mem.g.first.size := by rw [h64]; exact Nat.mod_lt _ (by decide)
  have hle : 136 + 8 * ((c.fp + o) % 64) + 8 ≤ gpowBytes := by
    have := Nat.mod_lt (c.fp + o) (show 0 < 64 by decide); simp only [gpowBytes]; omega
  refine ⟨?_, nw_sub hnw hle (by decide),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm (H.frame.seg _ hm)),
    apart_sub' hnw hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
      ((List.pairwise_cons.1 H.on.held.disj.2).1 (c.ga, gpowBytes) (by simp))),
    not_out_sub hle (out_ga H.toHFrame)⟩
  have := hG.2.2.2.2.2.2 _ hi
  rw [getElem!_pos c.s.mem.g.first _ hi]
  simpa [firstOff] using this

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
    Fresh2 c.m0 d (Out c) cov (gC1 k c o) 5 := by
  obtain ⟨hwS, hnS, haSF, haSS, hoS⟩ := stride_facts H hj
  obtain ⟨hwF, hnF, haFF, haFS, hoF⟩ := first_facts (o := o) H
  have hreg : (cov.regions (gC1 k c o)) = _ := cov_regions (k := k) (d := d) H hh hk
  have hmap : ∀ {a : BitVec 64} {v : Nat}, WordAt c.m0.dmem a 8 v → Mapped d.dmem a 8 :=
    fun hw i hi ↦ by rw [hsame]; exact hw.1 i hi
  intro r hr b n hb
  rw [hreg] at hb
  have hr7 : r < 7 := (List.getElem?_eq_some_iff.mp hb).1
  have hro : ∀ r2, r2 ≠ 0 → r2 ≠ 1 → r2 ∈ cov.ro ∨ 6 < r2 := fun r2 h0 h1 ↦ by
    rw [cov_ro]; by_cases h : r2 ≤ 6
    · left; interval_cases r2 <;> simp_all
    · right; omega
  have hapart : ∀ {a : BitVec 64}, Apart a 8 (c.R - 8#64) (frameBytes + 8) → Apart a 8 c.sa 272 →
      ∀ r, 5 ≤ r → r ∈ cov.ro → ∀ r2 b2 n2, r2 ≠ r → (cov.regions (gC1 k c o))[r2]? = some (b2, n2) →
        (r ∉ cov.ro ∨ r2 ∉ cov.ro) → Apart a 8 b2 n2 := by
    intro a h0 h1 r _ hrro r2 b2 n2 _ hb2 hor
    rw [hreg] at hb2
    have hr27 : r2 < 7 := (List.getElem?_eq_some_iff.mp hb2).1
    rcases hor with h | h
    · exact absurd hrro h
    by_cases e0 : r2 = 0
    · subst e0; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2; exact h0
    by_cases e1 : r2 = 1
    · subst e1; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2; exact h1
    rcases hro r2 e0 e1 with h' | h'
    · exact absurd h' h
    · omega
  interval_cases r <;> try omega
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨hmap hwS, hnS, hapart haSF haSS 5 le_rfl (by rw [cov_ro]; decide), fun _ ↦ hoS,
      fun h ↦ by cases h⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨hmap hwF, hnF, hapart haFF haFS 6 (by decide) (by rw [cov_ro]; decide), fun _ ↦ hoF,
      fun h ↦ by cases h⟩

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
  intro q hq
  rw [cov_aliases, covAliases_eq] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show strideSym.eval _ = _ + BitVec.ofInt 64 0
    rw [strideSym_eval g30 g33 hfp ho hk, hb 5 _ 8 (by rw [hreg]; rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show gC1 k c o 35 + _ = _
    rw [hg.sp]
  · show firstSym.eval _ = _ + BitVec.ofInt 64 0
    rw [firstSym_eval g30 g33 hfp ho hk, hb 6 _ 8 (by rw [hreg]; rfl), hb 3 _ 648
      (by rw [hreg]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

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
    ⟨gC1_gh H, hsame, hm.df.trans H.on.df⟩

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
