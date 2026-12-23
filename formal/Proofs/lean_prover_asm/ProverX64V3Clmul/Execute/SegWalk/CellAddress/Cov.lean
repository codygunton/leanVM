module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Steps
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Arith
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the product

`cov_at`: the entry walk's leaf at 829, `c < MAX_CELLS` and the table covering `c`, is at the cut
`cov`: the stride `strides[c / 64]` (region 5, ghost 24) and the first power `first[c % 64]`
(region 6, ghost 25), read-only, new at the edge (`σCov`), as `FrameAddress.cov_at`'s.
`cov_pw`: their product in R14 is the table's power `pow c` (`pow_of_words`), at `pw`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open FrameAddress (Out NoH frameBytes spillLabel kHi kSum kLt_eval cover_eval strideSym firstSym
  strideSym_eval firstSym_eval stride_facts first_facts load_entry lk_bound strideA firstA
  covers_iff pow_of_words edgeOk2_lim toNat_ofNat_lt)

public section

variable [Host] {k : Nat} {c : HCtx} {ptr cell : Nat}

omit [Host] in
theorem σCov_eq : σCov = [(24, strideSym), (25, firstSym)] := rfl

/-- The ghosts after the edge. -/
abbrev gC1 (k : Nat) (c : HCtx) (ptr cell : Nat) : Nat → BitVec 64 := gOf σCov (E0 k c ptr cell)

theorem gC1_eq {j : Nat} (h24 : j ≠ 24) (h25 : j ≠ 25) : gC1 k c ptr cell j = gE c ptr cell j := by
  show (sv σCov j).eval (E0 k c ptr cell) = _
  rw [σCov_eq]
  simp only [sv, List.lookup, beq_false_of_ne h24, beq_false_of_ne h25, Option.getD_none]
  rfl

theorem gC1_gh (H : HandlerPre c) : Gh c ptr cell (gC1 k c ptr cell) :=
  have hne : ∀ j ∈ ghK, j ≠ 24 ∧ j ≠ 25 := by decide
  (gE_gh H).of_eq fun j hj ↦ gC1_eq (hne j hj).1 (hne j hj).2

theorem gC1_24 (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell)
    (hk : c.fp + cell < 268435456) : gC1 k c ptr cell 24 = strideA c cell := by
  have hg := gE_gh (ptr := ptr) (cell := cell) H
  obtain ⟨hfp, hcl, -⟩ := nums H hh
  show (sv σCov 24).eval (E0 k c ptr cell) = _
  rw [σCov_eq]
  simp only [sv, List.lookup, beq_self_eq_true, Option.getD_some]
  rw [strideSym_eval hg.fp hg.cell hfp hcl hk]
  rw [show (E0 k c ptr cell).vars 35 = c.gh.strides from hg.sp]

theorem gC1_25 (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell)
    (hk : c.fp + cell < 268435456) : gC1 k c ptr cell 25 = firstA c cell := by
  have hg := gE_gh (ptr := ptr) (cell := cell) H
  obtain ⟨hfp, hcl, -⟩ := nums H hh
  show (sv σCov 25).eval (E0 k c ptr cell) = _
  rw [σCov_eq]
  simp only [sv, List.lookup, show (25 == 24) = false from rfl, beq_self_eq_true,
    Option.getD_some]
  rw [firstSym_eval hg.fp hg.cell hfp hcl hk]
  rw [show (E0 k c ptr cell).base 3 = c.ga by simp [Env.base, E0_regions (k := k) H]]

omit [Host] in
theorem cov_ro : cov.ro = [2, 3, 4, 5, 6] := rfl

/-- The regions of `cov` at the edge's ghosts. -/
theorem cov_regions (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell)
    (hk : c.fp + cell < 268435456) {d : MachineData} :
    (cov.envAt k (gC1 k c ptr cell) d).regions = [(c.R - 8#64, frameBytes + 8), (c.sa, 272),
      (c.q, hintRead), (c.ga, 648), (addrOf spillLabel, 16), (strideA c cell, 8),
      (firstA c cell, 8)] := by
  have hg := gC1_gh (k := k) (ptr := ptr) (cell := cell) H
  have e : (cov.envAt k (gC1 k c ptr cell) d).regions =
      [(gC1 k c ptr cell 17, frameBytes + 8), (gC1 k c ptr cell 20, 272),
        (gC1 k c ptr cell 21, hintRead), (gC1 k c ptr cell 22, 648), (gC1 k c ptr cell 23, 16),
        (gC1 k c ptr cell 24, 8), (gC1 k c ptr cell 25, 8)] := by
    simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, cov, mkCut, rs]
  rw [e, hg.base, hg.sa, hg.q, hg.ga, hg.lk, gC1_24 H hh hk, gC1_25 H hh hk]

/-- The stride and the first power, new at the edge. -/
theorem cov_fresh (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell)
    (hk : c.fp + cell < 268435456) (hj : (c.fp + cell) / 64 < c.s.mem.g.strides.size)
    {d : MachineData} (hsame : ∀ p, d.dmem.get? p = c.m0.dmem.get? p) :
    Fresh2 c.m0 d (Out c) cov (gC1 k c ptr cell) 5 := by
  obtain ⟨hwS, hnS, haSF, haSS, hoS⟩ := stride_facts (o := cell) H hj
  obtain ⟨hwF, hnF, haFF, haFS, hoF⟩ := first_facts (o := cell) H
  have hreg : (cov.regions (gC1 k c ptr cell)) = _ := cov_regions (k := k) (d := d) H hh hk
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
      ∀ r, 5 ≤ r → r ∈ cov.ro → ∀ r2 b2 n2, r2 ≠ r →
        (cov.regions (gC1 k c ptr cell))[r2]? = some (b2, n2) →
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
theorem cov_alias (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell)
    (hk : c.fp + cell < 268435456) {d : MachineData} :
    ∀ q ∈ cov.aliases, q.1.eval (cov.envAt k (gC1 k c ptr cell) d) =
      (cov.envAt k (gC1 k c ptr cell) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨hfp, hcl, -⟩ := nums H hh
  have hg := gC1_gh (k := k) (ptr := ptr) (cell := cell) H
  have hreg := cov_regions (k := k) (d := d) H hh hk
  have hb : ∀ r b n, (cov.envAt k (gC1 k c ptr cell) d).regions[r]? = some (b, n) →
      (cov.envAt k (gC1 k c ptr cell) d).base r = b := fun _ _ _ h ↦ Env.base_eq h
  have g30 : (cov.envAt k (gC1 k c ptr cell) d).vars 30 = BitVec.ofNat 64 c.fp := hg.fp
  have g33 : (cov.envAt k (gC1 k c ptr cell) d).vars 33 = BitVec.ofNat 64 cell := hg.cell
  intro q hq
  rw [show cov.aliases = [(strideSym, 5, 0), (firstSym, 6, 0)] from rfl] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show strideSym.eval _ = _ + BitVec.ofInt 64 0
    rw [strideSym_eval g30 g33 hfp hcl hk, hb 5 _ 8 (by rw [hreg]; rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show gC1 k c ptr cell 35 + _ = _
    rw [hg.sp]
  · show firstSym.eval _ = _ + BitVec.ofInt 64 0
    rw [firstSym_eval g30 g33 hfp hcl hk, hb 6 _ 8 (by rw [hreg]; rfl), hb 3 _ 648
      (by rw [hreg]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The edge to the product**: the entry walk's leaf at 829, the table covering `c`, is at
`cov`. -/
theorem cov_at (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell) {st' : MachineState}
    (hm : Match (E0 k c ptr cell) wEntry.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + 829))
    (hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c ptr cell) = true)
    (hc2 : (SBool.cmp .ult .W64 kSum (.lit 268435456)).eval (E0 k c ptr cell) = true) :
    (c.fp + cell) / 64 < c.s.mem.g.strides.size ∧ c.fp + cell < 268435456 ∧
      At2 k c.m0 8 (Out c) NoH cov (P0 c ptr cell) (gC1 k c ptr cell) st' := by
  have hg := gE_gh (ptr := ptr) (cell := cell) H
  have hc1o := hc1
  obtain ⟨hfp, hcl, -, hns⟩ := nums H hh
  rw [kLt_eval hg.fp hg.cell hfp hcl] at hc2
  have hk : c.fp + cell < 268435456 := of_decide_eq_true hc2
  rw [cover_eval hg.fp hg.cell hfp hcl hk hg.ns hns] at hc1
  have hj : (c.fp + cell) / 64 < c.s.mem.g.strides.size := of_decide_eq_true hc1
  refine ⟨hj, hk, ?_⟩
  have hA := entry_at (k := k) H hh
  have hreg := E0_regions (k := k) (ptr := ptr) (cell := cell) H
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hb1 : (E0 k c ptr cell).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  -- The flag's byte, or'd with `0`: as it was.
  have hflag : st'.data.dmem.get? (c.sa + 264#64) = c.m0.dmem.get? (c.sa + 264#64) := by
    have hw := hm.bytesAt_write (r := 1) (o := 264) (n := 1) hb1 (by decide) ok_entryCov_flag 0
      (by simp)
    rw [show BitVec.ofNat 64 264 = 264#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] at hw
    rw [hw]
    have hm0 : (c.m0.dmem.get? (c.sa + 264#64)).isSome := by
      exact H.on.held.mapped (c.sa, segBytes) List.mem_cons_self 264
        (by show 264 < segBytes; decide)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm0
    rw [hb]
    simp only [List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero]
    have hl : (Sym.load 1 264 1).eval (E0 k c ptr cell) = BitVec.ofNat 64 b.toNat := by
      show (E0 k c ptr cell).load 1 264 1 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb1]
      simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero, BitVec.add_zero]
      rw [show (E0 k c ptr cell).mem0 = c.m0.dmem from rfl,
        show BitVec.ofNat 64 264 = 264#64 from rfl, hb]
      rfl
    show some (Sym.byteOf (BinOp.apply .or .W8 ((Sym.load 1 264 1).eval (E0 k c ptr cell))
      (BinOp.apply .merge .W8 _ (if (SBool.cmp .ult .W64 kHi (.var 34)).not.eval
        (E0 k c ptr cell) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) 0) = some b
    have hn : (SBool.cmp .ult .W64 kHi (.var 34)).not.eval (E0 k c ptr cell) = false := by
      show (!_) = false
      rw [hc1o]
      rfl
    rw [hn, hl]
    have hor : ∀ x y : BitVec 64, BinOp.apply .or .W8 x y = ext .W8 (low .W8 x ||| low .W8 y) :=
      fun _ _ ↦ rfl
    rw [hor, Arith.Put.low8_merge]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [Sym.byteOf, ext, low, Width.bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have := b.toNat_lt
    simp [BitVec.toNat_setWidth]
  have hsame : ∀ p, st'.data.dmem.get? p = c.m0.dmem.get? p := fun p ↦ by
    by_cases hp : InRange (c.sa + 264#64) 1 p
    · have : p = c.sa + 264#64 := by
        have h := hp
        unfold InRange at h
        have : p - (c.sa + 264#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        rw [← BitVec.sub_add_cancel p (c.sa + 264#64), this, BitVec.zero_add]
      rw [this]
      exact hflag
    · refine hm.sameOutside_within hA.wf (edgeOk2_lim ok_entryCov.1) p
        fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp ?_
      simp only [limAbandon, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have e : (c.sa + 264#64).toNat = c.sa.toNat + 264 :=
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 264) (by unfold NoWrap at hnwS; omega)
      have hnw1 : NoWrap (c.sa + 264#64) 1 := by
        unfold NoWrap at hnwS ⊢; rw [e]; omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw1, e]
      dsimp only at h1 h2
      omega
  exact hA.next (B := cov) (σ := σCov) (p := 5) (lim := limAbandon) hm hpc
    ok_entryCov.1 (cov_fresh H hh hk hj hsame) (cov_alias H hh hk)
    (fun q hq ↦ by
      rw [show cov.bounds = [alignFact 4 16] from rfl, List.mem_singleton] at hq
      subst hq
      exact lk_bound H (Env.base_eq (by rw [cov_regions H hh hk]; rfl)))
    (fun a ha ↦ .inl (covered_all (σ := σCov) (ex := []) (fun _ _ ↦ rfl) ok_entryCov.2
      (ha.elim id False.elim)))
    (by unfold P0; exact ⟨gC1_gh H, hsame, hm.df.trans H.on.df⟩)


omit [Host] in
/-- `kOf`'s lane is the word. -/
theorem kOf_lane (w : BitVec 64) : (ProverAsm.FieldE.kOf w).lane.toBitVec = w := rfl

/-- **From the product to the power**: R14, the product of the stride and the first power, is the
table's `pow c`; the machine as at the entry. -/
theorem cov_pw (hp : Placed code k) (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q ptr cell)
    (hk : c.fp + cell < 268435456) (hj : (c.fp + cell) / 64 < c.s.mem.g.strides.size)
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH cov (P0 c ptr cell) (gC1 k c ptr cell) st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g, At2 k c.m0 8 (Out c) NoH pw (PW c ptr cell) g st')
      st := by
  obtain ⟨hg, hsame, hdf⟩ := hA.p
  refine hA.walk hp wCov ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hreg := cov_regions (k := k) (d := st.data) H hh hk
  have hsame' : ∀ p, st'.data.dmem.get? p = c.m0.dmem.get? p := fun p ↦
    (hm.sameOutside_within (lim := []) hA.wf (by rw [writesWithin, ok_cov_mem]; rfl) p
      fun ⟨q, hq, _⟩ ↦ by cases hq).trans (hsame p)
  have hcov : c.s.mem.g.covers (c.fp + cell) = true := (covers_iff _ _).2 hj
  have hb5 : (cov.envAt k (gC1 k c ptr cell) st.data).base 5 = strideA c cell :=
    Env.base_eq (by rw [hreg]; rfl)
  have hb6 : (cov.envAt k (gC1 k c ptr cell) st.data).base 6 = firstA c cell :=
    Env.base_eq (by rw [hreg]; rfl)
  have hwS := (stride_facts (o := cell) H hj).1
  have hwF := (first_facts (o := cell) H).1
  have h41 : gOf (σPow wCov.S0) (cov.envAt k (gC1 k c ptr cell) st.data) 41 =
      (growPow c.s (cc c cell)).1.lane.toBitVec := by
    show (sv (σPow wCov.S0) 41).eval _ = _
    simp only [sv, σPow, List.lookup, beq_self_eq_true, Option.getD_some]
    rw [ok_cov_r14, ProverX64V3Clmul.Field.Inv.eval_mulT, load_entry hsame hb5 hwS,
      load_entry hsame hb6 hwF, growPow_covered hcov]
    refine (kOf_lane _).symm.trans (congrArg (fun x : LeanVM.Parameters.K ↦ x.lane.toBitVec) ?_)
    refine pow_of_words ?_ ?_
    · rw [getElem!_pos c.s.mem.g.strides _ hj, toNat_ofNat_lt (UInt64.toNat_lt_size _)]
    · rw [toNat_ofNat_lt (UInt64.toNat_lt_size _)]
  have hg' : Gh c ptr cell (gOf (σPow wCov.S0) (cov.envAt k (gC1 k c ptr cell) st.data)) :=
    hg.over (B := cov) (by decide)
  refine .done _ ⟨_, hA.next (B := pw) (σ := σPow wCov.S0) (p := 5) (lim := []) hm hpc
    ok_covPw.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by
      rw [show pw.bounds = [alignFact 4 16] from rfl, List.mem_singleton] at hq
      subst hq
      exact lk_bound H (Env.base_eq (by rw [regions_rs (k := k) rfl, hg'.lk]; rfl)))
    (fun a ha ↦ .inl (covered_all (σ := σPow wCov.S0) (ex := []) (fun _ _ ↦ rfl) ok_covPw.2
      (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
    ⟨hg', hm.df.trans hdf, by unfold maxCells; omega, h41, ?_⟩⟩
  rw [growPow_covered hcov]
  exact ⟨c.σ, c.h, c.tb, step_refl H hsame'⟩

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
