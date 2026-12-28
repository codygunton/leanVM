module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Pow
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s allocation path (x86-64): `g_grow`, `g_note` and `ensure`, from `chk2`

`chk2_end`: from `chk2` (4258, `fp + ptr < MAX_CELLS`) to the path's end. The region's check
`next_free' ≤ MAX_CELLS` (else `ExecError::new`, `err2_at`), then `g_grow(next_free')` and the
cover test of `next_free`:

- not covered: the flag set, `ensure`, at `join1` (`noteS_uncov`);
- covered: `g_grow`'s flag at `cov1` (the stride and the first power new, `cov_at`), the cache's
  insert of their product `g^next_free` (`ins_at`, as `FrameAddress.ins_at`), `ensure`
  (`ins_join`), at `join1`;

then `join1_end`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH edgeOk2_lim toNat_ofNat_lt wordAt_lt)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size nf : Nat}

/-! ## The scalars a walk writes -/

/-- **`ensure`'s `used`** written by a leaf (`usedS`), `used` `u` at the cut: `max u next_free'`. -/
theorem used_word (H : PathPre c ptr size nf) {E : Env} {S : SState} {d : MachineData}
    (hm : Match E S d) (hb1 : E.regions[1]? = some (c.sa, 272))
    (hw : ∀ i < 8, findWrite 1 (248 + i) S.mem = some (usedS, i)) (hg : Gh c ptr size nf E.vars)
    {u : Nat} (hU : WordAt E.mem0 (c.sa + 248#64) 8 u) (hlt : nf < nf + size) :
    WordAt d.dmem (c.sa + 248#64) 8 (max u (nf + size - 1 + 1)) := by
  have hu := ProverX64V3Clmul.Execute.LoopEnv.lt_of_wordAt hU
  have hsz : size < 2 ^ 32 := (nums H).2.2.2
  have hnf : nf < 2 ^ 32 := (nums H).2.2.1
  have hu64 : u < 2 ^ 64 := by simpa using hu
  have hm64 : max u (nf + size) < 2 ^ 64 := by omega
  refine wordAt_of_write hm hb1 (by decide) hw ?_
  rw [usedS_eval hg.nf hg.size hnf (load_word (Env.base_eq hb1) hU) hu64, toNat_ofNat_lt hm64,
    Nat.mod_eq_of_lt (by simpa using hm64), Nat.sub_add_cancel (by omega)]

/-- The flag set (`movb $1`) by a leaf. -/
theorem flag_word {E : Env} {S : SState} {d : MachineData} (hm : Match E S d)
    (hb1 : E.regions[1]? = some (c.sa, 272))
    (hw : ∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i)) :
    WordAt d.dmem (c.sa + 264#64) 1 1 :=
  wordAt_of_write hm hb1 (by decide) hw rfl

/-! ## The cache's insert -/

/-- **A byte of the segment the insert changed** is one the call may write (`segClim`): the
page table and the g-power table's pointer are the machine's, before and after. -/
theorem seg_chg {σ σ' : RtState} {d d' : DataMem} {h h' : SegHdrs} {s s' : SegMem GPow}
    {tb tb' : Option GPowHdr}
    (H1 : SegHeld σ d c.sa h s c.pg c.pgt c.ga c.n c.gh tb)
    (H2 : SegHeld σ' d' c.sa h' s' c.pg c.pgt c.ga c.n c.gh tb') {a : BitVec 64}
    (ha : InRange c.sa segBytes a) (hne : d'.get? a ≠ d.get? a) :
    ∃ o < 272, a.toNat = c.sa.toNat + o ∧ (o < 72 ∨ (88 ≤ o ∧ o < 184) ∨ 192 ≤ o) := by
  have hnwS : NoWrap c.sa segBytes := H1.disj.1 _ List.mem_cons_self
  have hR := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 ha
  have ho : a = c.sa + BitVec.ofNat 64 (a.toNat - c.sa.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold NoWrap segBytes at hnwS; omega)]
    omega
  -- A byte of a word both machines hold is the same.
  have same : ∀ {b : BitVec 64} {v : Nat}, WordAt d (c.sa + b) 8 v → WordAt d' (c.sa + b) 8 v →
      ∀ i < 8, a = c.sa + b + BitVec.ofNat 64 i → False := fun h1 h2 i hi hai ↦ by
    rw [hai, Hints.get?_of_wordAt h1 hi, Hints.get?_of_wordAt h2 hi] at hne
    exact hne rfl
  refine ⟨a.toNat - c.sa.toNat, by simp only [segBytes] at hR; omega, by omega, ?_⟩
  by_contra hn
  have hsplit : (72 ≤ a.toNat - c.sa.toNat ∧ a.toNat - c.sa.toNat < 80) ∨
      (80 ≤ a.toNat - c.sa.toNat ∧ a.toNat - c.sa.toNat < 88) ∨
      (184 ≤ a.toNat - c.sa.toNat ∧ a.toNat - c.sa.toNat < 192) := by omega
  have hoff : ∀ j, j ≤ a.toNat - c.sa.toNat →
      a = c.sa + BitVec.ofNat 64 j + BitVec.ofNat 64 (a.toNat - c.sa.toNat - j) := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hj]
    exact ho
  rcases hsplit with h | h | h
  · exact same H1.full.pages.1 H2.full.pages.1 _ (by omega) (hoff 72 (by omega))
  · exact same H1.full.pages.2 H2.full.pages.2 _ (by omega) (hoff 80 (by omega))
  · exact same H1.full.g H2.full.g _ (by omega) (hoff 184 (by omega))


/-- **The cache's insert**: from `cov1`, the machine stepped to `g_grow(next_free')`, the table
covering `next_free`, the call of `insert` with the key `g^next_free` (the stride's and the first
power's product) and the exponent `next_free`, to `afterIns` with `g_note(next_free)`, or a stop
entry in the insert. -/
theorem ins_at (hp : On ρ k c) (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (H : PathPre c ptr size nf)
    (hj : nf / 64 < c.s.mem.g.strides.size) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cov1 (PS c ptr size nf (c.s.gGrow (nf + size))) g st)
    (h24 : g 24 = CovKit.strideAt c nf) (h25 : g 25 = CovKit.firstAt c nf) :
    Eventually ρ.tr (fun st' ↦ (∃ g', At2 k c.m0 8 (Out c) NoH afterIns
      (PS c ptr size nf ((c.s.gGrow (nf + size)).gNote nf)) g' st') ∨ ρ.Stp st') st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hnf := (nums H).2.2.1
  have hreg := regions_cov (k := k) (d := st.data) (B := cov1) rfl hg h24 h25
  have hb0 : (cov1.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (cov1.envAt k g st.data).base 1 = c.sa := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ rfl]
    show (cov1.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  have hown : (c.s.gGrow (nf + size)).seg.own = c.s.seg.own := by
    unfold SegMem.gGrow SegMem.abandon; split <;> rfl
  have hfr : PutKit.FrIn (px c) frA :=
    PutKit.frIn_of H.toHFrame fun q hq ↦ by rw [List.mem_singleton.1 hq]; decide
  refine hp.walk hA (cut_cov hp H hj (B := cov1) rfl rfl hg h24 h25 _) wCov1 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨-, -, hrsp, hrdi, hrdx, hrsi⟩ := ok_ins
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (cov1.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  -- The walk wrote only the call's return slot.
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (c.R - 8#64) 8) := fun p hp ↦
    hm.sameOutside_within hA.wf ok_ins_lim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limRet, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      unfold NoWrap at hnwF
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, h2⟩)
  obtain ⟨σ2, h2, tb2, hem, hPc, hpost⟩ := PutKit.stepped_call (X := px c) hp.full hp.hin H.toHFrame hfr
    (Q := fun h ↦ ∀ e ∈ emptyCtrls h, e ∈ emptyCtrls c.h) (hst.imp fun _ h ↦ h.imp fun _ h ↦ h.imp fun _ h ↦ ⟨h.1, h.1.empty⟩) hr0
    hA.kept hdf hown hr1 (hm.df.trans hdf) (hm.kept_ro hA.wf) hw1
    fun p h ↦ ⟨PutKit.slot_frame (X := px c) H.toHFrame h, .inr (.inl h)⟩
  have hrdi1 : reg st1.data .rdi = c.sa + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (cov1.envAt k g st.data).base 1 + BitVec.ofInt 64 192 = _
    rw [hb1]
    rfl
  -- The insert's key and exponent: `g^next_free` and `next_free`.
  have hmodel : cacheNote (c.s.gGrow (nf + size)) (cacheArgs st1.data).1 (cacheArgs st1.data).2 =
      (c.s.gGrow (nf + size)).gNote nf := by
    obtain ⟨σ0, h0, tb0, hs0, -⟩ := hst
    have hj' : nf / 64 < (c.s.gGrow (nf + size)).mem.g.strides.size := by rw [gGrow_mem]; exact hj
    have hkey : ProverAsm.FieldE.kOf (reg st1.data .rsi) =
        (c.s.gGrow (nf + size)).mem.g.pow nf := by
      show ProverAsm.FieldE.kOf (st1.data.regs.get64 .rsi) = _
      rw [hm.regs .rsi _ hrsi]
      exact CovKit.pow_eval (r := 4) (r' := 5) hs0.held.gpow hj' (Env.base_eq (by rw [hreg]; rfl))
        (Env.base_eq (by rw [hreg]; rfl))
    have he : (cacheArgs st1.data).2.toNat = nf := by
      show ((st1.data.regs.get64 .rdx).setWidth 32).toNat = _
      rw [hm.regs .rdx _ hrdx, nfS_eval hg.nf hnf, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega),
        Nat.mod_eq_of_lt hnf]
    rw [FrameAddress.gNote_covered (by rw [covers_eq, decide_eq_true hj']), ← hkey, ← he]
    rfl
  -- The cut's regions are data memory at the entry.
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (cov1.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    intro r b n hb
    rw [hreg] at hb
    obtain ⟨⟨m0, -⟩, ⟨m1, -⟩, ⟨m2, -⟩, ⟨m3, -⟩, -⟩ := entry_regions_ok H
    have hr6 : r < 6 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact (CovKit.stride_facts H.toHFrame hj).1.1
    · exact (CovKit.first_facts H.toHFrame nf).1.1
  have hnwS : NoWrap c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := afterIns) (σ := []) (res := [])
    (resM := []) (p := 4) (cp := []) (H' := NoH)
    (P' := PS c ptr size nf ((c.s.gGrow (nf + size)).gNote nf)) (lim := limRet) (clim := segClim)
    (Rc := FrameAddress.RcIns (cov1.envAt k g st.data) c) hm hpc
    (cacheInsert_segE hI σ2 c.sa h2 (c.s.gGrow (nf + size)) c.pg c.pgt c.ga c.n c.gh tb2)
    ⟨⟨hPc, hrdi1⟩, hp.hin.cacheInAt hem hnwS hr1 hrdi1 hPc.toSegOn (by rw [gGrow_mem]), hcs.gGrow _⟩ rfl ok_ins.1 ?_) ?_
  · intro st2 hq
    obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, -⟩, hchg⟩ := hpost hq
    have hg2 : Gh c ptr size nf (gC [] [] [] (cov1.envAt k g st.data) st2.data) := hg
    -- What the insert changed: the segment but its page table and g-power table's pointer, the
    -- callees' outer memory, unmapped bytes.
    have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim (cov1.envAt k g st.data) segClim a ∨ Out c a ∨ Unm c.m0 a := fun a hne ↦ by
      rcases hchg a hne with h | h | h
      · obtain ⟨o, ho, hoa, hor⟩ := seg_chg (c := c) hPc.held hs3.held h hne
        have hb : (cov1.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
        refine .inl ?_
        rcases hor with h' | h' | h'
        · exact ⟨(1, 0, 72), by simp [segClim], c.sa, 272, hb,
            (by omega : c.sa.toNat + 0 ≤ a.toNat),
            (by omega : a.toNat < c.sa.toNat + 72)⟩
        · exact ⟨(1, 88, 184), by simp [segClim], c.sa, 272, hb,
            (by omega : c.sa.toNat + 88 ≤ a.toNat),
            (by omega : a.toNat < c.sa.toNat + 184)⟩
        · exact ⟨(1, 192, 272), by simp [segClim], c.sa, 272, hb,
            (by omega : c.sa.toNat + 192 ≤ a.toNat),
            (by omega : a.toNat < c.sa.toNat + 272)⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    exact ⟨⟨FrameAddress.rc_frame (c := c) hA rfl hmap0 chg, fun a h ↦ h.out,
      fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
      (fun _ h ↦ by cases h), fresh2_none (by decide), (fun q hq ↦ by cases hq),
      bound_rs H rfl rfl hg2,
      fun a ha ↦ .inl (covered_all (gC_gok [] [] [] _ _) ok_ins.2.1 (ha.elim id False.elim)),
      hg2, hdf2, σ3, h3, tb3, by rw [← hmodel]; exact hs3, trivial⟩
  · intro st2 h2
    rcases h2 with h2 | h2
    · exact .done _ (.inl ⟨_, h2⟩)
    · exact .done _ (.inr h2)

/-- **`ensure` after the insert**: from `afterIns`, `used` raised to `next_free'` where the region
is not empty, at `join1` with `noteS`. -/
theorem ins_join (hp : On ρ k c) (H : PathPre c ptr size nf) (hnl : nf + size ≤ maxCells)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterIns
      (PS c ptr size nf ((c.s.gGrow (nf + size)).gNote nf)) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At2 k c.m0 8 (Out c) NoH join1
      (PS c ptr size nf (noteS c.s nf (nf + size))) g' st') st := by
  have hown : ((c.s.gGrow (nf + size)).gNote nf).seg.own = c.s.seg.own := by
    unfold SegMem.gNote SegMem.gGrow SegMem.abandon; split_ifs <;> rfl
  rw [noteS_cov]
  generalize (c.s.gGrow (nf + size)).gNote nf = X at hA hown ⊢
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hreg := regions_gh (k := k) (B := afterIns) (d := st.data) rfl hg
  have hnf := (nums H).2.2.1
  have hlt := nfLtS_eval (env := afterIns.envAt k g st.data) (nf := nf) (size := size) hg.nf hg.size hnf
    (by unfold maxCells at hnl; omega)
  have hg' : Gh c ptr size nf (gOf [] (afterIns.envAt k g st.data)) := hg.over (by decide)
  refine hp.walk hA (cut_rs hp (B := afterIns) rfl rfl hg _) wIns ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- The region empty: no `ensure`.
    obtain ⟨hm, hc, hpc⟩ := hl
    have h : ¬ nf < nf + size := by
      have : (!(nfLtS.eval (afterIns.envAt k g st.data))) = true := hc.1
      rw [hlt] at this
      simpa using this
    have hst' := write_step (E := afterIns.envAt k g st.data)
      (s' := X) H.toHFrame (by rw [hreg]; rfl) (by rw [hreg]; rfl)
      hst (cut_rsp rfl rfl hA hg) (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf (edgeOk2_lim ok_insJ1a.1))
      (fun q hq ↦ by simp only [limInsA, List.mem_singleton] at hq; exact .inl hq) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hown (.inr ⟨by decide, rfl⟩)
      (.inr ⟨by decide, rfl⟩)
    exact .done _ ⟨_, hA.next (B := join1) (σ := []) (p := 4) (lim := limInsA) hm hpc
      ok_insJ1a.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bound_rs H rfl rfl hg')
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_insJ1a.2
        (ha.elim id False.elim)))
      ⟨hg', hm.df.trans hdf, by simp only [h, ↓reduceIte]; exact hst'⟩⟩
  · -- `used` raised.
    obtain ⟨hm, hc, hpc⟩ := hl
    have h : nf < nf + size := by
      have : (!(nfLtS.eval (afterIns.envAt k g st.data))) = false := hc.1
      rw [hlt] at this
      simpa using this
    obtain ⟨σ0, h0, tb0, hs0, -⟩ := hst
    have hst' := write_step (E := afterIns.envAt k g st.data)
      (s' := X.ensure (nf + size - 1)) H.toHFrame
      (by rw [hreg]; rfl) (by rw [hreg]; rfl) ⟨σ0, h0, tb0, hs0, trivial⟩ (cut_rsp rfl rfl hA hg)
      (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf (edgeOk2_lim ok_insJ1b.1))
      (fun q hq ↦ by
        simp only [limInsB, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl hown
      (.inl (used_word H hm (by rw [hreg]; rfl) ok_insJ1b_used hg
          (Scalars.of_full hs0.held.full).used h))
      (.inr ⟨by decide, rfl⟩)
    exact .done _ ⟨_, hA.next (B := join1) (σ := []) (p := 4) (lim := limInsB) hm hpc
      ok_insJ1b.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (bound_rs H rfl rfl hg')
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_insJ1b.2
        (ha.elim id False.elim)))
      ⟨hg', hm.df.trans hdf, by simp only [h, ↓reduceIte]; exact hst'⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
