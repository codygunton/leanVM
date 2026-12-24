module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampGroup

/-!
# `step_sums`' sums trampoline: the group loop's head (x86-64)

- `splitGroups_len`, `gs_len`: every group has `1`, `2`, `4` or `8` slots (`fold_group::<N>`'s
  instances);
- `entryAt`: group `G`'s entry `gp + 24 G`, region `11` at `c98`; `fresh98`, `at98`: a leaf to
  `c98` with ghost `40` the entry and `45` the group is at `c98`;
- `L98`: at group `G`'s start;
- `edge69`: from `memset`'s return, the first group or (no group) the next task.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' gOf_given' eval_add eval_sub eval_mul
  eval_var eval_lit cond_ult cond_eq cond_not toNat_ofNat_lt ofNat_inj)

/-! ## The groups' sizes -/

public section

theorem min8_pow (n : Nat) : min 8 (2 ^ n) = 1 ∨ min 8 (2 ^ n) = 2 ∨ min 8 (2 ^ n) = 4 ∨
    min 8 (2 ^ n) = 8 := by
  by_cases h : n < 3
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide
  · exact .inr (.inr (.inr (Nat.min_eq_left
      (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))))))

/-- **`splitGroups`' groups have `1`, `2`, `4` or `8` slots.** -/
theorem splitGroups_len : ∀ fuel (xs : List Nat), ∀ g ∈ ProverAsm.Model.KeccakGkr.splitGroups fuel xs,
    g.length = 1 ∨ g.length = 2 ∨ g.length = 4 ∨ g.length = 8
  | 0, _, g, h => by simp [ProverAsm.Model.KeccakGkr.splitGroups] at h
  | _ + 1, [], g, h => by simp [ProverAsm.Model.KeccakGkr.splitGroups] at h
  | fuel + 1, a :: rest, g, h => by
    simp only [ProverAsm.Model.KeccakGkr.splitGroups, List.mem_cons] at h
    rcases h with rfl | h
    · have hle : 2 ^ Nat.log2 (a :: rest).length ≤ (a :: rest).length :=
        Nat.log2_self_le (by simp)
      rw [List.length_take, Nat.min_eq_left (Nat.le_trans (Nat.min_le_right _ _) hle)]
      exact min8_pow _
    · exact splitGroups_len fuel _ g h

/-- **`step_sums`' groups have `1`, `2`, `4` or `8` slots.** -/
theorem stepGroups_len {ws : List (Array LeanVM.Parameters.E)} {g : Nat × List Nat}
    (h : g ∈ ProverAsm.Model.KeccakGkr.stepGroups ws) :
    g.2.length = 1 ∨ g.2.length = 2 ∨ g.2.length = 4 ∨ g.2.length = 8 := by
  simp only [ProverAsm.Model.KeccakGkr.stepGroups, List.mem_flatMap, List.mem_map] at h
  obtain ⟨_, _, grp, hgrp, rfl⟩ := h
  exact splitGroups_len _ _ _ hgrp

end

/-! ## Group `G`'s entry -/

@[expose] public section

variable [Kraken.Labels]

/-- Group `G`'s entry: `gp + 24 G`. -/
abbrev entryAt (x : Cx) (G : Nat) : BitVec 64 := x.y.gp + BitVec.ofNat 64 (24 * G)

/-- **At group `G`'s start** (`c98`): the task's chunk (ghosts `51`–`55`), the group (`45`), the
buffer after the groups before it. -/
def L98 (x : Cx) (t G : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LT x t g ∧ g 51 = 8#64 ∧ g 52 = x.y.buf + BitVec.ofNat 64 (24576 * t) ∧
    g 53 = BitVec.ofNat 64 x.y.gs.length ∧ g 54 = g 52 + BitVec.ofNat 64 24576 ∧
    g 55 = BitVec.ofNat 64 (512 * t) ∧ g 45 = BitVec.ofNat 64 G ∧ G < x.y.gs.length ∧
    x.y.BufAt x.m0.dmem x.c.start t G 0 d.dmem

end

public section

variable [Kraken.Labels] {x : Cx}

namespace Cx

variable (hx : x.Ok)
include hx

theorem gs_len_lt : 24 * x.y.gs.length ≤ 2 ^ 64 := by
  have := hx.mem.groups.1
  omega

/-- A byte of group `G`'s entry is one the job reads. -/
theorem entry_R {G : Nat} (hG : G < x.y.gs.length) {p : BitVec 64}
    (hp : InRange (entryAt x G) 24 p) : SumsR x.y p := by
  have hb := gs_len_lt hx
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))
  rw [entryAt, add_add]
  exact inRange_of_lt _ (by omega)

/-- Group `G`'s entry is data memory at `d0`. -/
theorem entry_mapped {G : Nat} (hG : G < x.y.gs.length) : Mapped x.d0 (entryAt x G) 24 := by
  obtain ⟨u0, u1, u2, -⟩ := hx.mem.groups.2 G hG
  have hw : ∀ {a : BitVec 64} {n : Nat}, ProverAsm.Statement.Commit.UsizeAt x.d0 a n →
      Mapped x.d0 a 8 := fun h i hi ↦ by
    rw [h.2 i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)]; rfl
  refine mapped3 (hw u0) ?_ ?_
  · rw [entryAt, add_add]; exact hw u1
  · rw [entryAt, add_add]; exact hw u2

theorem entry_nw {G : Nat} (hG : G < x.y.gs.length) : NoWrap (entryAt x G) 24 := by
  have hb := hx.mem.groups.1
  unfold NoWrap
  rw [entryAt, toNat_add_ofNat _ _ (by omega)]
  omega

end Cx

end

/-! ## A leaf to `c98` -/

public section

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-- `c98`'s regions: `rsB`'s and group `G`'s entry. -/
theorem regions98 {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g) (hv : VG x g) :
    c98.regions g = x.regsB ++ [(g 40, 24)] := by
  show (rsB ++ [(40, 24)]).map (fun p : Nat × Nat ↦ (g p.1, p.2)) = _
  rw [List.map_append]
  have := regions_rsB (c := c21) rfl hf hv hx.rdi
  rw [← this]
  rfl

/-- **Group `G`'s entry is a new region at `c98`.** -/
theorem fresh98 {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g) (hv : VG x g) {G : Nat}
    (hG : G < x.y.gs.length) (h40 : g 40 = entryAt x G) {d : MachineData}
    (hk : Kept x.m0.dmem d.dmem) : Fresh2 x.m0 d x.Out c98 g 11 := by
  intro r hr b n hb
  have hreg := regions98 hx hf hv
  rw [hreg] at hb
  have hr11 : r = 11 := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_append, List.length_singleton] at this
    have : x.regsB.length = 11 := rfl
    omega
  subst hr11
  rw [show (x.regsB ++ [(g 40, 24)])[11]? = some (g 40, 24) from rfl, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [h40]
  refine ⟨fun i hi ↦ hk _ (mapped_d0 hx (entry_mapped hx hG) i hi), entry_nw hx hG,
    fun r2 b2 n2 hne h2 hro ↦ ?_, fun _ i hi ↦ job_notOut hx (.inl (entry_R hx hG
      (inRange_of_lt _ hi))), fun h ↦ by cases h⟩
  -- Only the frame is not read-only: the entry is the job's, the frame the claim's stack.
  have hr0 : r2 = 0 := by
    have hlt := (List.getElem?_eq_some_iff.mp h2).1
    simp only [hreg, List.length_append, List.length_singleton] at hlt
    have : x.regsB.length = 11 := rfl
    rcases hro with h | h
    · exact absurd (by decide) h
    · refine Classical.byContradiction fun hne ↦ h ?_
      have : r2 < 11 := by omega
      simp only [c98, roB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      omega
  subst hr0
  rw [hreg, List.getElem?_append_left (show 0 < x.regsB.length from Nat.zero_lt_succ _)] at h2
  simp only [regsB, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact apart_of_bytes (by decide) (by decide) fun i hi hin ↦
    hx.J _ (frame_scratch hx hi) (.inl (entry_R hx hG hin))

/-- **A leaf to `c98`** whose ghosts make region `11` group `G`'s entry (ghost `40`) and give the
group (`45`). -/
theorem at98 {A : Cut2} {L LB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k x.m0 fsz x.Out x.BufH A (PL x L) g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c98.i))
    (hok : edgeOkF 18 σ A c98 11 S lim = true)
    (hlim : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ fsz + 8)
    (hcov : (A.dirty ++ lim).all (covered σ [] A c98) = true)
    (hσ : σ.all (fun q ↦ decide (40 ≤ q.1)) = true) {G : Nat} (hG : G < x.y.gs.length)
    (h40 : gOf σ (A.envAt k g st.data) 40 = entryAt x G)
    (h45 : gOf σ (A.envAt k g st.data) 45 = BitVec.ofNat 64 G)
    (hL : (∀ p, x.Buf p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      LB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out x.BufH c98 (PL x LB) (gOf σ (A.envAt k g st.data)) st' := by
  have hv' : VG x (gOf σ (A.envAt k g st.data)) := vG_gOf hσ hA.p.1.1
  have hf' : Fixed x.m0 fsz (gOf σ (A.envAt k g st.data)) :=
    hA.fixed.of_low fun j hj ↦ gOf_keep' fun q hq h ↦ by
      have := List.all_eq_true.mp hσ q hq
      simp only [decide_eq_true_eq] at this
      omega
  have hk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine next hx hA hA0 hm hpc hok hlim hcov hσ (fresh98 hx hf' hv' hG h40 hk) (fun q hq ↦ ?_) rfl hL
  simp only [c98, List.mem_singleton] at hq
  subst hq
  have hb : (c98.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 11 = entryAt x G := by
    rw [Env.base_eq (b := gOf σ (A.envAt k g st.data) 40) (n := 24) (by
      show (c98.regions _)[11]? = _
      rw [regions98 hx hf' hv']; rfl), h40]
  rw [hb]
  show (entryA.eval _) = _
  show gOf σ (A.envAt k g st.data) 35 + (gOf σ (A.envAt k g st.data) 45 +
      gOf σ (A.envAt k g st.data) 45 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
  rw [hv' 35 (by decide) (by decide) (by decide), h45, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  show x.y.gp + _ = x.y.gp + _
  congr 2
  omega

/-! ## From `memset`'s return -/

omit hx in
/-- `min(folds.len, groups.len)`, both the groups' count. -/
theorem groups_eval {env : Env} (h36 : env.vars 36 = BitVec.ofNat 64 x.y.gs.length)
    (h38 : env.vars 38 = BitVec.ofNat 64 x.y.gs.length) :
    groupsS.eval env = BitVec.ofNat 64 x.y.gs.length := by
  simp only [groupsS, eval_ite, eval_var, h36, h38, ite_self]

omit [Host] hx in
theorem and_self_W64 (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

/-- **From `memset`'s return**: the first group (`c98`), or, with no group, the next task
(`c15`). The chunk has `8` blocks, so the leaf for none is dead. -/
theorem edge69 (hp : Placed code k) {t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c69 (PL x (L69 x t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c98 (PL x (L98 x t 0)) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c15 (PL x (L15 x t)) g' st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨hst, htl, h50⟩, h51, h52, hbuf⟩ := hA.p
  have hnl := n_lt hx
  have hlen := gs_len_lt hx
  have h36 : g 36 = BitVec.ofNat 64 x.y.gs.length := hv 36 (by decide) (by decide) (by decide)
  have h38 : g 38 = BitVec.ofNat 64 x.y.gs.length := hv 38 (by decide) (by decide) (by decide)
  have hgs := groups_eval (env := c69.envAt k g st.data) h36 h38
  have hzero : (SBool.cmp .eq .W64 (.bin .and .W64
      (.ite (.cmp .ult .W64 (.var 38) (.var 36)) (.var 38) (.var 36))
      (.ite (.cmp .ult .W64 (.var 38) (.var 36)) (.var 38) (.var 36))) (.lit 0)).eval
      (c69.envAt k g st.data) = decide (x.y.gs.length = 0) := by
    rw [cond_eq, eval_lit]
    show (BinOp.apply .and .W64 (groupsS.eval _) (groupsS.eval _) == _) = _
    rw [hgs, and_self_W64]
    by_cases h : x.y.gs.length = 0
    · rw [h]; decide
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (ofNat_inj (by omega) (by decide) he)
  have hb0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 51) (.var 51)) (.lit 0)).eval
      (c69.envAt k g st.data) = false := by
    rw [cond_eq, eval_lit]
    show (BinOp.apply .and .W64 (g 51) (g 51) == _) = _
    rw [h51, and_self_W64]; decide
  have hlim : ∀ q ∈ limF, q.1 = 0 ∧ q.2.2 ≤ fsz + 8 := fun q hq ↦ by
    simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩
  refine At2.walk hp hA w69 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, .inr (next0 hx hA rfl hm hpc ok_w69_none.1 hlim
        ok_w69_none.2 (by decide) (by decide) rfl rfl fun hb ↦ ⟨⟨hst, htl, h50⟩, ?_⟩)⟩,
      fun st' ⟨_, hc, _⟩ ↦ by
        have h := hc.1
        simp only [hb0, Bool.false_eq_true] at h,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, .inl (at98 hx hA rfl hm hpc ok_w69.1 hlim ok_w69.2
        (by decide) (G := 0) ?_ ?_ ?_ fun hb ↦ ?_)⟩, trivial⟩
  · -- No group: the next task.
    have h0 : x.y.gs.length = 0 := by
      have h := hc.1
      simp only [hzero, decide_eq_true_eq] at h
      exact h
    exact x.y.bufAt_skip hst (.inl h0) (bufAt_congr hbuf hb)
  · have h := hc.2.1
    simp only [hzero, decide_eq_false_iff_not] at h
    omega
  · rw [gOf_given' (rfl : σGroups.lookup 40 = _), eval_var]
    show g 35 = _
    rw [hv 35 (by decide) (by decide) (by decide)]
    show x.y.gp = x.y.gp + BitVec.ofNat 64 (24 * 0)
    rw [show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero]
  · rw [gOf_given' (rfl : σGroups.lookup 45 = _), eval_lit]
  · have h := hc.2.1
    simp only [hzero, decide_eq_false_iff_not] at h
    have hk : ∀ j, (∀ q ∈ σGroups, q.1 ≠ j) →
        gOf σGroups (c69.envAt k g st.data) j = g j := fun j hj ↦ gOf_keep' hj
    refine ⟨⟨hst, htl, (hk 50 (by decide)).trans h50⟩, (hk 51 (by decide)).trans h51,
      (hk 52 (by decide)).trans h52, ?_, ?_, ?_, ?_, by omega, ?_⟩
    · rw [gOf_given' (rfl : σGroups.lookup 53 = _)]; exact hgs
    · rw [gOf_given' (rfl : σGroups.lookup 54 = _), hk 52 (by decide), h52]
      simp only [endS, eval_add, eval_mul, eval_var, eval_lit, eval_shl _ _ (s := 10) (by decide)]
      rw [show (c69.envAt k g st.data).vars 52 = g 52 from rfl,
        show (c69.envAt k g st.data).vars 51 = g 51 from rfl, h52, h51,
        show (8#64 + 8#64 * BitVec.ofNat 64 2) <<< (10 : Nat) = BitVec.ofNat 64 24576 by decide]
    · rw [gOf_given' (rfl : σGroups.lookup 55 = _)]
      simp only [eval_shl _ _ (s := 9) (by decide), eval_var]
      show g 50 <<< 9 = _
      rw [h50, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 9 = BitVec.ofNat 64 512 by decide,
        ← BitVec.ofNat_mul, Nat.mul_comm]
    · rw [gOf_given' (rfl : σGroups.lookup 45 = _), eval_lit]
    · exact bufAt_congr hbuf hb

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
