module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampGroups
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadFacts
public import ProverX64V3Clmul.Pool.Basic

/-!
# `step_sums`' sums trampoline: a group's start (x86-64)

- `get_d0`: at a cut whose dirty range is the frame, a byte the job reads is as in `d0`;
- `load_d0`: a word of region `r` the job reads, a `usize` in `d0`, loads as its value;
- `L115`: at block `b` of group `G` of task `t`: the group's table, slots, their count, the next
  group, its `BitFold`, the block and its first entry's address;
- `edge98`: from group `G`'s start to its first block; a table above `1` (`.LBB226_28`) is dead.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' gOf_given' eval_add eval_sub eval_mul
  eval_var eval_lit cond_ult cond_eq cond_not toNat_ofNat_lt ofNat_inj inLim_one)
open ProverAsm.Statement.Commit (UsizeAt)

@[expose] public section

variable [Kraken.Labels]

/-- **At block `b` of group `G` of task `t`** (`c115`): `L98`'s chunk, the group's table (`44`),
slots (`46`) and their count (`47`), the next group (`48`), its `BitFold` (`49`), the block (`56`)
and its first entry's address (`57`); the buffer at block `b`. -/
def L115 (x : Cx) (t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LT x t g ∧ g 51 = 8#64 ∧ g 52 = x.y.buf + BitVec.ofNat 64 (24576 * t) ∧
    g 53 = BitVec.ofNat 64 x.y.gs.length ∧ g 54 = g 52 + BitVec.ofNat 64 24576 ∧
    g 55 = BitVec.ofNat 64 (512 * t) ∧ G < x.y.gs.length ∧
    g 44 = BitVec.ofNat 64 (x.y.gs.getD G (0, [])).1 ∧ g 46 = x.y.sps.getD G 0 ∧
    g 47 = BitVec.ofNat 64 (x.y.gs.getD G (0, [])).2.length ∧ g 48 = BitVec.ofNat 64 (G + 1) ∧
    g 49 = x.y.fp + BitVec.ofNat 64 (56 * G) ∧ g 56 = BitVec.ofNat 64 b ∧
    g 57 = g 52 + BitVec.ofNat 64 (3072 * b) ∧ b < 8 ∧
    x.y.BufAt x.m0.dmem x.c.start t G b d.dmem

/-- **At `fold_group`'s call for block `b`** of group `G` (of `n` slots) of task `t`: `L115` and the
block's first step `512 t + 64 b` (ghost `59`). -/
def LC (x : Cx) (t G b n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  L115 x t G b g d ∧ g 59 = BitVec.ofNat 64 (512 * t + 64 * b) ∧
    (x.y.gs.getD G (0, [])).2.length = n

end

public section

/-- A group's table is one of the tables. -/
theorem stepGroups_table {ws : List (Array LeanVM.Parameters.E)} {g : Nat × List Nat}
    (h : g ∈ ProverAsm.Model.KeccakGkr.stepGroups ws) : g.1 < ws.length := by
  simp only [ProverAsm.Model.KeccakGkr.stepGroups, List.mem_flatMap, List.mem_range,
    List.mem_map] at h
  obtain ⟨_, hk, _, _, rfl⟩ := h
  exact hk

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-- **A byte the job reads, data memory at `d0`, is as in `d0`** at a cut whose dirty range is the
frame. -/
theorem get_d0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out x.BufH A P g st)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hdA : A.dirty = dirtyF) {p : BitVec 64}
    (hR : SumsR x.y p) (hs : (x.d0.get? p).isSome) : st.data.dmem.get? p = x.d0.get? p := by
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  rw [hA.frame p fun h ↦ ?_, hx.same0 p fun hb ↦ hx.bufR p hb hR]
  rcases h with h | h | h | h
  · rw [hdA] at h
    have hin := inLim_one (n := fsz + 8) h0 (fun q hq ↦ by
      simp only [dirtyF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) h
    exact hx.J p (frame_scratch' hx hin) (.inl hR)
  · exact hx.bufR p h hR
  · exact job_notOut hx (.inl hR) h
  · have := hx.kept0 p hs
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **A byte the job reads, at a leaf** from such a cut whose writes are in the frame: as in
`d0`. -/
theorem get_d0_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {d : MachineData} {S : SState} (hA : At2 k x.m0 fsz x.Out x.BufH A P g st)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hdA : A.dirty = dirtyF)
    (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S limF = true) {p : BitVec 64}
    (hR : SumsR x.y p) (hs : (x.d0.get? p).isSome) : d.dmem.get? p = x.d0.get? p := by
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  rw [hm.sameOutside_within hA.wf hw p fun h ↦ ?_]
  · exact get_d0 hx hA hA0 hdA hR hs
  have hin := inLim_one (n := fsz + 8) h0 (fun q hq ↦ by
    simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) h
  exact hx.J p (frame_scratch' hx hin) (.inl hR)

/-- **A load of a `usize` the job reads**: its value. -/
theorem load_d0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out x.BufH A P g st)
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hdA : A.dirty = dirtyF) {r o : Nat} {a : BitVec 64}
    (hb : (A.envAt k g st.data).base r + BitVec.ofNat 64 o = a) {v : Nat} (hu : UsizeAt x.d0 a v)
    (hR : ∀ i < 8, SumsR x.y (a + BitVec.ofNat 64 i)) :
    (Sym.load r o 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 v := by
  have hw := ProverX64V3Clmul.KeccakGkr.FoldGroup.UsizeAt.wordAt hu
  show (A.envAt k g st.data).load r o 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb]
  congr 1
  rw [← hw.2]
  show wordOf st.data.dmem a 8 = wordOf x.d0 a 8
  exact ProverAsm.Runtime.wordOf_congr fun i hi ↦
    get_d0 hx hA hA0 hdA (hR i hi) (hw.1 i hi)

/-- `c98`'s region `11` is group `G`'s entry (ghost `40`). -/
theorem base98 {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 fsz g) (hv : VG x g) :
    (c98.envAt k g d).base 11 = g 40 := by
  refine Env.base_eq (n := 24) ?_
  show (c98.regions g)[11]? = _
  rw [regions98 hx hf hv]; rfl

/-- **From group `G`'s start to its first block** (`c98` to `c115`): the group's table, slots and
count from its entry; a table above `1` is no group's. -/
theorem edge98 (hp : Placed code k) {t G : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c98 (PL x (L98 x t G)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c115 (PL x (L115 x t G 0)) g' st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨hst, htl, h50⟩, h51, h52, h53, h54, h55, h45, h40, hG, hbuf⟩ := hA.p
  have hb11 : (c98.envAt k g st.data).base 11 = entryAt x G := (base98 hx hA.fixed hv).trans h40
  have hgs := hx.mem.gs
  have hmem : x.y.gs.getD G (0, []) ∈ x.y.gs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG]; exact List.getElem_mem hG
  have htab : (x.y.gs.getD G (0, [])).1 < 2 := by
    have := stepGroups_table (ws := x.y.wts) (g := x.y.gs.getD G (0, [])) (by rw [← hgs]; exact hmem)
    rw [hx.mem.wts] at this; exact this
  obtain ⟨u0, u1, u2, -⟩ := hx.mem.groups.2 G hG
  have ld : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt x.d0 (x.y.gp + BitVec.ofNat 64 (24 * G + o)) v →
      (Sym.load 11 o 8).eval (c98.envAt k g st.data) = BitVec.ofNat 64 v := fun {o v} ho hu ↦
    load_d0 hx hA rfl rfl (r := 11) (o := o) (by rw [hb11, entryAt, add_add]) hu fun i hi ↦ by
      have e : x.y.gp + BitVec.ofNat 64 (24 * G + o) + BitVec.ofNat 64 i =
          entryAt x G + BitVec.ofNat 64 (o + i) := by
        rw [entryAt, add_add, add_add, Nat.add_assoc]
      rw [e]
      exact entry_R hx hG (inRange_of_lt _ (by omega))
  have l0 := ld (o := 0) (by decide) (by rw [Nat.add_zero]; exact u0)
  have l8 := ld (o := 8) (by decide) u1
  have l16 := ld (o := 16) (by decide) u2
  have hlim : ∀ q ∈ limF, q.1 = 0 ∧ q.2.2 ≤ fsz + 8 := fun q hq ↦ by
    simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩
  have hk : ∀ j, (∀ q ∈ σGroup, q.1 ≠ j) →
      gOf σGroup (c98.envAt k g st.data) j = g j := fun j hj ↦ gOf_keep' hj
  have hcond : ((SBool.cmp .ult .W64 (.load 11 0 8) (.lit 1)).not.and
      (SBool.cmp .eq .W64 (.load 11 0 8) (.lit 1)).not).eval (c98.envAt k g st.data) = false := by
    show (!(SBool.cmp .ult .W64 (.load 11 0 8) (.lit 1)).eval (c98.envAt k g st.data) &&
      !(SBool.cmp .eq .W64 (.load 11 0 8) (.lit 1)).eval (c98.envAt k g st.data)) = false
    rw [cond_ult, cond_eq, l0, eval_lit]
    rcases (show (x.y.gs.getD G (0, [])).1 = 0 ∨ (x.y.gs.getD G (0, [])).1 = 1 by omega) with
      e | e <;> rw [e] <;> decide
  refine At2.walk hp hA w98 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ by
      have h := hc.1
      simp only [hcond, Bool.false_eq_true] at h,
      fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, next0 hx hA rfl hm hpc ok_w98.1 hlim ok_w98.2 (by decide)
        (by decide) rfl rfl fun hb ↦ ⟨⟨hst, htl, (hk 50 (by decide)).trans h50⟩,
          (hk 51 (by decide)).trans h51, (hk 52 (by decide)).trans h52,
          (hk 53 (by decide)).trans h53, ?_, (hk 55 (by decide)).trans h55, hG, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, by decide, bufAt_congr hbuf hb⟩⟩, trivial⟩
  · rw [hk 54 (by decide), hk 52 (by decide)]; exact h54
  · rw [gOf_given' (rfl : σGroup.lookup 44 = _)]; exact l0
  · rw [gOf_given' (rfl : σGroup.lookup 46 = _), l8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [gOf_given' (rfl : σGroup.lookup 47 = _)]; exact l16
  · rw [gOf_given' (rfl : σGroup.lookup 48 = _), eval_add, eval_var, eval_lit]
    show g 45 + _ = _
    rw [h45, ← BitVec.ofNat_add]
  · rw [gOf_given' (rfl : σGroup.lookup 49 = _), eval_add, eval_mul, eval_var, eval_var, eval_lit]
    show g 37 + g 45 * _ = _
    rw [hv 37 (by decide) (by decide) (by decide), h45, ← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  · rw [gOf_given' (rfl : σGroup.lookup 56 = _), eval_lit]
  · rw [gOf_given' (rfl : σGroup.lookup 57 = _), eval_var, hk 52 (by decide)]
    show g 52 = g 52 + BitVec.ofNat 64 (3072 * 0)
    rw [show BitVec.ofNat 64 (3072 * 0) = 0#64 from rfl, BitVec.add_zero]

omit hx in
/-- The keys `σCall` sets: only `59`. -/
theorem gCall_keep {env : Env} {j : Nat} (hj : j ≠ 59) : gOf σCall env j = env.vars j :=
  gOf_keep' fun q hq he ↦ by simp only [σCall, List.mem_singleton] at hq; subst hq; exact hj he.symm

/-- **From block `b`'s start to `fold_group`'s call** for the group's slot count (`1`, `2`, `4`
or `8`: `c144`, `c135`, `c127`, `c155`). -/
theorem edge115 (hp : Placed code k) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c115 (PL x (L115 x t G b)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c144 (PL x (LC x t G b 1)) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c135 (PL x (LC x t G b 2)) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c155 (PL x (LC x t G b 8)) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c127 (PL x (LC x t G b 4)) g' st') st := by
  have hL := hA.p.2
  obtain ⟨⟨hv, -, -⟩, -⟩ := hA.p
  obtain ⟨-, -, -, -, -, h55, hG, -, h46, h47, -, -, h56, -, hb8, -⟩ := hL
  set len := (x.y.gs.getD G (0, [])).2.length with hlen_def
  have hmem : x.y.gs.getD G (0, []) ∈ x.y.gs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG]; exact List.getElem_mem hG
  have hlen : len = 1 ∨ len = 2 ∨ len = 4 ∨ len = 8 :=
    stepGroups_len (ws := x.y.wts) (by rw [← hx.mem.gs]; exact hmem)
  have hq : ∀ c : Nat, c < 2 ^ 64 →
      (SBool.cmp .eq .W64 (.var 47) (.lit c)).eval (c115.envAt k g st.data) = decide (len = c) :=
    fun c hc ↦ by
      rw [cond_eq, eval_var, eval_lit]
      show (g 47 == _) = _
      rw [h47]
      by_cases h : len = c
      · rw [h]; simp
      · rw [decide_eq_false h]
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun he ↦ h (ofNat_inj (by omega) hc he)
  have h59 : gOf σCall (c115.envAt k g st.data) 59 = BitVec.ofNat 64 (512 * t + 64 * b) := by
    rw [gOf_given' (rfl : σCall.lookup 59 = _), eval_add, eval_var, eval_shl _ _ (s := 6)
      (by decide), eval_var]
    show g 55 + g 56 <<< 6 = _
    rw [h55, h56, BitVec.shiftLeft_eq_mul_twoPow,
      show BitVec.twoPow 64 6 = BitVec.ofNat 64 64 by decide, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add, Nat.mul_comm b]
  have hLC : ∀ {n : Nat} {d : MachineData}, len = n →
      (∀ p, x.Buf p → d.dmem.get? p = st.data.dmem.get? p) →
      LC x t G b n (gOf σCall (c115.envAt k g st.data)) d := fun hn hbf ↦ by
    have hk : ∀ j, j ≠ 59 → gOf σCall (c115.envAt k g st.data) j = g j := fun j hj ↦
      gCall_keep hj
    obtain ⟨⟨hst, htl, h50⟩, h51, h52, h53, h54, h55, hG, h44, h46, h47, h48, h49, h56, h57, hb8,
      hbuf⟩ := hA.p.2
    refine ⟨⟨⟨hst, htl, (hk 50 (by decide)).trans h50⟩, (hk 51 (by decide)).trans h51,
      (hk 52 (by decide)).trans h52, (hk 53 (by decide)).trans h53, ?_,
      (hk 55 (by decide)).trans h55, hG, (hk 44 (by decide)).trans h44,
      (hk 46 (by decide)).trans h46, (hk 47 (by decide)).trans h47, (hk 48 (by decide)).trans h48,
      (hk 49 (by decide)).trans h49, (hk 56 (by decide)).trans h56, ?_, hb8,
      bufAt_congr hbuf hbf⟩, h59, hn⟩
    · rw [hk 54 (by decide), hk 52 (by decide)]; exact h54
    · rw [hk 57 (by decide), hk 52 (by decide)]; exact h57
  have hlim : ∀ q ∈ limF, q.1 = 0 ∧ q.2.2 ≤ fsz + 8 := fun q hq ↦ by
    simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩
  have hv' : VG x (gOf σCall (c115.envAt k g st.data)) := vG_gOf (by decide) hv
  have hf' : Fixed x.m0 fsz (gOf σCall (c115.envAt k g st.data)) :=
    hA.fixed.of_low fun j hj ↦ gCall_keep (by omega)
  refine At2.walk hp hA w115 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- one slot: `fold_group::<8>`, its slot a region
    have h1 : len = 1 := by
      have h := hc.1
      simpa only [hq 1 (by decide), decide_eq_true_eq] using h
    have hsp := (hx.mem.groups.2 G hG).2.2.2
    have hl1 : (x.y.gs.getD G (0, [])).2.length = 1 := h1
    have hk46 : gOf σCall (c115.envAt k g st.data) 46 = x.y.sps.getD G 0 :=
      (gCall_keep (by decide)).trans h46
    have hkk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    refine .done _ ⟨_, .inl (next hx hA rfl hm hpc ok_w115_8.1 hlim ok_w115_8.2 (by decide)
      (freshJ hx rfl rfl rfl hf' hv' (by decide) (fun i hi ↦ ?_) ?_ ?_ hkk) (fun q hq ↦ ?_) rfl
      (hLC h1))⟩
    · rw [hk46]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨G, hG, inRange_of_lt _
        (by rw [hl1]; omega)⟩))))))))
    · rw [hk46]
      intro i hi
      have := (hsp.2 0 (by rw [hl1]; decide)).2 i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
      rw [this]; rfl
    · rw [hk46]; have := hsp.1; rw [hl1] at this; exact this
    · simp only [c144, List.mem_singleton] at hq
      subst hq
      show gOf σCall (c115.envAt k g st.data) 46 = _
      rw [Env.base_eq (b := gOf σCall (c115.envAt k g st.data) 46) (n := 8) (by
        show (c144.regions _)[11]? = _
        rw [regionsJ hx rfl hf' hv']; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- two slots: `fold_group::<16>`
    have h2 : len = 2 := by
      have h := hc.1
      simpa only [hq 2 (by decide), decide_eq_true_eq] using h
    exact .done _ ⟨_, .inr (.inl (next0 hx hA rfl hm hpc ok_w115_16.1 hlim ok_w115_16.2
      (by decide) (by decide) rfl rfl (hLC h2)))⟩
  · -- eight slots: `fold_group::<64>`
    have h8 : len = 8 := by
      have h1 := hc.1
      have h2 := hc.2.1
      have h3 := hc.2.2.1
      simp only [cond_not, hq 4 (by decide), hq 2 (by decide), hq 1 (by decide),
        decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 h2 h3
      omega
    exact .done _ ⟨_, .inr (.inr (.inl (next0 hx hA rfl hm hpc ok_w115_64.1 hlim ok_w115_64.2
      (by decide) (by decide) rfl rfl (hLC h8))))⟩
  · -- four slots: `fold_group::<32>`
    have h4 : len = 4 := by
      have h1 := hc.1
      simp only [cond_not, hq 4 (by decide), Bool.not_eq_eq_eq_not, Bool.not_false,
        decide_eq_true_eq] at h1
      exact h1
    exact .done _ ⟨_, .inr (.inr (.inr (next0 hx hA rfl hm hpc ok_w115_32.1 hlim ok_w115_32.2
      (by decide) (by decide) rfl rfl (hLC h4))))⟩

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
