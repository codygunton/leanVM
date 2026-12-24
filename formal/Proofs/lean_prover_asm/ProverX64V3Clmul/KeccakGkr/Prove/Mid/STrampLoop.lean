module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampXor

/-!
# `step_sums`' sums trampoline: from the XORs (x86-64)

- `nextX`: a leaf at a cut whose writes are the frame and region `11`, a part of the buffer;
- `xor_bufAt`: the XORs take the buffer from block `b` to block `b + 1`
  (`SumsLayout.bufAt_block`);
- `at98X`: `at98` for such a leaf;
- `edge170`: the next block (`c115`), or past the chunk's last block the next group (`c98`) or,
  past the last group, the next task (`c15`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure04 (code)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (gOf_keep' gOf_given' inLim_one eval_var eval_add
  eval_mul eval_lit cond_eq cond_not ofNat_inj toNat_ofNat_lt writes_of_edgeOkF)
open ProverAsm.Model.KeccakGkr (stepOf stepInv)

public section

variable [Host] {x : Cx} {k : Nat}

namespace Cx

variable (hx : x.Ok)
include hx

/-- A byte of the buffer is off the runtime and was data memory at the entry. -/
theorem buf_off {p : BitVec 64} (hp : x.Buf p) :
    ¬ x.σ.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ x.T x.tbs x.off x.lines p := by
  have hoff := hx.offRt p (.inl (.inr hp))
  refine ⟨hoff.1, fun hu ↦ ?_, hoff⟩
  have := buf_some hx hp
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **A leaf at a cut whose writes are the frame and region `11`**, region `11` bytes of the
buffer (the cuts' heap part): `PB` kept, the target's facts given. -/
theorem nextX {A B : Cut2} {L LB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)}
    (hA : At2 k x.m0 fsz x.Out x.BufH A (PL x L) g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (h11 : ∀ p, InLim (A.envAt k g st.data) [(11, 0, 3048)] p → x.Buf p)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOkF 18 σ A B 11 S limX = true)
    (hcov : (A.dirty ++ limF).all (covered σ [] A B) = true)
    (hσ : σ.all (fun q ↦ decide (40 ≤ q.1)) = true)
    (hfr : Fresh2 x.m0 st'.data x.Out B (gOf σ (A.envAt k g st.data)) 11)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hL : LB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out x.BufH B (PL x LB) (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨⟨hv, hdf, hrt⟩, -⟩ := hA.p
  have h0 := region0 (k := k) hA0 hA.fixed (d := st.data)
  have hws := hm.sameOutside_within hA.wf (writes_of_edgeOkF hok)
  have hk := hm.kept_ro hA.wf
  have hlX : limX = limF ++ [(11, 0, 3048)] := rfl
  have hin : ∀ p, InLim (A.envAt k g st.data) limX p → InRange x.fb (fsz + 8) p ∨ x.Buf p :=
    fun p h ↦ by
      rw [hlX] at h
      rcases inLim_append.mp h with h | h
      · exact .inl (inLim_one h0 (fun q hq ↦ by
          simp only [limF, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) h)
      · exact .inr (h11 p h)
  exact hA.nextF (H' := x.BufH) (P' := PL x LB) hm hpc hok hfr hal
    (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a h ↦ by
      rcases h with h | h
      · rw [hlX, ← List.append_assoc] at h
        rcases inLim_append.mp h with h | h
        · exact covered_cov (fun _ _ ↦ rfl) hcov (H := fun _ ↦ False) (H' := x.Buf)
            (fun _ h ↦ h.elim) a (.inl h)
        · exact .inr (h11 a h)
      · exact .inr h)
    ⟨⟨vG_gOf hσ hv, hm.df.trans hdf, rtHole_frame hrt hk hws
      (fun p h ↦ (hin p h).elim (fun h ↦ (frame_off hx h).1) (buf_off hx))
      fun p h ↦ (hin p h).elim
        (fun h ↦ isSome_of_mapped (fun i hi ↦ hA.kept _ ((regsB_ok hx).1.1 i hi)) h)
        fun h ↦ hA.kept _ (buf_some hx h)⟩, hL⟩


/-- `c170`'s regions: `rsB`'s and the block's half entries. -/
theorem regions170 {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g) (hv : VG x g) {d : MachineData} :
    (c170.envAt k g d).regions = x.regsB ++ [(g 58, 3048)] :=
  regionsJ hx rfl hf hv

/-- **The XORs take the buffer from block `b` to block `b + 1`.** -/
theorem xor_bufAt {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    {S : SState} (hA : At2 k x.m0 fsz x.Out x.BufH c170 (PL x (LX x t G b)) g st)
    (hm : Match (c170.envAt k g st.data) S d) (hS : xorOk S = true)
    (hw : writesWithin S limX = true) :
    x.y.BufAt x.m0.dmem x.c.start t G (b + 1) d.dmem := by
  obtain ⟨⟨hv, -, -⟩, ⟨-, htl, -⟩, -, -, -, -, -, hG, -, -, -, -, -, -, -, h58, hb8, hbuf, hout⟩ :=
    hA.p
  set tab := (x.y.gs.getD G (0, [])).1 with htab
  have hmemG : x.y.gs.getD G (0, []) ∈ x.y.gs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG]; exact List.getElem_mem hG
  have htab2 : tab < 2 := by
    have := stepGroups_table (ws := x.y.wts) (by rw [← hx.mem.gs]; exact hmemG)
    rw [hx.mem.wts] at this; exact this
  have hgG : x.y.gs[G] = x.y.gs.getD G (0, []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG, Option.getD_some]
  have hctl : t < x.y.tasks := lt_of_lt_of_le htl hx.claim.2.1
  have hw512 := w_eq hx
  have hlo : x.y.sLo t = 512 * t := by simp only [SumsLayout.sLo, hw512]
  have hhi : x.y.sHi t = 512 * t + 512 := by
    rw [x.y.sHi_eq hx.mem.nLog9 hx.mem.n_pos hctl, hlo]
  have hstart : 512 * t + 64 * b + 64 ≤ x.y.n := by
    have := stop_le hx
    have : 512 * x.c.stop ≤ x.y.n := by have := Nat.div_mul_le_self x.y.n 512; omega
    omega
  have hbn := buf_nw hx
  have hreg := regions170 hx (k := k) hA.fixed hv (d := st.data)
  have h11 : (c170.envAt k g st.data).regions[11]? = some (g 58, 3048) := by rw [hreg]; rfl
  have h0 := region0 (k := k) (A := c170) rfl hA.fixed (d := st.data)
  have hmem0 : (c170.envAt k g st.data).mem0 = st.data.dmem := rfl
  have hbase : (g 58).toNat = x.y.buf.toNat + (48 * (512 * t + 64 * b) + 24 * tab) := by
    rw [h58, SumsLayout.halfA, toNat_add_ofNat _ _ (by omega)]
  refine x.y.bufAt_block hG (by rw [hlo, hhi]; omega) hbuf (fun xx hxx h1 h2 ↦ ?_)
    (fun xx hxx kk hkk hnot i hi ↦ ?_)
  · -- An entry of the block: its half of the group's table XORed with `out`'s row.
    rw [hlo] at h1 h2
    obtain ⟨s, hs, rfl⟩ : ∃ s, s < 64 ∧ xx = 512 * t + 64 * b + s := ⟨xx - (512 * t + 64 * b),
      by omega, by omega⟩
    have hq := ProverAsm.Model.KeccakGkr.stepInv_lt s
    have hsq : stepOf (stepInv s) = s := ProverAsm.Model.KeccakGkr.stepOf_stepInv' hs
    have ha : BytesAt (c170.envAt k g st.data).mem0
        (g 58 + BitVec.ofNat 64 (48 * stepOf (stepInv s)))
        (x.y.partE x.m0.dmem (512 * t + 64 * b + s) tab
          (x.y.doneG x.c.start t G b (512 * t + 64 * b + s))).toBytes := by
      rw [hmem0, hsq, h58, SumsLayout.halfA, add_add]
      have := hbuf _ hxx tab htab2
      rw [SumsLayout.halfA] at this
      rw [show 48 * (512 * t + 64 * b) + 24 * tab + 48 * s =
        48 * (512 * t + 64 * b + s) + 24 * tab by ring]
      exact this
    have hb := hout (stepInv s) hq
    rw [← hmem0] at hb
    have hx' := half_xor hm h11 h0 hS hq ha hb
    rw [hsq, h58, SumsLayout.halfA, add_add,
      show 48 * (512 * t + 64 * b) + 24 * tab + 48 * s = 48 * (512 * t + 64 * b + s) + 24 * tab by
        ring] at hx'
    rw [hgG, SumsLayout.halfA]
    simpa only [outE, hsq] using hx'
  · -- Any other byte of the buffer: the XORs write it only past an entry's half.
    have hp : x.y.halfA xx kk + BitVec.ofNat 64 i = x.y.buf + BitVec.ofNat 64 (48 * xx + 24 * kk + i) :=
      by rw [SumsLayout.halfA, add_add]
    have hpn : (x.y.buf + BitVec.ofNat 64 (48 * xx + 24 * kk + i)).toNat =
        x.y.buf.toNat + (48 * xx + 24 * kk + i) := toNat_add_ofNat _ _ (by omega)
    rw [hp, ← hmem0]
    have hgG' : x.y.gs[G].1 = tab := by rw [hgG]
    rw [hgG'] at hnot
    by_cases hin : 48 * (512 * t + 64 * b) + 24 * tab ≤ 48 * xx + 24 * kk + i ∧
        48 * xx + 24 * kk + i < 48 * (512 * t + 64 * b) + 24 * tab + 3048
    · have e : x.y.buf + BitVec.ofNat 64 (48 * xx + 24 * kk + i) =
          g 58 + BitVec.ofNat 64 (48 * xx + 24 * kk + i - (48 * (512 * t + 64 * b) + 24 * tab)) := by
        apply BitVec.eq_of_toNat_eq
        rw [hpn, toNat_add_ofNat _ _ (by rw [hbase]; omega), hbase]
        omega
      rw [e]
      exact xor_other hm h11 hS (by omega) (by rw [hlo] at hnot; omega)
    · refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, bq, sz, hb, hq1, hq2⟩ ↦ ?_
      simp only [limX, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · -- The frame: no byte of the buffer.
        have hfr : InRange x.fb (fsz + 8) (x.y.buf + BitVec.ofNat 64 (48 * xx + 24 * kk + i)) :=
          inLim_one h0 (lim := [(0, 0, 1680)]) (fun q hq ↦ by
            simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩)
            ⟨_, List.mem_singleton_self _, bq, sz, hb, hq1, hq2⟩
        exact hx.J _ (frame_scratch' hx hfr) (.inr (inRange_of_lt _ (by omega)))
      · rw [h11, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at hq1 hq2
        rw [hpn, hbase] at *
        omega


/-- Region `11` at the XORs is bytes of the buffer. -/
theorem region11_buf {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c170 (PL x (LX x t G b)) g st) {p : BitVec 64}
    (h : InLim (c170.envAt k g st.data) [(11, 0, 3048)] p) : x.Buf p := by
  obtain ⟨⟨hv, -, -⟩, ⟨-, htl, -⟩, -, -, -, -, -, hG, -, -, -, -, -, -, -, h58, hb8, -⟩ := hA.p
  have hmemG : x.y.gs.getD G (0, []) ∈ x.y.gs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG]; exact List.getElem_mem hG
  have htab2 : (x.y.gs.getD G (0, [])).1 < 2 := by
    have := stepGroups_table (ws := x.y.wts) (by rw [← hx.mem.gs]; exact hmemG)
    rw [hx.mem.wts] at this; exact this
  have hstart : 512 * t + 64 * b + 64 ≤ x.y.n := by
    have := stop_le hx
    have : 512 * x.c.stop ≤ x.y.n := by have := Nat.div_mul_le_self x.y.n 512; omega
    omega
  have hbn := buf_nw hx
  have h11 : (c170.envAt k g st.data).regions[11]? = some (g 58, 3048) := by
    rw [regions170 hx hA.fixed hv]; rfl
  have hin := inLim_one h11 (n := 3048) (fun q hq ↦ by
    simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩) h
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
  rw [h58, SumsLayout.halfA, add_add]
  exact inRange_of_lt _ (by omega)

/-- **A leaf to `c98` from the XORs** whose ghosts make region `11` group `G`'s entry. -/
theorem at98X {L LB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} {σ : List (Nat × Sym)}
    (hA : At2 k x.m0 fsz x.Out x.BufH c170 (PL x L) g st)
    (h11 : ∀ p, InLim (c170.envAt k g st.data) [(11, 0, 3048)] p → x.Buf p)
    (hm : Match (c170.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c98.i))
    (hok : edgeOkF 18 σ c170 c98 11 S limX = true)
    (hcov : (c170.dirty ++ limF).all (covered σ [] c170 c98) = true)
    (hσ : σ.all (fun q ↦ decide (40 ≤ q.1)) = true) {G : Nat} (hG : G < x.y.gs.length)
    (h40 : gOf σ (c170.envAt k g st.data) 40 = entryAt x G)
    (h45 : gOf σ (c170.envAt k g st.data) 45 = BitVec.ofNat 64 G)
    (hL : LB (gOf σ (c170.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out x.BufH c98 (PL x LB) (gOf σ (c170.envAt k g st.data)) st' := by
  have hv' : VG x (gOf σ (c170.envAt k g st.data)) := vG_gOf hσ hA.p.1.1
  have hf' : Fixed x.m0 fsz (gOf σ (c170.envAt k g st.data)) :=
    hA.fixed.of_low fun j hj ↦ gOf_keep' fun q hq h ↦ by
      have := List.all_eq_true.mp hσ q hq
      simp only [decide_eq_true_eq] at this
      omega
  have hk : Kept x.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine nextX hx hA rfl h11 hm hpc hok hcov hσ (fresh98 hx hf' hv' hG h40 hk) (fun q hq ↦ ?_) rfl hL
  simp only [c98, List.mem_singleton] at hq
  subst hq
  have hb : (c98.envAt k (gOf σ (c170.envAt k g st.data)) st'.data).base 11 = entryAt x G := by
    rw [Env.base_eq (b := gOf σ (c170.envAt k g st.data) 40) (n := 24) (by
      show (c98.regions _)[11]? = _
      rw [regions98 hx hf' hv']; rfl), h40]
  rw [hb]
  show (entryA.eval _) = _
  show gOf σ (c170.envAt k g st.data) 35 + (gOf σ (c170.envAt k g st.data) 45 +
      gOf σ (c170.envAt k g st.data) 45 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
  rw [hv' 35 (by decide) (by decide) (by decide), h45, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  show x.y.gp + _ = x.y.gp + _
  congr 2
  omega

/-- **From the XORs**: the next block, or past the chunk's last block the next group or, past the
last group, the next task. -/
theorem edge170 (hp : Placed code k) {t G b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out x.BufH c170 (PL x (LX x t G b)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.m0 fsz x.Out x.BufH c115 (PL x (L115 x t G (b + 1))) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c98 (PL x (L98 x t (G + 1))) g' st' ∨
      At2 k x.m0 fsz x.Out x.BufH c15 (PL x (L15 x t)) g' st') st := by
  obtain ⟨⟨hv, -, -⟩, ⟨hst, htl, h50⟩, h51, h52, h53, h54, h55, hG, h44, h46, h47, h48, h49, h56,
    h57, h58, hb8, -, -⟩ := hA.p
  have hlen := gs_len_lt hx
  have hg : gOf [] (c170.envAt k g st.data) = g := funext fun _ ↦ gOf_keep' fun _ h ↦ by cases h
  have h11 := fun p h ↦ region11_buf hx hA (p := p) h
  have hend : (SBool.cmp .eq .W64 (.var 57) (.var 54)).eval (c170.envAt k g st.data) =
      decide (b + 1 = 8) := by
    rw [cond_eq, eval_var, eval_var]
    show (g 57 == g 54) = _
    rw [h57, h54]
    by_cases h : b + 1 = 8
    · rw [h]; simp
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro he
      rw [BitVec.add_comm (g 52), BitVec.add_comm (g 52)] at he
      have he2 := congrArg (· - g 52) he
      simp only [BitVec.add_sub_cancel] at he2
      exact h (by have := ofNat_inj (by omega) (by omega) he2; omega)
  have hlast : (SBool.cmp .eq .W64 (.var 48) (.var 53)).eval (c170.envAt k g st.data) =
      decide (G + 1 = x.y.gs.length) := by
    rw [cond_eq, eval_var, eval_var]
    show (g 48 == g 53) = _
    rw [h48, h53]
    by_cases h : G + 1 = x.y.gs.length
    · rw [h]; simp
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (ofNat_inj (by omega) (by omega) he)
  refine At2.walk hp hA w170 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The next block.
    have hb1 : b + 1 ≠ 8 := by
      have h := hc.1
      simpa only [cond_not, hend, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        using h
    have hbuf := xor_bufAt hx hA hm xor_w170.1 (writes_of_edgeOkF ok_w170_block.1)
    refine .done _ ⟨_, .inl (nextX hx hA rfl h11 hm hpc ok_w170_block.1 ok_w170_block.2 (by decide)
      (fresh2_none (by decide)) (fun q hq ↦ by rw [show c115.aliases = [] from rfl] at hq; cases hq)
      rfl ?_)⟩
    rw [hg]
    exact ⟨⟨hst, htl, h50⟩, h51, h52, h53, h54, h55, hG, h44, h46, h47, h48, h49, h56, h57,
      by omega, hbuf⟩
  · -- The next group.
    have hb1 : b + 1 = 8 := by
      have h := hc.2.1
      dsimp only at h
      rw [cond_not, hend] at h
      simpa using h
    have hG1 : G + 1 ≠ x.y.gs.length := by
      have h := hc.1
      dsimp only at h
      rw [cond_not, hlast] at h
      simpa using h
    have hbuf := xor_bufAt hx hA hm xor_w170.2 (writes_of_edgeOkF ok_w170_group.1)
    have hctl : t < x.y.tasks := lt_of_lt_of_le htl hx.claim.2.1
    have hB : x.y.sHi t = x.y.sLo t + 64 * 8 := x.y.sHi_eq hx.mem.nLog9 hx.mem.n_pos hctl
    rw [hb1] at hbuf
    have hk : ∀ j, (∀ q ∈ σNextG, q.1 ≠ j) → gOf σNextG (c170.envAt k g st.data) j = g j :=
      fun j hj ↦ gOf_keep' hj
    have h40 : gOf σNextG (c170.envAt k g st.data) 40 = entryAt x (G + 1) := by
      rw [gOf_given' (rfl : σNextG.lookup 40 = _)]
      simp only [eval_add, eval_mul, eval_var, eval_lit]
      show g 35 + (g 48 + g 48 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
      rw [hv 35 (by decide) (by decide) (by decide), h48, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
        ← BitVec.ofNat_mul]
      show x.y.gp + _ = x.y.gp + _
      congr 2
      omega
    have h45 : gOf σNextG (c170.envAt k g st.data) 45 = BitVec.ofNat 64 (G + 1) := by
      rw [gOf_given' (rfl : σNextG.lookup 45 = _), eval_var]; exact h48
    refine .done _ ⟨_, .inr (.inl (at98X hx hA h11 hm hpc ok_w170_group.1 ok_w170_group.2
      (by decide) (by omega) h40 h45 ⟨⟨hst, htl, (hk 50 (by decide)).trans h50⟩,
        (hk 51 (by decide)).trans h51, (hk 52 (by decide)).trans h52,
        (hk 53 (by decide)).trans h53, ?_, (hk 55 (by decide)).trans h55, h45, h40, by omega,
        x.y.bufAt_nextGroup hB hbuf⟩))⟩
    rw [hk 54 (by decide), hk 52 (by decide)]; exact h54
  · -- The next task.
    have hb1 : b + 1 = 8 := by
      have h := hc.2.1
      dsimp only at h
      rw [cond_not, hend] at h
      simpa using h
    have hG1 : G + 1 = x.y.gs.length := by
      have h := hc.1
      dsimp only at h
      rw [cond_not, hlast] at h
      simpa using h
    have hbuf := xor_bufAt hx hA hm xor_w170.2 (writes_of_edgeOkF ok_w170_task.1)
    have hctl : t < x.y.tasks := lt_of_lt_of_le htl hx.claim.2.1
    have hB : x.y.sHi t = x.y.sLo t + 64 * 8 := x.y.sHi_eq hx.mem.nLog9 hx.mem.n_pos hctl
    rw [hb1] at hbuf
    have hbuf' := x.y.bufAt_nextGroup hB hbuf
    rw [hG1] at hbuf'
    refine .done _ ⟨_, .inr (.inr (nextX hx hA rfl h11 hm hpc ok_w170_task.1 ok_w170_task.2
      (by decide) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) rfl ?_))⟩
    rw [hg]
    exact ⟨⟨hst, htl, h50⟩, x.y.bufAt_nextTask hst hbuf'⟩

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
