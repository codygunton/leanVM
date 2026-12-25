module

public import ProverX64V3Clmul.Execute.SegRun.Own.Entry

/-!
# `Prediction::own` (x86-64): the entry's step

- `stop16`: `capacity_overflow`'s call (directive 16) reaches a stop;
- `base_ent`: the ghosts the entry's walk gives (`σEnt`) are `Base`'s;
- `reg0_of`, `frame_writes`: the frame's region and writes at a cut;
- `entry_step`: from the entry, a stop, `fin` with no cursors, or the first `malloc`'s return at
  `allocA` with `Pa`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)

public section

variable {A : Type} {c : Call A}

/-! ## The prediction's words -/

section
variable [Kraken.Labels]

/-- **The ghosts the entry's walk gives**, read from the prediction at the entry. -/
theorem base_ent (he : Entry c) {E : Env} (hb : E.base 2 = c.pr) (hm : E.mem0 = c.m0.dmem) :
    nMinS.eval E = BitVec.ofNat 64 c.nn ∧ (Sym.load 2 8 8).eval E = c.hc.ptr ∧
      (Sym.load 2 40 8).eval E = c.hd.ptr ∧
      (Sym.load 2 24 8).eval E = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 24) 8) ∧
      (Sym.load 2 88 8).eval E =
        BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 88) 8) := by
  have hP := he.pred
  have w : ∀ (o : Nat) (a : BitVec 64) (v : Nat), a = c.pr + BitVec.ofNat 64 o →
      WordAt c.m0.dmem a 8 v → E.load 2 o 8 = BitVec.ofNat 64 v := fun o a v ha h => by
    apply load_wordAt
    rw [hb, hm, ← ha]
    exact h
  have hcl := w 16 _ _ rfl hP.cursors.2.2.1
  have hdl := w 48 _ _ (by rw [BitVec.add_assoc]; rfl) hP.dcurs.2.2.1
  have hcp := w 8 _ _ rfl hP.cursors.2.1
  have hdp := w 40 _ _ (by rw [BitVec.add_assoc]; rfl) hP.dcurs.2.1
  have lcl := wordAt_lt hP.cursors.2.2.1
  have ldl := wordAt_lt hP.dcurs.2.2.1
  refine ⟨?_, by simp only [Sym.eval, hcp, BitVec.ofNat_toNat, BitVec.setWidth_eq],
    by simp only [Sym.eval, hdp, BitVec.ofNat_toNat, BitVec.setWidth_eq], ?_, ?_⟩
  · simp only [nMinS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hcl, hdl]
    have hu : (BitVec.ofNat 64 c.p.dcur.length).ult (BitVec.ofNat 64 c.p.at2.cursors.length) =
        decide (c.p.dcur.length < c.p.at2.cursors.length) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lcl, Nat.mod_eq_of_lt ldl]
    rw [hu]
    by_cases h : c.p.dcur.length < c.p.at2.cursors.length
    · simp only [h, decide_true, ite_true, Call.nn, Nat.min_eq_right (Nat.le_of_lt h)]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, Call.nn,
        Nat.min_eq_left (Nat.le_of_not_lt h)]
  · simp only [Sym.eval]; rw [load_word, hb, hm]
  · simp only [Sym.eval]; rw [load_word, hb, hm]

/-- The leaf's test `n & n = 0`. -/
theorem eval_nzero {E : Env} (h : nMinS.eval E = BitVec.ofNat 64 c.nn) (hlt : c.nn < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 nMinS nMinS) (.lit 0)).eval E = decide (c.nn = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, h]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- The runtime at the entry. -/
theorem Entry.rtNow (he : Entry c) : RtNow c c.σ [] c.m0 :=
  ⟨⟨he.rt.2.1, he.rt.2.2.1, he.rt.2.2.2.2.1⟩, fun _ h => .inl h, rfl, (fun _ h => nomatch h),
    HoleKept.refl _⟩

end

/-! ## `capacity_overflow` -/

variable [Host] {k : Nat}

/-- **`capacity_overflow`'s call**: from a state at directive 16 whose 8 bytes below RSP are data
memory, the run is at a stop. -/
theorem stop16 (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 16))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
    (Host.addrOf (k + 17)).toBitVec
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have := (rspOf st.data).isLt
        omega
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  refine walk_cases hp wStop16 hwf (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => ?_
  · simp only [List.mem_singleton] at hlf; subst hlf; rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · simp only [List.mem_singleton] at hlf
    subst hlf
    exact .done _ ⟨_, by simp [stopEntries], hh.2.2.1⟩

/-- **A leaf at `capacity_overflow`'s call**, RSP 8 into the frame. -/
theorem stop16_leaf (hp : Placed code k) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st) {S : SState}
    (hm : Match (B.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hpc : st'.pc = Host.addrOf (k + 16)) : Eventually (step1 Host.exe) AtStop st' := by
  have h0 := region0 hrs hA
  have hnw := hA.wf.noWrap 0 _ _ h0
  have hr := rsp_of hrs hA hm hrsp
  have hb8 : (c.base + BitVec.ofNat 64 8).toNat = c.base.toNat + 8 :=
    toNat_add_ofNat _ 8 (by simp only [frameSize] at hnw; omega)
  refine stop16 hp hpc (by rw [hr, hb8]; omega) fun i hi => ?_
  rw [hr, show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ h0 i (by simp only [frameSize]; omega))

/-! ## The entry's step -/

/-- Region 0 of a cut at ghosts placing the frame. -/
theorem reg0_of {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (h : g 17 = c.base) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (c.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get, hrs]
  simp only [baseRs, List.cons_append, List.getElem?_cons_zero, Option.map_some, h]

/-- The frame's range is writable. -/
theorem frame_writes (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    {d : MachineData} (hrt : RtNow c σ' bl d) :
    ∀ q ∈ lim0, ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Safe σ' (b + BitVec.ofNat 64 i) := fun q hq b n hb => by
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  have h0 := hb
  rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨-, rfl⟩ := h0
  exact ⟨by simp [frameSize], writes_safe he hrs hA hrt (.inl rfl) hb⟩

/-- **The entry's step.** -/
theorem entry_step (hp : Placed code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 0) entry (Pe c) g st) : Goal k c 0 g st := by
  have hd : st.data = c.m0 := hA.p
  obtain ⟨hokF, hcvF, hok, hcv, hW, hrsp, hrdi, hrsp2, hW0⟩ := ok_ent
  obtain ⟨h17, -, h4, -, -, -⟩ := cut_ghosts entry_rs entry_labels hA
  set E := entry.envAt k g st.data with hE
  have hEb : E.base 2 = c.pr := by
    rw [Env.base_eq (show E.regions[2]? = some (g Reg64.rsi.idx, 96) from rfl), h4]
  have hEm : E.mem0 = c.m0.dmem := by rw [← hd]; rfl
  obtain ⟨b22, b23, b24, b25, b26⟩ := base_ent he hEb hEm
  have hnn : c.nn < 2 ^ 60 := he.cursors
  have hrt0 : RtNow c c.σ [] st.data := hd ▸ he.rtNow
  have hdf : E.df = false := by rw [hE, ← he.df, ← hd]; rfl
  refine At2.walk hp hA wEnt ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- no cursors: on to the result
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 nMinS nMinS) (.lit 0)).eval E = true := hc.1
    have h0 : c.nn = 0 := by
      rw [eval_nzero b22 (by omega)] at hz
      simpa using hz
    have hm0 : Match E wEnt.S0 st'.data := hm
    have hpc0 : st'.pc = Host.addrOf (k + fin.i) := hpc
    have hrt1 : RtNow c c.σ [] st'.data :=
      RtNow.leaf hA hrt0 hm0 hW0 (frame_writes he entry_rs hA hrt0)
    have hA7 : At2 k c.m0 frameSize (Out c) (heap c 7) fin (Pf c) (gOf σEntFin E) st' :=
      At2.next hA hm0 hpc0 hokF (fresh2_none (by decide))
        (fun q hq => by cases hq) (align_ok he (reg0_of rfl (by exact h17)))
        (covered_cov (fun _ _ => rfl) hcvF fun _ h => h)
        ⟨⟨hm0.df.trans hdf, b22, b23, b24, b25, b26⟩, ⟨c.σ, .inl ⟨h0, rfl, rfl, hrt1⟩⟩⟩
    exact .done _ (.inr ⟨7, _, hA7, by simp [μ]⟩)
  · -- `malloc(8 n)`
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 nMinS nMinS) (.lit 0)).eval E = false := hc.1
    have hn0 : c.nn ≠ 0 := by
      rw [eval_nzero b22 (by omega)] at hz
      simpa using hz
    have hb : rspOf st1.data = c.base := by
      rw [rsp_of entry_rs hA hm hrsp]; exact BitVec.add_zero _
    have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hrt1 : RtNow c c.σ [] st1.data := RtNow.leaf hA hrt0 hm hW (frame_writes he entry_rs hA hrt0)
    have hrdi' : (reg st1.data .rdi).toNat = c.blk := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ hrdi]
      show (BinOp.apply .mul .W64 (nMinS.eval E) (Sym.eval E (.lit 8))).toNat = _
      rw [b22]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Call.blk]
      have : 8 * c.nn < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt (by omega : c.nn < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hPc : RtPre c.rt c.S c.σ st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ st1.data.df = false :=
      ⟨he.rtPre_call hrt1 hb hk1, by rw [hrdi']; simp only [Call.blk]; omega, hm.df.trans hdf⟩
    refine (At2.call hA hm hpc (hmal c.σ) hPc rfl (σ := σEnt) (res := [(.rax, 21)]) (resM := [])
      (p := 6) (lim := lim0) (clim := []) (cp := [])
      (Rc := rtFoot c c.σ st1.data (fun _ ↦ False)) hok
      fun st2 ⟨⟨σ', hal⟩, hdf2⟩ => ?_).mono fun st2 h => .inr ⟨1, _, h, by simp [μ]⟩
    rw [hrdi'] at hal
    refine ⟨callEff_regs he hrt1 hb hk1 (fun _ h => h.elim) (fun _ _ _ _ _ _ _ h => h) hal.1
        (regsOk_base he entry_rs entry_labels hA [])
        (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      align_ok he (reg0_of rfl (by exact h17)),
      fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
      ⟨⟨hdf2, b22, b23, b24, b25, b26⟩, Nat.pos_of_ne_zero hn0, ⟨σ', ?_⟩⟩⟩
    show (reg st2.data .rax = 0 ∧ _) ∨ (reg st2.data .rax ≠ 0 ∧ _)
    rcases hal.2 with ⟨h0, hlive⟩ | ⟨h0, hH, -, hlive⟩
    · exact .inl ⟨h0, RtNow.same hrt1 hk1 hal.1 hlive hal.2.2⟩
    · exact .inr ⟨h0, RtNow.alloc he hrt1 hk1 hal.1 hH hlive hal.2.2⟩
  · exact (stop16_leaf hp entry_rs hA hm hrsp2 hpc).mono fun _ h => .inl (.inr h)

end

end ProverX64V3Clmul.Execute.SegRun.Own
