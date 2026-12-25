module

public import ProverAsm.Witness.X64.BlockLanes.StepsLanes
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: the first segment, and into the rounds

- `Ok.leafKeep`: a walk that writes only the frame's region keeps the live blocks, the state, `u`
  and the committed segments;
- `PB.congr`, `StU.congr`: the facts read only the ghosts below `39`;
- `c372_step`: the first `lanes` call commits segment `0` (`c429`);
- `c429_step`: with `depth = 24` the frees (`c618`), else round `1` (`c460`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)
open ProverAsm.Witness.X64.BlockLanes (blDst BlDsts BlLanesSpec)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-! ## Ghosts -/

/-- The ghosts after an edge whose `σ` sets only ghosts from `39`. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 39 ≤ q.1) (env : Env)
    {j : Nat} (hj : j < 39) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    cases h : σ.lookup j with
    | none => rfl
    | some v => exact absurd (hσ _ (lookup_mem h)) (by omega)
  simp only [gOf, sv, this, Option.getD_none, Sym.eval]

section
variable [Host] {x : Ctx} {g g' : Nat → BitVec 64}

theorem PBuf.congr (he : ∀ j < 39, g' j = g j) {d : MachineData} (h : PBuf x g d) :
    PBuf x g' d := by
  obtain ⟨⟨hB, h25, hdf⟩, h22, h8⟩ := h
  refine ⟨⟨hB.congr fun j hj ↦ he j ?_, by rw [he 25 (by omega)]; exact h25, hdf⟩,
    by rw [he 22 (by omega)]; exact h22, by rw [he 22 (by omega)]; exact h8⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  omega

theorem PB.congr (he : ∀ j < 39, g' j = g j) {d : MachineData} (h : PB x g d) : PB x g' d := by
  obtain ⟨hb, h23, h24, h27, hrt⟩ := h
  refine ⟨hb.congr he, by rw [he 23 (by omega)]; exact h23, by rw [he 24 (by omega)]; exact h24,
    by rw [he 27 (by omega)]; exact h27, ?_⟩
  show RtNow x [(g' 24, stateBytes), (g' 23, stateBytes), (g' 22, 8 * x.len)] d.dmem
  rw [he 24 (by omega), he 23 (by omega), he 22 (by omega)]
  exact hrt

omit [Host] in
theorem StU.congr (he : ∀ j < 39, g' j = g j) {r : Nat} {d : DataMem} (h : StU g r d) :
    StU g' r d := by
  unfold StU
  rw [he 23 (by omega), he 24 (by omega)]
  exact h

end

/-! ## Leaves -/

section
variable [Host] {k : Nat} {x : Ctx} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

/-- **A walk writing only the frame's region keeps the function's blocks**: the runtime, the state,
`u` and the committed segments. -/
theorem Ok.leafKeep (hx : Ok x) (hA : At2 k x.m0 48 Out H A P g st) (hrs : A.rs = rs)
    (hB : BaseG x g) (hrt : Live x g st.data.dmem) (hm : Match (A.envAt k g st.data) S st1.data)
    (hlim : writesWithin S [(6, 0, 1256)] = true) :
    Live x g st1.data.dmem ∧ (∀ {r}, StU g r st.data.dmem → StU g r st1.data.dmem) ∧
      (∀ {M}, M ≤ x.q → SegDone x (g 22) M st.data.dmem → SegDone x (g 22) M st1.data.dmem) := by
  have h21 := hB.2.2.2.2.2.2
  have hW := hm.sameOutside_within hA.wf hlim
  have notL : ∀ {b : BitVec 64 × Nat},
      b ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] → ∀ {o}, o < b.2 →
      ¬ InLim (A.envAt k g st.data) [(6, 0, 1256)] (b.1 + BitVec.ofNat 64 o) :=
    fun hb _ ho ↦ hx.blockNotLeaf hrs h21 hrt hb (inRange_add ho)
  have keepBuf : ∀ {b : BitVec 64 × Nat},
      b ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] → b.2 = stateBytes →
      ∀ {f}, BufIs st.data.dmem b.1 12800 f → BufIs st1.data.dmem b.1 12800 f :=
    fun hb h2 _ h j hj ↦ (h j hj).of_sameOutside hW fun i hi _ ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact notL hb (by rw [h2]; unfold stateBytes; omega)
  refine ⟨rtNow_leaf hx hrs h21 hA hm hW hrt, fun h ↦ ⟨keepBuf st_mem rfl h.1,
    keepBuf u_mem rfl h.2⟩, fun hM h ↦ h.keep hW fun mm hmm l hl w hw z hz i hi ↦ ?_⟩
  obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) (by omega : mm < x.q) hl hw hz hi
  rw [e]; exact notL buf_mem ho

/-- `24 - depth = 0`, as the code tests it, is `depth = 24`. -/
theorem cond_last (hx : Ok x) {env : Env} (h4 : env.vars 4 = BitVec.ofNat 64 x.depth) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.lit 24) (.var 4)) (.lit 0)).eval env =
      decide (x.depth = 24) := by
  have h1 := hx.depthPos
  have h2 := hx.depth_le
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, h4]
  by_cases hd : x.depth = 24
  · rw [hd]; decide
  · have hne : BitVec.ofNat 64 24 - BitVec.ofNat 64 x.depth ≠ BitVec.ofNat 64 0 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    simp [hne, hd]

/-! ## The first segment -/

/-- **The first `lanes` call**: segment `0` of the zero state. -/
theorem c372_step (hp : Placed code k) (hx : Ok x) (hls : BlLanesSpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c372 (P62 x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out NoH c429 (P429 x) g' st') st := by
  obtain ⟨⟨⟨⟨hB, h25, hdf⟩, h22, h8⟩, h23, h24, h27, hrt⟩, hstu⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v372 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c372.envAt k g st.data
  have hq := hx.q_pos
  have hstu0 : StU g (x.depth * 0) st.data.dmem := by rw [Nat.mul_zero]; exact hstu
  have hrdx : (reg st1.data .rdx).toNat = 0 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ chk_372.2.2.2.2.1]; rfl
  obtain ⟨hr, -, hpre, hrt1, hstu1, hseg1, -⟩ := hx.lanesLeaf hA rfl (by decide) hB hm chk_372.1
    chk_372.2.1 chk_372.2.2.1 chk_372.2.2.2.1 chk_372.2.2.2.2.2.1 h27 hq hrdx hrt hstu0
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hdf
  refine (At2.call hA hm hpc (B := c429) (hls (g 22) (g 23) x.len 0) hpre rfl (σ := [])
    (res := []) (resM := []) (p := 7) (lim := L6') (clim := []) (cp := [])
    (Rc := fun a ↦ BlDsts (g 22) 0 a ∨ scratch st1.data x.S' a) chk_372.2.2.2.2.2.2
    fun st2 hpost ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  obtain ⟨heff, hrt2, hstu2, hseg2, hdf2⟩ := hx.lanesRet hA rfl rfl hB hm hr hq hrt1 hstu1 hseg1
    hpost
  rw [Nat.mul_zero] at hstu2
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
    frameAlign_ok hx rfl rfl hB.2.2.2.2.2.2,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
      (H' := NoH (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h),
    ⟨⟨⟨⟨hB, h25, hdf2⟩, h22, h8⟩, h23, h24, h27, hrt2⟩, hstu2, hseg2⟩⟩

/-- **Into the rounds**: with `depth = 24` no round, to the frees; else round `1`. -/
theorem c429_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c429 (P429 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c618 (P618 x) g' st') ∨
        ∃ g', At2 k x.m0 48 x.Out NoH c460 (P460 x) g' st' ∧ rnd g' = 1) st := by
  obtain ⟨hpb, hstu, hseg⟩ := hA.p
  have hB := hpb.1.1.1
  have h21 := hB.2.2.2.2.2.2
  have h4 := g4_depth hx hA
  have hq := hx.q_pos
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v429 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `depth = 24`: the frees
    obtain ⟨hrt1, -, hseg1⟩ := hx.leafKeep hA rfl hB hpb.2.2.2.2 hm chk_429.1
    have hd : x.depth = 24 := by
      have h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.lit 24) (.var 4)) (.lit 0)).eval
          (c429.envAt k g st.data) = true := hc.1
      rw [cond_last hx (env := c429.envAt k g st.data) h4] at h
      exact of_decide_eq_true h
    have hq1 : x.q = 1 := by unfold Ctx.q; rw [hd]
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := c618) (σ := []) (p := 7) (lim := L6')
      chk_429.2.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨?_, ?_⟩⟩)
    · obtain ⟨hb, h23, h24, h27, -⟩ := hpb
      exact ⟨⟨⟨hb.1.1, hb.1.2.1, hm.df.trans hb.1.2.2⟩, hb.2⟩, h23, h24, h27, hrt1⟩
    · rw [hq1]; exact hseg1 (by omega) hseg
  · -- round `1`
    have hd : x.depth ≠ 24 := by
      have h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.lit 24) (.var 4)) (.lit 0)).eval
          (c429.envAt k g st.data) = false := hc.1
      rw [cond_last hx (env := c429.envAt k g st.data) h4] at h
      exact of_decide_eq_false h
    obtain ⟨hrt1, hstu1, hseg1⟩ := hx.leafKeep hA rfl hB hpb.2.2.2.2 hm chk_429.2.2.1
    let env := c429.envAt k g st.data
    have he : ∀ j < 39, gOf σ460 env j = g j := fun j hj ↦ gOf_low (by decide) env hj
    have hr : rnd (gOf σ460 env) = 1 := rfl
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c460) (σ := σ460) (p := 7) (lim := L6')
      chk_429.2.2.2 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (frameAlign_ok hx rfl rfl (by rw [he 21 (by omega)]; exact h21))
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h)) ?_, hr⟩)
    unfold P460
    rw [hr]
    have hdv := hx.depthDvd
    have hd12 : x.depth ≤ 23 := by have := hx.depth_le; omega
    refine ⟨?_, by rw [hr], by rw [hr]; omega, StU.congr he (hstu1 hstu), ?_⟩
    · obtain ⟨hb, h23, h24, h27, -⟩ := hpb
      exact PB.congr he ⟨⟨⟨hb.1.1, hb.1.2.1, hm.df.trans hb.1.2.2⟩, hb.2⟩, h23, h24, h27, hrt1⟩
    · rw [he 22 (by omega), show (1 - 1) / x.depth + 1 = 1 by simp]
      exact hseg1 (by omega) hseg

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
