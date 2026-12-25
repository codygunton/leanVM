module

public import ProverAsm.Layout.FillJob.Jump.BackSteps
public import ProverAsm.Layout.FillJob.Jump.RowStepsR
public meta import ProverAsm.Layout.FillJob.Jump.BackSteps

/-!
# `JUMP`'s block closure: the start's step

From `c0` (the start's state and ghosts), the guard `32 t < nRows` (RCX the trace's rows, R14 `32 t`): no row from
`32 t`, to the end `cE` with the padding block in the buffer (`c0_toE`); else to the loop's head `cR`. The guard's
third leaf, `F64::inv(1)` of an empty block, needs `min (nRows - 32 t) (min 32 (height - 32 t)) = 0`, which
`FillBlockPre` excludes (`c0_cW_false`); so `cW`'s step is vacuous (`cW_step`).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Bus.X64.LayoutTables (untouched)
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)

set_option Elab.async false

@[expose] public section

/-! ## The guard's conditions -/

section
variable [Kraken.Labels] (E : Env)

/-- The guard: RCX at most R14. -/
theorem eval_guard :
    ((SBool.cmp .ult .W64 (.var 101) (.var 114)).or (SBool.cmp .eq .W64 (.var 101) (.var 114))).eval E =
      decide ((E.vars 101).toNat ≤ (E.vars 114).toNat) := by
  show (CmpOp.apply .ult .W64 (E.vars 101) (E.vars 114) || CmpOp.apply .eq .W64 (E.vars 101) (E.vars 114)) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : (E.vars 101).toNat ≤ (E.vars 114).toNat
  · rw [decide_eq_true h]
    rcases Nat.lt_or_eq_of_le h with h | h
    · simp [h]
    · simp [BitVec.eq_of_toNat_eq h]
  · rw [decide_eq_false h]
    have h1 : ¬ (E.vars 101).toNat < (E.vars 114).toNat := by omega
    have h2 : E.vars 101 ≠ E.vars 114 := fun he => h (by rw [he])
    simp [h1, h2]

theorem eval_min1 (a b : Sym) :
    ((Sym.ite (.not (.cmp .ult .W64 a b)) b a).eval E).toNat = min (a.eval E).toNat (b.eval E).toNat := by
  show (if !(CmpOp.apply .ult .W64 (a.eval E) (b.eval E)) then b.eval E else a.eval E).toNat = _
  by_cases h : (a.eval E).toNat < (b.eval E).toNat
  · simp [CmpOp.apply, low_W64, BitVec.ult, h]
    omega
  · simp [CmpOp.apply, low_W64, BitVec.ult, h]
    omega

theorem eval_min2 (a b : Sym) :
    ((Sym.ite (.cmp .ult .W64 a b) a b).eval E).toNat = min (a.eval E).toNat (b.eval E).toNat := by
  show (if CmpOp.apply .ult .W64 (a.eval E) (b.eval E) then a.eval E else b.eval E).toNat = _
  by_cases h : (a.eval E).toNat < (b.eval E).toNat
  · simp [CmpOp.apply, low_W64, BitVec.ult, h]
    omega
  · simp [CmpOp.apply, low_W64, BitVec.ult, h]
    omega

omit [Kraken.Labels] in
/-- `x - y` of `y ≤ x`, from `-y + x` and from `x - y`. -/
theorem toNat_negAdd {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (-y + x).toNat = x.toNat - y.toNat := by
  rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]

/-- **The block's row counts at the start**: `lenS` and `lenS'` of the start's words are `blen`. -/
theorem eval_lens {n h t32 : Nat} (h101 : (E.vars 101).toNat = n) (h114 : (E.vars 114).toNat = t32)
    (h202 : (E.vars 202).toNat = h) (h203 : E.vars 203 = -E.vars 114) (h204 : (E.vars 204).toNat = min 32 (h - t32))
    (hn : t32 < n) (hh : t32 < h) :
    (lenS.eval E).toNat = min (min 32 (h - t32)) (n - t32) ∧
      (lenS'.eval E).toNat = min (min 32 (h - t32)) (n - t32) := by
  have hnS : (nS.eval E).toNat = n - t32 := by
    show (BinOp.apply .sub .W64 (E.vars 101) (E.vars 114)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h101, h114]
  have hH : ((Sym.bin .add .W64 (.var 203) (.var 202)).eval E).toNat = h - t32 := by
    show (BinOp.apply .add .W64 (E.vars 203) (E.vars 202)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h203, toNat_negAdd (by omega), h202, h114]
  have hN : ((Sym.bin .add .W64 (.var 203) (.var 101)).eval E).toNat = n - t32 := by
    show (BinOp.apply .add .W64 (E.vars 203) (E.vars 101)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h203, toNat_negAdd (by omega), h101, h114]
  refine ⟨?_, ?_⟩
  · rw [eval_min1, hnS]
    show min _ (E.vars 204).toNat = _
    rw [h204]
    omega
  · rw [eval_min1, eval_min2, hH, hN, show ((Sym.lit 32).eval E).toNat = 32 from rfl]
    omega

/-- With rows from `32 t` and `32(%rsp)` not zero, the block's row count is not zero. -/
theorem eval_lenZ (hn : (E.vars 114).toNat < (E.vars 101).toNat) (h204 : E.vars 204 ≠ 0) :
    (SBool.cmp .eq .W64 (.bin .and .W64 lenS lenS) (.lit 0)).eval E = false := by
  have hd : nS.eval E ≠ 0 := by
    show BinOp.apply .sub .W64 (E.vars 101) (E.vars 114) ≠ 0
    simp only [BinOp.apply, low_W64, ext_W64]
    intro h
    exact absurd (sub_eq_zero.mp h) fun he => by rw [he] at hn; omega
  have hl : lenS.eval E ≠ 0 := by
    show (if (SBool.not (.cmp .ult .W64 nS (.var 204))).eval E then E.vars 204 else nS.eval E) ≠ 0
    split
    · exact h204
    · exact hd
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (lenS.eval E) (lenS.eval E)) (BitVec.ofNat 64 0) = false
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne]
  exact hl

end

section
variable [Host] {k : Nat} {J : Job} {Fresh : BitVec 64 → Prop} {d0 : DataMem}

/-- The start's ghosts: RCX the trace's rows, R14 `32 t`, `16(%rsp)` the height, `24(%rsp)` `-32 t`, `32(%rsp)`
`min 32 (height - 32 t)`. -/
theorem start_vars (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0
    J.lines J.t J.m0) :
    (startG J.y J.m0 101).toNat = J.a.trace.jump.size ∧ (startG J.y J.m0 114).toNat = J.t * runRows ∧
      (startG J.y J.m0 202).toNat = J.a.height ∧ startG J.y J.m0 203 = -startG J.y J.m0 114 ∧
      (startG J.y J.m0 204).toNat = min 32 (J.a.height - J.t * runRows) := by
  have hfr := hJ.1
  have h114 : (startG J.y J.m0 114).toNat = J.t * runRows := by
    rw [show startG J.y J.m0 114 = reg J.m0 .r14 from rfl, hfr.2.1, Nat.mul_comm]
  have hw : ∀ o v, wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 8 = v →
      (BitVec.ofNat 64 (wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 8)).toNat = v := fun o v h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Runtime.LibcWitness.wordOf_lt _ _), h]
  refine ⟨hfr.2.2.2.1, h114, ?_, ?_, ?_⟩
  · rw [startG_word _ _ (by decide)]
    exact hw 16 _ hfr.2.2.2.2.1.2
  · apply BitVec.eq_of_toNat_eq
    rw [startG_word _ _ (by decide), hw 24 _ hfr.2.2.2.2.2.1.2, BitVec.toNat_neg, h114, Nat.mul_comm]
  · rw [startG_word _ _ (by decide), hw 32 _ hfr.2.2.2.2.2.2.1.2, Nat.mul_comm]
    rfl

/-- **`Common` at the start.** -/
theorem common_start (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0
    J.lines J.t J.m0) : Common J (startG J.y J.m0) J.m0 :=
  ⟨⟨J.σ0, BlockRtAt.of_pre hJ⟩, hJ.2.2.2.2.2.1, fun _ _ => rfl⟩

omit [Host] in
/-- The forward pass's buffer before any row: the padding block. -/
theorem fwd_zero (a : FillArgs) (t : Nat) : fwd a t 0 = padBuf .jump := by
  apply Vector.ext
  intro c hc
  apply Vector.ext
  intro i hi
  rw [fwd_get a t 0 c hc i hi]
  rfl

/-- **The padding block in the buffer at the start.** -/
theorem pad_start (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0
    J.lines J.t J.m0) {g : Nat → BitVec 64} {st : MachineState} (hst : st.data = J.m0) :
    BufB (c0.envAt k g st.data).mem0 (rspOf J.m0 + BitVec.ofNat 64 bufOff) (padBuf .jump) := by
  have hnw : NoWrap (rspOf J.m0) frameSize := hJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  show BufB st.data.dmem _ _
  rw [hst]
  refine (bufB_iff ?_).mp hJ.2.2.1
  unfold NoWrap at hnw ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := bufOff) (by decide),
    Nat.mod_eq_of_lt (by simp only [bufOff, frameSize] at hnw ⊢; omega)]
  simp only [bufOff, frameSize, show ProverAsm.Model.Witness.Tables.TableKind.jump.nCommittedColumns = 14 from rfl]
    at hnw ⊢
  omega

/-- **Rows from `32 t`: the loop's head at row `0`**, the running product `1`. The leaf (`Sy`) writes only the
frame, leaves the buffer untouched, keeps the start's ghosts and gives the head's row, product and row counts. -/
theorem c0_toR
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c0 P g st) (hst : st.data = J.m0) (hg : g = startG J.y J.m0)
    {Sy : SState} (hm : Match (c0.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + cR.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ c0 cR 10 Sy dirtyAll = true) (hkey : keysOk σ = true)
    (hw : writesWithin Sy [(0, 0, frameSize + 8)] = true) (hu : untouched Sy 0 352 3584 = true)
    (hk : keepOk σ = true) (hsv : svIs σ [(27, .lit 0), (28, .lit 1), (220, lenS), (225, lenS')] = true)
    (hlt : J.t * runRows < J.a.trace.jump.size) :
    At2 k J.m0 8 J.Out H0 cR (RAt J) (gOf σ (c0.envAt k g st.data)) st1 := by
  subst hg
  obtain ⟨h101, h114, h202, h203, h204⟩ := start_vars hJ
  have hh : J.t * runRows < J.a.height := hJ.2.2.2.1
  have hS : Start J := ⟨⟨Fresh, d0, hJ⟩, hS8⟩
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hfnw := frame_noWrap hJ.2.2.2.2.1 hS8 hJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc : Common J (startG J.y J.m0) st.data := by rw [hst]; exact common_start hJ
  have hrd : ∀ p, Rd J p → st.data.dmem.get? p = J.m0.dmem.get? p := fun p _ => by rw [hst]
  have hrd' : ∀ p, Rd J p → st1.data.dmem.get? p = J.m0.dmem.get? p := fun p hp =>
    ((hm.sameOutside_within hA.wf hw) p fun h =>
      hp.not_frame hS (Fragment.inFrag_of_inLim hr0 hfnw (by decide) h)).trans (hrd p hp)
  obtain ⟨hl, hl'⟩ := eval_lens (c0.envAt k (startG J.y J.m0) st.data) h101 h114 h202 h203 h204 hlt hh
  have hlen : J.len = min (min 32 (J.a.height - J.t * runRows)) (J.a.trace.jump.size - J.t * runRows) := rfl
  have hlen32 : J.len < 2 ^ 64 := lt_of_le_of_lt (blen_le J.a J.t) (by decide)
  have hofLen : (BitVec.ofNat 64 J.len).toNat = J.len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32]
  refine enter_cR hS hA rfl rfl rfl (.inl rfl) hm hpc hok hk hkey hrd hrd' (j := 0)
    (common_leaf_pre hJ hS8 hA rfl hc hm hw fun x hx => gOf_keep hk (List.mem_cons_of_mem _ hx))
    (gOf_svIs hsv (List.mem_cons_self ..)) ?_ ?_ ?_ ?_ ?_
  · rw [hlen]
    have : (32 : Nat) = runRows := rfl
    omega
  · rw [gOf_svIs hsv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
    exact BitVec.eq_of_toNat_eq (by rw [hl, hofLen, hlen])
  · rw [gOf_svIs hsv (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))]
    exact BitVec.eq_of_toNat_eq (by rw [hl', hofLen, hlen])
  · show J.BufIs st1.data (fwd J.a J.t 0)
    rw [fwd_zero]
    exact buf_same hm hr0 (pad_start hJ hst) hu
  · rw [gOf_svIs hsv (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
    rfl

/-- **No rows from `32 t`: the end**, the padding block in the buffer. The leaf (`Sy`) writes only the frame,
leaves the buffer untouched and keeps the start's ghosts. -/
theorem c0_toE
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c0 P g st) (hst : st.data = J.m0) (hg : g = startG J.y J.m0)
    {Sy : SState} (hm : Match (c0.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + cE.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ c0 cE 10 Sy dirtyAll = true)
    (hw : writesWithin Sy [(0, 0, frameSize + 8)] = true) (hu : untouched Sy 0 352 3584 = true)
    (hk : keepOk σ = true) (hge : J.a.trace.jump.size ≤ J.t * runRows) :
    At2 k J.m0 8 J.Out H0 cE (EAt J) (gOf σ (c0.envAt k g st.data)) st1 := by
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hc : Common J g st.data := by rw [hst, hg]; exact common_start hJ
  have hg' : ∀ x ∈ 17 :: keepG, gOf σ (c0.envAt k g st.data) x = g x := fun x hx => gOf_keep hk hx
  have hnw : NoWrap (rspOf J.m0) frameSize := hJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbuf := pad_start hJ (k := k) (g := g) hst
  refine hA.next_out hm hpc hok (fresh2_none (by decide)) (by nofun) (by nofun) (fun a h => .inl ?_)
    ⟨common_leaf_pre hJ hS8 hA rfl hc hm hw fun x hx => hg' x (List.mem_cons_of_mem _ hx), ?_⟩
  · rcases h with h | h
    · refine inLim_same (D := dirtyAll) (fun q hq => ?_) (by obtain ⟨q, hq, hr⟩ := h; exact ⟨q, List.mem_append_left _ hq, hr⟩)
      simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
      have h17 := hg' 17 (by decide)
      have h22 := hg' 22 (by decide)
      rcases hq with rfl | rfl
      · show (cE.regions _)[0]? = (c0.regions g)[0]?
        rw [Cut.regions_get, Cut.regions_get, show cE.rs[0]? = some (17, frameSize + 8) from rfl,
          show c0.rs[0]? = some (17, frameSize + 8) from rfl, Option.map_some, Option.map_some]
        simp only [gOf] at h17 ⊢
        rw [h17]
      · show (cE.regions _)[5]? = (c0.regions g)[5]?
        rw [Cut.regions_get, Cut.regions_get, show cE.rs[5]? = some (22, 56) from rfl,
          show c0.rs[5]? = some (22, 56) from rfl, Option.map_some, Option.map_some]
        simp only [gOf] at h22 ⊢
        rw [h22]
    · exact h.elim
  · rw [blockOut_ge hge]
    exact buf_same hm hr0 hbuf hu

/-- **The empty block's call is not reached**: with rows from `32 t`, the block has a row. -/
theorem c0_cW_false
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    {g : Nat → BitVec 64} {d : MachineData} (hg : g = startG J.y J.m0)
    (h1 : (SBool.cmp .eq .W64 (.bin .and .W64 lenS lenS) (.lit 0)).eval (c0.envAt k g d) = true)
    (h2 : ((SBool.cmp .ult .W64 (.var 101) (.var 114)).or (SBool.cmp .eq .W64 (.var 101) (.var 114))).eval
      (c0.envAt k g d) = false) : False := by
  obtain ⟨-, -, -, -, h204⟩ := start_vars hJ
  have hh : J.t * runRows < J.a.height := hJ.2.2.2.1
  have h204' : startG J.y J.m0 204 ≠ 0 := fun h0 => by
    rw [h0] at h204
    have : 0 < min 32 (J.a.height - J.t * runRows) := Nat.lt_min.mpr ⟨by decide, by omega⟩
    exact this.ne h204
  rw [eval_guard] at h2
  have hn : (g 114).toNat < (g 101).toNat := by
    have := of_decide_eq_false h2
    exact Nat.lt_of_not_le this
  rw [eval_lenZ _ hn (by rw [hg]; exact h204')] at h1
  cases h1

/-- **The piece's start** `c0`: to the end (no row from `32 t`) or to the loop's head at row `0`. -/
theorem c0_step (hp : Placed code k)
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) : StepOk k J 0 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 c0 (C0At J) g st at hA
  obtain ⟨hst, hg⟩ := hA.p
  obtain ⟨h101, h114, h202, h203, h204⟩ := start_vars hJ
  obtain ⟨⟨hw0, hu0⟩, hk0⟩ := by simpa only [Bool.and_eq_true] using c0_E
  refine hA.walk hp w0 ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩
  · -- no row from `32 t`: the end
    obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    rw [eval_guard] at hc
    have hle : (g 101).toNat ≤ (g 114).toNat := of_decide_eq_true hc
    rw [hg, h101, h114] at hle
    refine .done _ (.inr ⟨57, _, c0_toE hJ hS8 hA hst hg hm hpc edge_c0_cE_0 hw0 hu0 hk0 hle, ?_⟩)
    show 0 < 64 * 33 + 100
    decide
  · -- `F64::inv(1)` of an empty block: not reached
    obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := hl
    exact (c0_cW_false hJ hg h1 h2).elim
  · -- rows from `32 t`: the loop's head at row `0`
    obtain ⟨hm, ⟨-, h2, -⟩, hpc⟩ := hl
    obtain ⟨⟨⟨hw2, hu2⟩, hk2⟩, hsv2⟩ := by simpa only [Bool.and_eq_true] using c0_R
    rw [eval_guard] at h2
    have hgt : (g 114).toNat < (g 101).toNat := Nat.lt_of_not_le (of_decide_eq_false h2)
    rw [hg, h101, h114] at hgt
    refine .done _ (.inr ⟨1, _, c0_toR hJ hS8 hA hst hg hm hpc edge_c0_cR_2 key_c0_cR_2 hw2 hu2 hk2 hsv2 hgt, ?_⟩)
    show 64 * (J.len - (gOf (mkσ edgeCap [] c0 cR w0.S2) (c0.envAt k g st.data) 27).toNat) + 40 - rank 1 <
      64 * 33 + 100
    have := blen_le J.a J.t
    have : J.len = blen J.a J.t := rfl
    have : rank 1 = 0 := rfl
    have : (32 : Nat) = runRows := rfl
    omega

/-- **After `F64::inv(1)`** (`cW`): never reached, its facts `False`. -/
theorem cW_step : StepOk k J 55 := fun _ _ hA => by
  change At2 k J.m0 8 J.Out H0 cW (fun _ _ => False) _ _ at hA
  exact hA.p.elim

end

end

end ProverAsm.Layout.FillJob.Jump
