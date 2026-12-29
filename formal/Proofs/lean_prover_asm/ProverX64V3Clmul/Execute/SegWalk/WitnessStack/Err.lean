module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Setup
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.On
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Err
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the cuts' side conditions and the run's error

- `dirty_fw`, `exit_conds`, `lim_frame`, `rs_mapped`: a cut over `rsH` (dirty `dirtyH`) is the
  handler's (`fw`), its walks write the frame, its regions are data memory at the entry;
- `run_err`: `b + len > MAX_CELLS`: `ExecError::new` from the entry (`ErrStep.err_call`, the
  machine as at the entry), then the error exit 9593 (`ErrStep.err_out`), the error's first
  12 bytes in RAX and EBX (`errIn_of`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run)
open FrameAddress (Out NoH frameBytes outOfMemoryTag edgeOk2_lim niche_ne toNat_ofNat_lt
  ult_ofNat)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len : Nat}

/-! ## The cuts' frame -/

/-- **Which regions a cut before the loop has**: the three before the pop (`ex = []`), or also the
popped stream's 40 bytes, its id within the count. -/
@[expose] def ExOk (r : Run) (c : HCtx) (ex : List (Nat × Nat)) : Prop :=
  ex = [] ∨ (ex = [(24, 40)] ∧ c.sid < r.streams.size)

/-- A cut over `rsH3 ++ ex`'s regions are data memory at the entry. -/
theorem rs_mapped (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex) (hex : ExOk r c ex) {g : Nat → BitVec 64} (hg : GhR c sp g)
    {d : MachineData} :
    ∀ (j : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[j]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro j b n hb
  rw [regions_ghx hrs hg] at hb
  obtain ⟨⟨m0, -⟩, ⟨m1, -⟩, ⟨m2, -⟩, -⟩ := entry_regions_ok H
  rcases hex with rfl | ⟨rfl, hsid⟩
  · have hj : j < 3 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases j <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · exact m0
    · exact m1
    · exact m2
  · have hj : j < 4 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases j <;>
      simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · exact m0
    · exact m1
    · exact m2
    · rw [hg.bk]; exact (H.block hsid).mapped

/-- **A frame byte in a dirty range of `dirtyH` and `ex`'s is one the handler writes** (`fw`). -/
theorem dirty_fw (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex) (hex : ExOk r c ex)
    (hd : B.dirty = dirtyH ++ exDirty ex) {g : Nat → BitVec 64} (hg : GhR c sp g)
    {d : MachineData} {p : BitVec 64} (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : fw c p := by
  by_contra hfw
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [regions_ghx (k := k) hrs hg] at hb
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  have hin : ∀ j n, 8 ≤ j → j + n ≤ frameBytes + 8 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [FrameAddress.sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  rcases List.mem_append.1 hq with hq | hq
  swap
  · -- the popped stream's 40 bytes, apart from the frame
    rcases hex with rfl | ⟨rfl, hsid⟩
    · simp [exDirty] at hq
    · simp only [exDirty, List.mapIdx_cons, List.mapIdx_nil, Nat.add_zero,
        List.mem_singleton] at hq
      subst hq
      simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      rw [hg.bk] at h1 h2
      have hnwB : NoWrap (blk sp c.sid) 40 := (H.block hsid).noWrap
      have hpB : InRange (blk sp c.sid) 40 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwB]; omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwB hnwF (H.block hsid).frame hpB hp
  simp only [dirtyH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
  · refine hfw (.inl (.inl ?_))
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inl (.inr (.inl (hin 200 errBytes (by decide) (by decide) h1 h2))))
  · exact hfw (.inl (.inr (.inr (hin 536 4 (by decide) (by decide) h1 (by omega)))))
  · exact hfw (.inr (.inr (.inr (.inr (hin 2320 72 (by decide) (by decide) h1 (by omega))))))

/-- The handler's end at an exit cut over `rsH3 ++ ex`, its dirty ranges `dirtyH` and `ex`'s:
`ErrStep.err_out`'s side conditions. -/
theorem exit_conds (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex) (hex : ExOk r c ex)
    (hd : B.dirty = dirtyH ++ exDirty ex) {g : Nat → BitVec 64} (hg : GhR c sp g)
    {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (c.R - 8#64, frameBytes + 8) ∧
      (∀ p, InLim (B.envAt k g d) B.dirty p →
        InRange (frameReg c.R).1 (frameReg c.R).2 p → fw c p) :=
  ⟨by rw [regions_ghx hrs hg]; rfl, fun _ h hp ↦ dirty_fw H hrs hex hd hg h hp⟩

/-- A walk's writes in region 0 (`(0, lo, hi)`, `hi ≤ frameBytes + 8`) are frame bytes. -/
theorem lim_frame (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex)
    {g : Nat → BitVec 64} (hg : GhR c sp g) {d : MachineData}
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameBytes + 8) :
    ∀ a, InLim (B.envAt k g d) lim a → InRange (frameReg c.R).1 (frameReg c.R).2 a := by
  rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, hqh⟩ := hl q hq
  simp only [frameBytes] at hqh
  rw [hq0, regions_ghx hrs hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
  exact FrameAddress.frame_of H.toHFrame (by omega) (by simp only [frameRegBytes]; omega)
    (by omega)

theorem Gh.err {g : Nat → BitVec 64} (hg : Gh c r sp base len g) {B : Cut2}
    {d d' : MachineData} : Gh c r sp base len (gC [] [] errRes (B.envAt k g d) d') := by
  have hne : ∀ j ∈ ghK, j ≠ 40 ∧ j ≠ 42 := by decide
  exact hg.of_eq fun j hj ↦ CellAddress.gC_err (hne j hj).1 (hne j hj).2

theorem GhP.err {b : Nat} {g : Nat → BitVec 64} (hg : GhP c r sp b len g) {B : Cut2}
    {d d' : MachineData} : GhP c r sp b len (gC [] [] errRes (B.envAt k g d) d') := by
  have hne : ∀ j ∈ ghPK, j ≠ 40 ∧ j ≠ 42 := by decide
  exact hg.of_eq fun j hj ↦ CellAddress.gC_err (hne j hj).1 (hne j hj).2

/-! ## The numbers -/

/-- The numbers the code tests: `fp`, `base`, `len`. -/
theorem nums (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len) :
    c.fp < 2 ^ 32 ∧ base < 2 ^ 32 ∧ len < 2 ^ 32 := by
  refine ⟨H.locals.fpLt, ?_, ?_⟩
  · have := FrameAddress.wordAt_lt hh.1; simpa using this
  · have := FrameAddress.wordAt_lt hh.2; simpa using this

omit [Host] in
/-- **`b = fp + base`**, both `u32`s. -/
theorem bSym_eval [Kraken.Labels] {env : Env} {fp b : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 b)
    (hfp : fp < 2 ^ 32) (hb : b < 2 ^ 32) : bSym.eval env = BitVec.ofNat 64 (fp + b) := by
  have hb' : Sym.bytesOf (BitVec.ofNat 64 b) 0 4 = BitVec.ofNat 64 b := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show b < 2 ^ (8 * 4) by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [bSym, Sym.eval, BinOp.apply, UnOp.apply, low, ext, h30, h33, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, hb']
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

/-- The run's end `b + len`, as the code adds it: `fp + base`, then `len`. -/
abbrev runSym : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 30) (.un (.bytes 0 4) .W64 (.var 33)))
    (.un (.bytes 0 4) .W64 (.var 36))

omit [Host] in
/-- **The test `b + len ≤ MAX_CELLS`** (`b + len < MAX_CELLS + 1`). -/
theorem runLt_eval [Kraken.Labels] {env : Env} {fp b l : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 fp) (h33 : env.vars 33 = BitVec.ofNat 64 b)
    (h36 : env.vars 36 = BitVec.ofNat 64 l) (hfp : fp < 2 ^ 32) (hb : b < 2 ^ 32)
    (hl : l < 2 ^ 32) :
    (SBool.cmp .ult .W64 runSym (.lit 268435457)).eval env = decide (fp + b + l ≤ maxCells) := by
  have hby : ∀ x : Nat, x < 2 ^ 32 → Sym.bytesOf (BitVec.ofNat 64 x) 0 4 = BitVec.ofNat 64 x :=
    fun x hx ↦ by
      unfold Sym.bytesOf
      rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt (show x < 2 ^ (8 * 4) by omega)]
  have e : runSym.eval env = BitVec.ofNat 64 (fp + b + l) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, h30, h33, h36, Width.bits,
      BitVec.setWidth_eq, BitVec.toNat_add, hby b hb, hby l hl]
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by omega)]
    omega
  show CmpOp.apply .ult .W64 (runSym.eval env) (BitVec.ofNat 64 268435457) = _
  rw [e, ult_ofNat (by omega) (by decide)]
  unfold maxCells
  simp only [decide_eq_decide]
  omega

/-! ## `b + len > MAX_CELLS` -/

/-- **The error exit 9593** from the cut after the run's `ExecError::new`. -/
theorem run_exit (hp : WOn ρ k c rd sp) (H : WitnessPre c rd r sp es) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr
      (PErr c c.s outOfMemoryTag (Gh c r sp base len)) g st) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 9593) ∧
      ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st'.data) st := by
  obtain ⟨hg, -, hcap, -⟩ := hA.p
  refine hp.walk hA (hp.cut3 hg.toGhR rfl rfl _) wAfterErr ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hg' : Gh c r sp base len (gOf [] (afterErr.envAt k g st.data)) := hg.over (by decide)
    obtain ⟨h0, hd⟩ := exit_conds (k := k) (B := exitErr) (d := st'.data) H rfl (Or.inl rfl) rfl
      hg'.toGhR
    obtain ⟨hB, hE⟩ := err_out (E := exitErr) (p := 3) (kept := kept) H.toHFrame hA hm hpc
      ok_errExit.1 ok_errExit.2 (by decide) rfl (fun _ h ↦ by cases h) hg' h0 rfl
      (fun x hx ↦ by simp only [kept, List.mem_singleton] at hx; subst hx; rfl) hd
    have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide) rfl rfl
    exact .done _ ⟨hpc, ErrOut.of_body hE.toHandlerEnd (ErrBodyS.res hE.err
      fun _ h ↦ ⟨h, hR.1, hR.2⟩)⟩
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
        (afterErr.envAt k g st.data) = false := hc.1
    rw [niche_ne (env := afterErr.envAt k g st.data) hcap] at h0
    exact absurd h0 (by decide)

/-- **`b + len > MAX_CELLS`**: the call of `ExecError::new` from the entry, then the error exit
9593, or a stop entry in the call. -/
theorem run_err (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len) {st1 : MachineState}
    (hm : Match (entry.envAt k (gE c r sp base len) c.m0) wEntry.S1 st1.data)
    (hpc : Stop.Ok (entry.envAt k (gE c r sp base len) c.m0) k st1
      (.call execErrorNewLabel 900)) :
    Eventually ρ.tr (fun st ↦ (st.pc = Host.addrOf (k + 9593) ∧
      ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st.data) ∨ ρ.Stp st) st1 := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (base := base) (len := len) H.toHandlerPre
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, -, htag⟩ := ok_entryErr
  refine (err_call hp.ok hp.full hp.hin (tag := 6) (B := afterErr) (Q := Gh c r sp base len) hE H.toPieceCore hA rfl
    (by rw [regions_gh3 rfl hg.toGhR]; rfl) (rs_mapped H rfl (Or.inl rfl) hg.toGhR)
    (CellAddress.step_refl H.toHandlerPre fun _ ↦ rfl) rfl H.rsp H.on.df
    hm hpc rfl hok hlim (lim_frame H rfl hg.toGhR (by decide)) hcov hrsp hrdi hrcx
    ((hm.regs .rsi _ hrsi).trans hg.prog) htag rfl (by decide) (by decide) (by decide) rfl
    (fun _ q hq ↦ by cases hq) (fun _ ↦ hg.err)).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (run_exit hp H h2).monoR fun _ h ↦ .inl h
  · exact .done _ (.inr h2)

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
