module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Setup
public import ProverX64V3Clmul.Execute.SegWalk.PowKit
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), from the word to the put: the steps

Over the piece `X c w fl dst` (`Pow.Setup`), the machine stepped to `s'` at every cut:

- `ends_run`: from the word's end, the destination's cell `fp + dst` below `MAX_CELLS` and `μ`
  (`mu_at`), or `ExecError::new` (`OutOfMemory`) and the error exit 9593 with the error's first 12
  bytes in RAX and EBX;
- `powH_run`: the power's loop (`PowKit.pow_run`, `GPowLoop`'s loop over the cut `powH`);
- `mu_run`: from `μ`, `g^μ`'s word (`powAcc 1 2 μ`) in ghost 28 at the power's end (`powD`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre AtP KeptG gE regions_rs lookup_none)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.FieldE (mul64 square64)
open ProverX64V3Clmul.Pool.GPowers (powAcc)

@[expose] public section

/-- **The handler's facts past the read loop**: its code placed, `ExecError::new`'s contract,
`HandlerPre`, the word below `2^128`, `floor` and `dst` `u32`s, the machine `s'` with the entry's
own ranges and rows. -/
structure PCtxOk [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (w fl dst : Nat) (s' : SegMem GPow) : Prop where
  hp : On ρ k c
  hE : ExecErrorNewE ρ c.rt c.S
  H : HandlerPre c
  hw : w < 2 ^ 128
  hfl : fl < 2 ^ 32
  hdst : dst < 2 ^ 32
  own : s'.seg.own = c.s.seg.own

/-- At the power's end: `g^e`'s word in ghost 28. -/
def PD [Kraken.Labels] (c : HCtx) (w fl dst : Nat) (s' : SegMem GPow) (e : Nat)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF (X c w fl dst) fr s' (fun _ ↦ True) g m ∧ g 28 = powAcc 1#64 2#64 e

/-- At the power's head: the exponent `e > 0` (ghost 24, high word 25 zero), the base `b` (ghost
26) and the result `r` (ghost 28) with `powAcc r b e = powAcc 1 2 μ`. -/
def PH [Kraken.Labels] (c : HCtx) (w fl dst : Nat) (s' : SegMem GPow) (mu e : Nat)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF (X c w fl dst) fr s' (fun _ ↦ True) g m ∧ g 24 = BitVec.ofNat 64 e ∧ g 25 = 0#64 ∧
    powAcc (g 28) (g 26) e = powAcc 1#64 2#64 mu

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {w fl dst : Nat} {s' : SegMem GPow}

omit [Host] in
theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide

namespace PCtxOk

variable (T : PCtxOk ρ k c w fl dst s')
include T

theorem L : LPre (X c w fl dst) fr [] where
  toHFrame := T.H.toHFrame
  ex := X_exOk
  tlt := by show 0 < maxCells; decide
  frIn := PutKit.frIn_of T.H.toHFrame fr_ok
  osOk := fun _ h ↦ by cases h

theorem mu_lt : max (ceilLog w) fl < 2 ^ 32 := by
  have := ceilLog_le w T.hw
  have := T.hfl
  omega

end PCtxOk

/-- **The cuts over the frame, the segment, the hint and the lookup** alias the hint's ghost and
keep the lookup 16-aligned. -/
theorem al_ok {B : Cut2} (hrs : B.rs = PutKit.rs ++ [(50, 24), (69, 16)])
    (hal : B.aliases = [(.var 50, 2, 0)]) {g : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_singleton] at hq
  subst hq
  show g 50 = (B.envAt k g d).base 2 + BitVec.ofInt 64 0
  rw [Env.base_eq (n := 24) (by rw [regions_rs (k := k) hrs]; rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem bd_ok (H : HFrame c) {B : Cut2} (hrs : B.rs = PutKit.rs ++ [(50, 24), (69, 16)])
    (hbd : B.bounds = [alignFact 3 16]) {g : Nat → BitVec 64} (hg : Gh (X c w fl dst) g)
    {d : MachineData} : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hbd, List.mem_singleton] at hq
  subst hq
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have hlk := H.on.consts.1 spillLabel hl
  have b3 : (B.envAt k g d).base 3 = addrOf spillLabel := by
    rw [Env.base_eq (n := 16) (by rw [regions_rs (k := k) hrs]; rfl)]
    exact (pgh hg).lk
  show (BinOp.apply .and .W64 ((B.envAt k g d).base 3 + BitVec.ofInt 64 0)
    (BitVec.ofNat 64 15)).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, b3]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := hlk.2.1
  omega

/-- The regions of a cut over the frame, the segment, the hint and the lookup are data memory at
the entry. -/
theorem rsL_mapped (H : HandlerPre c) {B : Cut2} (hrs : B.rs = PutKit.rs ++ [(50, 24), (69, 16)])
    {g : Nat → BitVec 64} (hg : Gh (X c w fl dst) g) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hr i hi
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have hlk := H.on.consts.1 spillLabel hl
  rw [regions_rs (k := k) hrs] at hr
  simp only [List.map_cons, List.map_nil, hg.base, hg.sa, (pgh hg).q, (pgh hg).lk] at hr
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hr).1
  interval_cases r <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl⟩ := hr
  · exact H.frame.mapped i hi
  · exact H.on.held.mapped (c.sa, segBytes) List.mem_cons_self i hi
  · exact H.hint.mapped i (by simp only [hintBytes]; omega)
  · rw [hlk.1 i (by simp [Field.Inv.spillBytes]; omega)]; rfl

/-! ## From the word's end -/

/-- **From the word's end**: below `MAX_CELLS`, at `mu`; past it, the error exit 9593 with the
error's first 12 bytes in RAX and EBX; or a stop entry in `ExecError::new`. -/
theorem ends_run (T : PCtxOk ρ k c w fl dst s') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH ends (PF (X c w fl dst) fr s' fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      (c.fp + dst < maxCells ∧ ∃ g', At2 k c.m0 8 (Out c) NoH mu
        (PF (X c w fl dst) fr s' fun _ ↦ True) g' st') ∨
      (maxCells ≤ c.fp + dst ∧ st'.pc = Host.addrOf (k + 9593) ∧
        ErrOut c (fw c) PutEach.kept s' (ErrStored c FrameAddress.outOfMemoryTag) st'.data ∧
        PutEach.ErrRegs9593 c st'.data) ∨ ρ.Stp st') st := by
  have hg : Gh (X c w fl dst) g := hA.p.1
  have ho := pgh hg
  have hfp : c.fp < 2 ^ 32 := T.H.locals.fpLt
  have hlt : cellC.eval (ends.envAt k g st.data) = decide (c.fp + dst < 268435456) :=
    cellC_eval ho.fp hfp ho.dstV T.hdst
  refine T.hp.walk hA (On.hintL hg (pgh hg).q (by simp [lookupLabels, spillLabel]) (pgh hg).lk T.hp rfl rfl _) wEnds ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc⟩ := hl
  · -- Below `MAX_CELLS`: `μ` and the cell.
    have hc : cellC.eval (ends.envAt k g st.data) = true := hcd.1
    rw [hlt] at hc
    have hmu : muS.eval (ends.envAt k g st.data) = BitVec.ofNat 64 (max (ceilLog w) fl) :=
      muS_eval ho.w0 ho.w1 T.hw ho.flV T.hfl
    have hcell : cellS.eval (ends.envAt k g st.data) = BitVec.ofNat 64 (c.fp + dst) :=
      cellS_eval ho.fp ho.dstV T.hdst
    have hg' : Gh (X c w fl dst) (gOf σM (ends.envAt k g st.data)) := by
      refine PutKit.Gh.of_eq hg (fun j _ ↦ ?_) X_exOk
      by_cases h75 : j = 75
      · subst h75
        show muS.eval _ = g 75
        rw [hmu, ho.mu]
      by_cases h74 : j = 74
      · subst h74
        show cellS.eval _ = g 74
        rw [hcell, ho.cell]
      · have e : sv σM j = .var j := by
          simp [sv, σM, List.lookup, beq_eq_false_iff_ne.2 h75, beq_eq_false_iff_ne.2 h74]
        show (sv σM j).eval _ = g j
        rw [e]
        rfl
    exact .done _ (.inl ⟨by simpa [maxCells] using hc, _, PutKit.frame_leaf T.L (A := ends) (B := mu)
      (restA := [(50, 24), (69, 16)]) rfl rfl hA (P' := PF (X c w fl dst) fr s' fun _ ↦ True) id
      T.own (σ := σM) (lim := []) (p := 4) ok_endsMu.1 (by rw [List.append_nil]; exact ok_endsMu.2)
      (fun q hq ↦ by cases hq) hg' hm hpc (fresh2_none (by decide)) (al_ok rfl rfl)
      (bd_ok T.H.toHFrame rfl rfl hg') id⟩)
  · -- Past `MAX_CELLS`: `ExecError::new`, then the error exit 9593.
    have hc : cellC.eval (ends.envAt k g st.data) = false := hcd.1
    rw [hlt] at hc
    have hge : maxCells ≤ c.fp + dst := by simpa [maxCells] using hc
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_endsErr
    refine (ObsKit.err_leaf T.hp.ok T.hp.full T.hp.hin (X := X c w fl dst) (fr := fr) (B := afterErr)
      (restA := [(50, 24), (69, 16)]) (tag := 6) T.hE T.H.toPieceCore T.L.frIn
      rfl rfl rfl hA (rsL_mapped T.H rfl hg) hA.p T.own hm hpc rfl hok hlim (by decide) hcov
      hrsp hrdi hrcx hrsi ho.prog htag (by decide) (by decide) rfl rfl rfl).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine T.hp.walk h2 (run_cut T.hp h2.p) wAfterErr ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm3, -, hpc3⟩ := hl
        obtain ⟨hB, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr) (E := exitErr)
          T.H.toHFrame h2 hm3 hpc3 ok_errExit.1 ok_errExit.2 rfl rfl rfl rfl rfl (by decide)
        have h0 : (exitErr.envAt k (gOf [] (afterErr.envAt k
            (gC [] [] errRes (ends.envAt k g st.data) st2.data) st2.data)) st3.data).regions[0]? =
            some (c.R - 8#64, FrameAddress.frameBytes + 8) := by
          rw [PutKit.regions_rs (k := k) (B := exitErr) (rest := []) rfl]
          exact congrArg (fun x ↦ some (x, 2808)) hB.p.1
        have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide)
          rfl rfl
        exact .done _ (.inr (.inl ⟨hge, hpc3, hEo, hR⟩))
      · obtain ⟨-, hc', -⟩ := hl
        have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
            (afterErr.envAt k (gC [] [] errRes (ends.envAt k g st.data) st2.data) st2.data) =
              false := hc'.1
        rw [niche_ne h2.p.2.2.1] at h0
        exact absurd h0 (by decide)
    · exact .done _ (.inr (.inr h2))

/-! ## The power -/

omit [Host] in
theorem σH0_none : ∀ j, KeptG j → σH0.lookup j = none :=
  lookup_none (ks := [24, 25, 26, 28]) rfl (by decide)

omit [Host] in
theorem σD0_none : ∀ j, KeptG j → σD0.lookup j = none :=
  lookup_none (ks := [28]) rfl (by decide)

/-- **The power's loop** from its head with the exponent `e > 0` below `2^32`: at the power's end
with `g^μ`'s word, or a stop entry (`PowKit.pow_run`). -/
theorem powH_run (T : PCtxOk ρ k c w fl dst s') {mu : Nat} :
    ∀ e, ∀ {g : Nat → BitVec 64} {st : MachineState}, 0 < e → e < 2 ^ 32 →
      At2 k c.m0 8 (Out c) NoH powH (PH c w fl dst s' mu e) g st →
      Eventually ρ.tr (fun st' ↦ AtP k (X c w fl dst) powD (PD c w fl dst s' mu) st' ∨
        ρ.Stp st') st := by
  intro e g st he0 he hA
  obtain ⟨hP, h24, h25, hinv⟩ := hA.p
  obtain ⟨hHH0, hHH1, hcH0, hcH1⟩ := ok_powHH
  obtain ⟨hHD0, hHD1, hcD0, hcD1⟩ := ok_powHD
  refine (PowKit.pow_run T.L T.own (R := fun _ ↦ True) (fun _ _ _ h ↦ h) (A := powH) (D := powD)
    (restA := [(50, 24), (69, 16)]) rfl rfl
    (fun hg ↦ On.hintL hg (pgh hg).q (by simp [lookupLabels, spillLabel]) (pgh hg).lk T.hp rfl rfl _) (S := fun set ↦ if set then wPowH.S1 else wPowH.S0)
    (pA := 4) (pD := 2) ?_ (fun set ↦ by cases set; exacts [⟨hHH0, hcH0⟩, ⟨hHH1, hcH1⟩])
    (fun set ↦ by cases set; exacts [⟨hHD0, hcD0⟩, ⟨hHD1, hcD1⟩]) (fresh2_none (by decide))
    (fresh2_none (by decide)) (al_ok rfl rfl) (fun q hq ↦ by cases hq)
    (fun hg ↦ bd_ok T.H.toHFrame rfl rfl hg) (by intro _ _ _ q hq; cases hq) e he0 (by omega)
    (PutKit.at2_withP hA ⟨hP, trivial, h24, h25, hinv⟩)).monoR fun st' h ↦ ?_
  · intro P g st R hA hin k1 k2
    refine T.hp.walk hA hin wPowH ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k1 false st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 false st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k1 true st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 true st' hm hcd.1 hcd.2.1 hpc, trivial⟩
  · rcases h with ⟨g', hD⟩ | h
    · exact .inl ⟨g', PutKit.at2_withP hD ⟨hD.p.1, hD.p.2.2⟩⟩
    · exact .inr h

/-- **From `μ`** (ghost 75): `g^μ`'s word in ghost 28 at the power's end, or a stop entry. -/
theorem mu_run (T : PCtxOk ρ k c w fl dst s') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH mu (PF (X c w fl dst) fr s' fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c w fl dst) powD (PD c w fl dst s' (max (ceilLog w) fl)) st' ∨ ρ.Stp st') st := by
  have hg : Gh (X c w fl dst) g := hA.p.1
  have ho := pgh hg
  have hmu := T.mu_lt
  have hz := zeroC_eval (env := mu.envAt k g st.data) ho.mu hmu
  refine T.hp.walk hA (On.hintL hg (pgh hg).q (by simp [lookupLabels, spillLabel]) (pgh hg).lk T.hp rfl rfl _) wMu ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc⟩ := hl
  · -- `μ = 0`: the power `1`.
    have h0 : zeroC.eval (mu.envAt k g st.data) = true := hcd.1
    rw [hz] at h0
    have hgD : Gh (X c w fl dst) (gOf σD0 (mu.envAt k g st.data)) := hg.over X_exOk σD0_none
    exact .done _ (.inl ⟨_, PutKit.frame_leaf T.L (A := mu) (B := powD)
      (restA := [(50, 24), (69, 16)]) rfl rfl hA (P' := PD c w fl dst s' (max (ceilLog w) fl))
      (fun h ↦ h) T.own (σ := σD0) (lim := []) (p := 2) ok_muD.1
      (by rw [List.append_nil]; exact ok_muD.2) (fun q hq ↦ by cases hq) hgD hm hpc
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hP' ↦
        ⟨hP', by rw [of_decide_eq_true h0, Pool.GPowers.powAcc_zero]; rfl⟩⟩)
  · -- `μ > 0`: the loop from `μ`, `2`, `1`.
    have h0 : zeroC.eval (mu.envAt k g st.data) = false := hcd.1
    rw [hz] at h0
    have hpos : 0 < max (ceilLog w) fl := by have := of_decide_eq_false h0; omega
    have hgH : Gh (X c w fl dst) (gOf σH0 (mu.envAt k g st.data)) := hg.over X_exOk σH0_none
    have h24 : gOf σH0 (mu.envAt k g st.data) 24 = BitVec.ofNat 64 (max (ceilLog w) fl) := by
      show (Sym.un .trunc .W32 (.var 75)).eval (mu.envAt k g st.data) = _
      exact PutKit.trunc_eval (by exact ho.mu) hmu
    refine powH_run T _ hpos hmu (PutKit.frame_leaf T.L (A := mu) (B := powH)
      (restA := [(50, 24), (69, 16)]) rfl rfl hA (P' := PH c w fl dst s' (max (ceilLog w) fl)
        (max (ceilLog w) fl)) (fun h ↦ h) T.own (σ := σH0) (lim := []) (p := 4) ok_muH.1
      (by rw [List.append_nil]; exact ok_muH.2) (fun q hq ↦ by cases hq) hgH hm hpc
      (fresh2_none (by decide)) (al_ok rfl rfl) (bd_ok T.H.toHFrame rfl rfl hgH)
      fun hP' ↦ ⟨hP', h24, rfl, rfl⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow
