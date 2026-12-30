module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Obs

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the cell `p = fp + dst`

After the observe (`obs`, 2002), the piece `X c value dst` (`Inverse.Setup`) reads the hint again:

- `obs_pD`: the hint re-opened at `pD` (`PutKit.hint_leaf`), the machine as at `obs`;
- `hint_kept`: the hint's bytes at a cut over the frame and the segment are the entry's, so `dst`
  reads as at the entry (`pS_eval`);
- `pD_next`: `p` below `MAX_CELLS`, the piece's end `vIn` (2019) with `p` in RBX (`PV`); past it,
  `ExecError::new` and the error exit 9593 (`OutOfMemory`) after the observe.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH niche_ne out_hint)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OD OW so)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (OPre)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **At `vIn`**: the observe done (`GetKit.OD`), RBX the cell `p = fp + dst` (ghost 49). -/
def PV [Kraken.Labels] (c : HCtx) (value dst : Nat) (g : Nat → BitVec 64) (m : MachineData) :
    Prop :=
  OD (X c value dst) fr g m ∧ g 49 = BitVec.ofNat 64 (c.fp + dst)

end

public section

theorem pD_dirty : ∀ q ∈ pD.dirty, (q.1 = 0 ∧ q.2.2 ≤ 2808) ∨ (q.1 = 1 ∧ q.2.2 ≤ 272) := by
  decide +kernel

section
variable [Kraken.Labels] {env : Env}

/-- **The cell `fp + dst`**, as `pD`'s leaf forms it from `fp` and the hint's `dst`. -/
theorem pS_eval {fp v : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp)
    (hl : (Sym.load 2 8 4).eval env = BitVec.ofNat 64 v) :
    pS.eval env = BitVec.ofNat 64 (fp + v) := by
  show BinOp.apply .add .W64 (env.vars 55) ((Sym.load 2 8 4).eval env) = _
  rw [h55, hl]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofNat_add]

end

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value dst : Nat}

/-- A ghost a leaf's `σ` does not name is the cut's. -/
theorem gOf_none {σ : List (Nat × Sym)} {A : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    {j : Nat} (h : σ.lookup j = none) : gOf σ (A.envAt k g d) j = g j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

/-- **The hint's bytes are the entry's** at a cut over the frame, the segment and `rest`, its
dirty ranges in the frame and the segment. -/
theorem hint_kept (Hh : HandlerPre c) {B : Cut2} {rest : List (Nat × Nat)}
    (hrs : B.rs = PutKit.rs ++ rest)
    (hd : ∀ q ∈ B.dirty, (q.1 = 0 ∧ q.2.2 ≤ 2808) ∨ (q.1 = 1 ∧ q.2.2 ≤ 272))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (hg : Gh (X c value dst) g) {p : BitVec 64}
    (hp : InRange c.q hintBytes p) : st.data.dmem.get? p = c.m0.dmem.get? p := by
  have hreg := PutKit.regions_eq (k := k) (B := B) (rest := rest) hrs hg (d := st.data)
  have hnwF : NoWrap (c.R - 8#64) 2808 := Hh.frame.noWrap
  have hnwS : NoWrap c.sa 272 := Hh.on.held.disj.1 _ List.mem_cons_self
  have hi : (p - c.q).toNat < hintBytes := hp
  have hpe : c.q + BitVec.ofNat 64 (p - c.q).toNat = p := base_off _ _
  refine hA.frame _ fun h ↦ ?_
  rcases h with ⟨⟨r, lo, hi'⟩, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [hreg] at hb
    rcases hd _ hq with ⟨h0, hle⟩ | ⟨h0, hle⟩ <;> dsimp only at h0 hle h1 h2 <;> subst h0 <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · have hF : InRange (c.R - 8#64) 2808 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF]; dsimp only [X, ObsKit.X] at h1 h2; omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' Hh.hint.noWrap hnwF Hh.hint.frame
        hp hF
    · have hS : InRange c.sa 272 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; dsimp only [X, ObsKit.X] at h1 h2; omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' Hh.hint.noWrap hnwS
        (Hh.hint.seg _ List.mem_cons_self) hp hS
  · exact h
  · exact out_hint Hh _ hi (by rw [hpe]; exact h)
  · have hm := Hh.hint.mapped _ hi
    rw [hpe] at hm
    exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h

/-- **The hint again**: from `obs`, the hint re-opened at `pD`, the machine as at `obs`. -/
theorem obs_pD (hp : On ρ k c) (H : OPre c 12 (fs value dst))
    (ht : c.fp + value < maxCells) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (OD (X c value dst) fr) g st) :
    Eventually ρ.tr (AtP k (X c value dst) pD (OD (X c value dst) fr)) st := by
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have HL := lpre H ht
  refine hp.walk hA (obs_cut hp hA.p) wObs ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨gOf [] (obs.envAt k g st.data), ?_⟩, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_obsHint.1)
  have he : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
    hW q fun ⟨_, hq, _⟩ ↦ by cases hq
  exact PutKit.hint_leaf HL H.toHandlerPre (A := obs) (B := pD) (j := 50) (n := 12)
    ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA hg (σ := []) (fun _ _ ↦ rfl)
    ((gOf_none rfl).trans (ObsKit.ogh hg).q) ok_obsHint.1 ok_obsHint.2 hm hpc
    ⟨⟨hg.of_eq (fun _ _ ↦ gOf_none rfl) ObsKit.X_exOk, hm.df.trans hdf,
      PutKit.stepped_keep H.toHFrame hst (PutKit.cut_rsp (rest := []) rfl rfl hA hg)
        (hm.kept_ro hA.wf) he GetKit.so_seg_own fun _ h ↦ h⟩,
      hw.of_eq (gOf_none rfl) (gOf_none rfl) (gOf_none rfl)⟩

/-- **The cell `p`**: from `pD`, `p` below `MAX_CELLS` and the piece's end `vIn` (`PV`); past
it, `ExecError::new` and the error exit 9593 (`OutOfMemory`), the machine after the observe, the
error's first 12 bytes in RAX and EBX; or a stop entry in the call. -/
theorem pD_next (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : OPre c 12 (fs value dst)) (ht : c.fp + value < maxCells) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH pD (OD (X c value dst) fr) g st) :
    Eventually ρ.tr (fun st' ↦
      (c.fp + dst < maxCells ∧ AtP k (X c value dst) vIn (PV c value dst) st') ∨
      (st'.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + dst ∧
        ErrOut c (fw c) kept (so (X c value dst))
          (CellAddress.ErrIn c .rax .rbx FrameAddress.outOfMemoryTag) st'.data) ∨
      ρ.Stp st') st := by
  obtain ⟨⟨hg, -, -⟩, hw⟩ := hA.p
  have HL := lpre H ht
  have ho := ObsKit.ogh hg
  obtain ⟨hfp, -, hd⟩ := nums H
  have hb2 : (pD.envAt k g st.data).base 2 = c.q := by
    rw [ObsKit.base_hint (k := k) (B := pD) (n := 12) rfl]; exact ho.q
  have hdW : WordAt st.data.dmem (c.q + BitVec.ofNat 64 8) 4 dst :=
    WordAt.of_agreeIn (H.fields (8, 4, dst) (by simp [fs])).1 (N := hintBytes) (by decide)
      fun q hq ↦ hint_kept H.toHandlerPre (B := pD) (rest := [(50, 12)]) rfl pD_dirty hA hg hq
  have hpS := pS_eval (env := pD.envAt k g st.data) ho.fp (load_word hb2 hdW)
  have hlt : (SBool.cmp .ult .W64 pS (.lit 268435456)).eval (pD.envAt k g st.data) = _ :=
    CellsKit.cellLt_eval hpS (by omega)
  refine hp.walk hA (On.hintC hg ho.q hp rfl (by decide) _) wPD ⟨trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc⟩ := hl <;>
    simp only [CondsOk, AllOf, hlt, decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- `p < MAX_CELLS`: the piece's end.
    have hσ : ∀ j, PutKit.KeptG j → ([(49, pS)] : List (Nat × Sym)).lookup j = none :=
      PutKit.lookup_none (ks := [49]) rfl (by decide)
    exact .done _ (.inl ⟨hcd, _, PutKit.frame_leaf HL (A := pD) (B := vIn)
      (restA := [(50, 12)]) rfl rfl hA (P' := PV c value dst) (fun h ↦ h.1) GetKit.so_seg_own
      (σ := [(49, pS)]) (lim := []) (p := 2) ok_pDIn.1 ok_pDIn.2 (fun q hq ↦ by cases hq)
      (hg.over ObsKit.X_exOk hσ) hm hpc (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq)
      fun h ↦ ⟨⟨h, hw.of_eq (gOf_none rfl) (gOf_none rfl) (gOf_none rfl)⟩, hpS⟩⟩)
  · -- `p ≥ MAX_CELLS`: `ExecError::new`, then the error exit 9593.
    have hge : maxCells ≤ c.fp + dst := by simpa [maxCells] using hcd
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_pDErr
    refine (ObsKit.err_leaf hp.ok hp.full hp.hin (X := X c value dst) (fr := fr) (B := afterErr2)
      (restA := [(50, 12)]) (tag := 6) hE H.toPieceCore HL.frIn rfl rfl rfl hA
      (hint_mapped H rfl hg) hA.p.1 GetKit.so_seg_own hm hpc rfl hok hlim limErr_ok hcov hrsp
      hrdi hrcx hrsi ho.prog htag (by decide) (by decide) rfl rfl rfl).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine hp.walk h2 (obs_cut hp h2.p) wAfterErr2 ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm3, -, hpc3⟩ := hl
        obtain ⟨hB, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr2) (E := exitErr)
          H.toHFrame h2 hm3 hpc3 ok_err2Exit.1 ok_err2Exit.2 rfl rfl rfl rfl rfl dirty_ok
        have hR := errIn_of (ra := .rax) (rb := .rbx) hB
          (by rw [PutKit.regions_rs (k := k) (B := exitErr) (rest := []) rfl]
              exact congrArg (fun x ↦ some (x, 2808)) hB.p.1)
          (by decide) (by decide) rfl rfl
        exact .done _ (.inr (.inl ⟨hpc3, hge,
          { hEo with err := ErrBodyS.res (c := c) hEo.err fun _ h ↦ ⟨h, hR⟩ }⟩))
      · obtain ⟨-, hc, -⟩ := hl
        have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
            _ = false := hc.1
        rw [niche_ne h2.p.2.2.1] at h0
        exact absurd h0 (by decide)
    · exact .done _ (.inr (.inr h2))

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse
