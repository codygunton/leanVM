module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Walks
public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Path
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Err

/-!
# `walk::<Segment>`'s `AllocArm` handler (x86-64): the entry and the error exits

The handler runs as an `ObsKit` piece over its own context `c` (`X`): the cell `t = fp + sel`, the
hint's fields `ptr` (ghost 60) and `sel` (61), the frame range it writes before 4242 `48(%rsp)`
(`fr`). Its errors call `ExecError::new` with the result at `192(%rsp)` (`ObsKit.err_leaf`) and
leave by a leaf that writes nothing (`ObsKit.err_exit`), the frame written only in `fwRs`.

- `oPre`, `entryShape`, `entry_at`: the entry (384) at the cut `entry`;
- `errOut_lift`: `ObsKit.err_exit`'s end as the handler's (`AllocKit.fw`, `AllocKit.kept`);
- `err1_at`: `fp + sel ≥ MAX_CELLS`, `OutOfMemory` from the entry to 9660;
- `err2_at`: the word read not in `K`, `NotInK` from the observe's cut `obs` (through `inK`, 9780)
  to 10190.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocArm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP gE regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.AllocKit (Pre ArmAt fw kept ErrRes armExits)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The handler's piece**: its context, the cell `fp + sel`, the hint's fields. -/
abbrev X (c : HCtx) (ptr sel : Nat) : PCtx := ObsKit.X c (c.fp + sel) (fs ptr sel)

/-- The frame range the handler writes before 4242 as a piece: `ptr` at `48(%rsp)`. -/
def fr : List (Nat × Nat) := [(48, 4)]

/-- The frame ranges an error exit's cut may hold dirty: `ptr` at `48`, the error at `192`, the
fault at `528`. -/
def fwRs : List (Nat × Nat) := [(48, 4), (192, 104), (528, 104)]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr sel nf : Nat} {sizes : List Nat}

omit [Host] in
theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide

/-- **The handler's precondition as `ObsKit`'s**, the hint's two fields in its first 16 bytes. -/
theorem oPre (H : Pre c nf) (hh : ArmAt c ptr sel sizes) : ObsKit.OPre c 16 (fs ptr sel) :=
  { H.toHandlerPre with
    locals2 := H.locals2
    fields := fun f hf ↦ by
      simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact ⟨hh.1.1, by simp, by simp⟩
      · exact ⟨hh.1.2.1, by simp, by simp⟩
    nLe := by decide }

omit [Host] in
/-- The entry cut has `ObsKit`'s shape. -/
theorem entryShape : ObsKit.EntryShape entry 16 (fs ptr sel) [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The handler's entry is at the cut `entry`.** -/
theorem entry_at (H : Pre c nf) (hh : ArmAt c ptr sel sizes) :
    At2 k c.m0 8 (Out c) NoH entry (ObsKit.PE c (c.fp + sel) (fs ptr sel) fr)
      (gE (X c ptr sel)) ⟨c.m0, Host.addrOf (k + 384)⟩ :=
  ObsKit.entry_at (oPre H hh) (fun _ h ↦ by cases h) entryShape

/-- The entry's environment. -/
abbrev E0 (k : Nat) (c : HCtx) (ptr sel : Nat) : Env :=
  entry.envAt k (gE (X c ptr sel)) c.m0

/-! ## The error exits -/

omit [Host] in
/-- The exits' dirty ranges are `fwRs`'s. -/
theorem exit_dirty : ObsKit.DirtyIn exit9660.dirty fwRs = true ∧
    ObsKit.DirtyIn exit10190.dirty fwRs = true ∧ ObsKit.DirtyIn exit9580.dirty fwRs = true ∧
    ObsKit.DirtyIn exitOob.dirty fwRs = true := by decide

/-- **`fwRs` is what the handlers write** (`AllocKit.fw`). -/
theorem fwRs_fw (H : HFrame c) {p : BitVec 64} (h : PutEach.frameW c fwRs p) : fw c p := by
  rcases h with h | ⟨q, hq, h⟩
  · exact .inl (.inl h)
  simp only [fwRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine .inl (.inr (.inl ?_))
    rw [AllocDyn.frame_in H (a := 48) (n := 4) (by decide) (by decide)] at h
    exact (AllocDyn.frame_in H (a := 24) (n := 28) (by decide) (by decide)).2 (by omega)
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inr (.inl h)

/-- **`ObsKit.err_exit`'s end as the handler's**: the frame written in ranges `rs'` that are the
handler's (`fwRs` here), R15 kept, the error `Res` from the stored one. -/
theorem errOut_lift {fw' : BitVec 64 → Prop} {rs' : List (Nat × Nat)}
    (hfw : ∀ p, PutEach.frameW c rs' p → fw' p)
    {s1 : SegMem GPow} {tag : Nat} {Res : List Region → MachineData → Prop} {m : MachineData}
    (h : ErrOut c (PutEach.frameW c rs') PutEach.kept s1 (ErrStored c tag) m)
    (hres : ∀ eb, ErrStored c tag eb m → Res eb m) : ErrOut c fw' kept s1 Res m where
  rsp := h.rsp
  saved := h.saved
  df := h.df
  keep p hp hn := h.keep p hp fun h' ↦ hn (hfw p h')
  err := (ErrBodyS.res h.err hres : ErrBodyS c s1 Res m)

/-! ## `fp + sel ≥ MAX_CELLS`: `OutOfMemory` -/

omit [Host] in
theorem armE_oom (h : ¬ c.fp + sel < maxCells) :
    AllocKit.armE c.s c.fp nf ptr sel sizes = .error .outOfMemory := by
  simp only [AllocKit.armE, AllocKit.cellThen, h, ↓reduceIte]

omit [Host] in
theorem armE_notInK (hlt : c.fp + sel < maxCells)
    (hnk : ¬ ((AllocKit.obsW c.s (c.fp + sel)).c1 = 0 ∧ (AllocKit.obsW c.s (c.fp + sel)).c2 = 0)) :
    AllocKit.armE c.s c.fp nf ptr sel sizes =
      .error (.notInK (AllocKit.obsW c.s (c.fp + sel))) := by
  unfold AllocKit.armE AllocKit.cellThen
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have e : ProverAsm.Model.Execute.inK (AllocKit.obsW c.s (c.fp + sel)) =
      .error (.notInK (AllocKit.obsW c.s (c.fp + sel))) := ite_eq_right_of_eq_false _ _ (eq_false hnk)
  rw [e]

/-- **`fp + sel ≥ MAX_CELLS`**: the call of `ExecError::new` from the entry, then the error exit
9660, or a stop entry in the call. -/
theorem err1_at (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : Pre c nf)
    (hh : ArmAt c ptr sel sizes) (hlt : ¬ c.fp + sel < maxCells) {st1 : MachineState}
    (hm : Match (E0 k c ptr sel) wEntry.S1 st1.data)
    (hpc : Stop.Ok (E0 k c ptr sel) k st1 (.call execErrorNewLabel 398)) :
    Eventually ρ.tr
      (AllocKit.SpecQ ρ k armExits c (AllocKit.armE c.s c.fp nf ptr sel sizes)) st1 := by
  have hA := entry_at (k := k) H hh
  have hg : Gh (X c ptr sel) (gE (X c ptr sel)) := hA.p.1
  have ho := ObsKit.ogh hg
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_entryErr
  refine (ObsKit.err_leaf hp.ok hp.full hp.hin (X := X c ptr sel) (fr := fr) (B := afterErr1) (restA := [(50, 16)])
    (tag := 6) hE H.toPieceCore (PutKit.frIn_of H.toHFrame fr_ok) rfl rfl rfl hA
    (fun r b n hb i hi ↦ hA.wf.mapped r b n hb i hi) hA.p rfl hm hpc rfl hok hlim (by decide) hcov
    hrsp hrdi hrcx hrsi ho.prog htag (by decide) (by decide) rfl rfl rfl).bindR fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · refine hp.walk h2 (obs_cut hp h2.p) wAfterErr1 ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨hB, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr1) (E := exit9660)
        H.toHFrame h2 hm3 hpc3 ok_err1Exit.1 ok_err1Exit.2 rfl rfl rfl rfl rfl exit_dirty.1
      have h0 : (exit9660.envAt k (gOf [] (afterErr1.envAt k
          (gC [] [] errRes (E0 k c ptr sel) st2.data) st2.data)) st3.data).regions[0]? =
          some (c.R - 8#64, FrameAddress.frameBytes + 8) := by
        rw [PutKit.regions_rs (k := k) (B := exit9660) (rest := []) rfl]
        exact congrArg (fun x ↦ some (x, 2808)) hB.p.1
      have hR := errIn_of (ra := .rax) (rb := .r12) hB h0 (by decide) (by decide)
        rfl rfl
      exact .done _ (.inr (.inl ⟨9660, by simp [armExits], hpc3, .outOfMemory, 6, c.s,
        armE_oom hlt, rfl, errOut_lift (fun _ h ↦ fwRs_fw H.toHFrame h) hEo fun _ h ↦ ⟨h, hR⟩⟩))
    · obtain ⟨-, hc, -⟩ := hl
      have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
          (afterErr1.envAt k (gC [] [] errRes (E0 k c ptr sel) st2.data) st2.data) = false :=
        hc.1
      rw [niche_ne h2.p.2.2.1] at h0
      exact absurd h0 (by decide)
  · exact .done _ (.inr (.inr h2))

/-! ## The word not in `K`: `NotInK` -/

/-- **The word read not in `K`**: from the observe's cut `obs` to `inK` (9780), the call of
`ExecError::new` of `NotInK`, then the error exit 10190, or a stop entry in the call. -/
theorem err2_at (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : Pre c nf)
    (hlt : c.fp + sel < maxCells)
    (hnk : ¬ ((AllocKit.obsW c.s (c.fp + sel)).c1 = 0 ∧ (AllocKit.obsW c.s (c.fp + sel)).c2 = 0))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (GetKit.OD (X c ptr sel) fr) g st) :
    Eventually ρ.tr
      (AllocKit.SpecQ ρ k armExits c (AllocKit.armE c.s c.fp nf ptr sel sizes)) st := by
  have HL : PutKit.LPre (X c ptr sel) fr [] :=
    { toHFrame := H.toHFrame
      ex := ObsKit.X_exOk
      tlt := by simp only [X, ObsKit.X, maxCells] at hlt ⊢; omega
      frIn := PutKit.frIn_of H.toHFrame fr_ok
      osOk := by simp }
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have ho := ObsKit.ogh hg
  have hv : AllocKit.obsW c.s (c.fp + sel) = (GetKit.sl (X c ptr sel)).1.word :=
    congrArg ProverAsm.Model.Execute.Cell.word (GetKit.observe_fst (X := X c ptr sel))
  refine hp.walk hA (obs_cut hp hA.p) wObs ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hg' : Gh (X c ptr sel) (gOf [] (obs.envAt k g st.data)) :=
      hg.over ObsKit.X_exOk (PutKit.lookup_none (ks := []) rfl (by decide))
    obtain ⟨_, hB⟩ : AtP k (X c ptr sel) inK (PF (X c ptr sel) fr (GetKit.so (X c ptr sel))
        fun _ ↦ True) st' :=
      ⟨_, PutKit.frame_leaf HL (A := obs) (B := inK) (restA := []) rfl rfl hA
        (P' := PF (X c ptr sel) fr (GetKit.so (X c ptr sel)) fun _ ↦ True)
        (s' := GetKit.so (X c ptr sel)) (Q := fun _ ↦ True) And.left
        (GetKit.so_seg_own (X := X c ptr sel)) (σ := []) (lim := []) (p := 2) ok_obsInK.1
        ok_obsInK.2 (fun q hq ↦ by cases hq) hg' hm hpc (fresh2_none (by decide))
        (fun q hq ↦ by simp [inK, mkCut] at hq) (fun q hq ↦ by simp [inK, mkCut] at hq) id⟩
    refine hp.walk hB (obs_cut hp hB.p) wInK ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm1, -, hpc1⟩ := hl
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_inKErr
    refine (ObsKit.err_leaf hp.ok hp.full hp.hin (X := X c ptr sel) (fr := fr) (B := afterErr2) (restA := [])
      (tag := 2) hE H.toPieceCore (PutKit.frIn_of H.toHFrame fr_ok) rfl rfl rfl hB
      (AllocDyn.rs_mapped H.toHFrame (B := inK) rfl hB.p.1.base hB.p.1.sa) hB.p
      (GetKit.so_seg_own (X := X c ptr sel)) hm1 hpc1 rfl hok hlim (by decide) hcov hrsp hrdi hrcx
      hrsi (ObsKit.ogh hB.p.1).prog htag (by decide) (by decide) rfl rfl rfl).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine hp.walk h2 (obs_cut hp h2.p) wAfterErr2 ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨-, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr2) (E := exit10190)
        H.toHFrame h2 hm3 hpc3 ok_err2Exit.1 ok_err2Exit.2 rfl rfl rfl rfl rfl exit_dirty.2.1
      exact .done _ (.inr (.inl ⟨10190, by simp [armExits], hpc3, _, 2,
        GetKit.so (X c ptr sel), armE_notInK hlt hnk,
        (Arith.Back.keeps_observe c.s (c.fp + sel)).2,
        errOut_lift (fun _ h ↦ fwRs_fw H.toHFrame h) hEo fun _ h ↦ h⟩))
    · exact .done _ (.inr (.inr h2))
  · -- In `K`: excluded.
    obtain ⟨-, hc, -⟩ := hl
    have h : (!(SBool.cmp .eq .W64 (.bin .or .W64 (.var 26) (.var 25)) (.lit 0)).eval
        (obs.envAt k g st.data)) = false := hc.1
    rw [AllocDyn.inK_eval (env := obs.envAt k g st.data) (a := .var 26) (b := .var 25) hw.2.2
      hw.2.1, ← hv, Bool.not_eq_false', decide_eq_true_eq] at h
    exact absurd h hnk

end

end ProverX64V3Clmul.Execute.SegWalk.AllocArm
