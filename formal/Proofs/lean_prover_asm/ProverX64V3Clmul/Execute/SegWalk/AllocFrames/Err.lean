module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.AllocFrames.Walks
public import ProverX64V3Clmul.Execute.SegWalk.AllocFrames.Arith
public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Err

/-!
# `walk::<Segment>`'s `AllocFrames` handler (x86-64): the entry and its error exit

The handler runs as an `ObsKit` piece over its own context `c` (`X`): the cell `t = fp + end`, the
hint's fields `ptr`, `size`, `end`, `tail`, `start_inverse`'s lane (ghosts 60 to 64), the frame
ranges it writes before 4242 `24(%rsp)`, `32(%rsp)`'s 16 bytes, `48(%rsp)` (`fr`). Its errors call
`ExecError::new` with the result at `192(%rsp)` (`ObsKit.err_leaf`) and leave by a leaf that
writes nothing (`ObsKit.err_exit`), the frame written only in `fwRs`.

- `oPre`, `entryShape`, `entry_at`: the entry (760) at the cut `entry`;
- `fwRs_fw`: `fwRs` is what the handlers write (`AllocKit.fw`); `AllocArm.errOut_lift` lifts
  `ObsKit.err_exit`'s end;
- `err1_at`: `fp + end ≥ MAX_CELLS`, `OutOfMemory` from the entry to 9660.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP gE regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.AllocKit (Pre FramesAt fw kept ErrRes framesExits)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (K)

@[expose] public section

/-- The hint's fields with `start_inverse` an element of `K`. -/
abbrev fsK (ptr size stop : Nat) (si : K) (tail : Nat) : List (Nat × Nat × Nat) :=
  fs ptr size stop tail si.lane.toNat

/-- **The handler's piece**: its context, the cell `fp + end`, the hint's fields. -/
abbrev X (c : HCtx) (ptr size stop : Nat) (si : K) (tail : Nat) : PCtx :=
  ObsKit.X c (c.fp + stop) (fsK ptr size stop si tail)

/-- The frame ranges the handler writes before 4242 as a piece: `tail` at `24(%rsp)`, the word at
`32(%rsp)`, `ptr` at `48(%rsp)`. -/
def fr : List (Nat × Nat) := [(24, 4), (32, 16), (48, 4)]

/-- The frame ranges an error exit's cut may hold dirty: `fr`, the error at `192`, the fault at
`528`. -/
def fwRs : List (Nat × Nat) := [(24, 4), (32, 16), (48, 4), (192, 104), (528, 104)]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size stop nf tail : Nat} {si : K}

omit [Host] in
theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide

/-- **The handler's precondition as `ObsKit`'s**, the hint's five fields in its first 32 bytes. -/
theorem oPre (H : Pre c nf) (hh : FramesAt c.m0.dmem c.q ptr size stop si tail) :
    ObsKit.OPre c 32 (fsK ptr size stop si tail) :=
  { H.toHandlerPre with
    locals2 := H.locals2
    fields := fun f hf ↦ by
      simp only [fsK, fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hh.1, by simp, by simp⟩
      · exact ⟨hh.2.1, by simp, by simp⟩
      · exact ⟨hh.2.2.1, by simp, by simp⟩
      · exact ⟨hh.2.2.2.1, by simp, by simp⟩
      · exact ⟨hh.2.2.2.2, by simp, by simp⟩
    nLe := by decide }

omit [Host] in
/-- The entry cut has `ObsKit`'s shape, `32(%rsp)` 16-aligned. -/
theorem entryShape : ObsKit.EntryShape entry 32 (fsK ptr size stop si tail) [40] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The handler's entry is at the cut `entry`.** -/
theorem entry_at (H : Pre c nf) (hh : FramesAt c.m0.dmem c.q ptr size stop si tail) :
    At2 k c.m0 8 (Out c) NoH entry (ObsKit.PE c (c.fp + stop) (fsK ptr size stop si tail) fr)
      (gE (X c ptr size stop si tail)) ⟨c.m0, Host.addrOf (k + 760)⟩ :=
  ObsKit.entry_at (oPre H hh) (by decide) entryShape

/-- The entry's environment. -/
abbrev E0 (k : Nat) (c : HCtx) (ptr size stop : Nat) (si : K) (tail : Nat) : Env :=
  entry.envAt k (gE (X c ptr size stop si tail)) c.m0

/-! ## The error exits -/

omit [Host] in
/-- The exits' dirty ranges are `fwRs`'s. -/
theorem exit_dirty : ObsKit.DirtyIn exit9660.dirty fwRs = true ∧
    ObsKit.DirtyIn exit10190.dirty fwRs = true ∧ ObsKit.DirtyIn exit9580.dirty fwRs = true ∧
    ObsKit.DirtyIn obs.dirty fwRs = true := by decide

/-- **`fwRs` is what the handlers write** (`AllocKit.fw`). -/
theorem fwRs_fw (H : HFrame c) {p : BitVec 64} (h : PutEach.frameW c fwRs p) : fw c p := by
  rcases h with h | ⟨q, hq, h⟩
  · exact .inl (.inl h)
  have hin : ∀ a n, 24 ≤ a → a + n ≤ 52 → 0 < n → InRange (c.R + BitVec.ofNat 64 a) n p →
      fw c p := fun a n h1 h2 h3 h ↦ by
    refine .inl (.inr (.inl ?_))
    rw [AllocDyn.frame_in H (a := a) (n := n) (by omega) h3] at h
    exact (AllocDyn.frame_in H (a := 24) (n := 28) (by decide) (by decide)).2 (by omega)
  simp only [fwRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact hin 24 4 le_rfl (by decide) (by decide) h
  · exact hin 32 16 (by decide) (by decide) (by decide) h
  · exact hin 48 4 (by decide) (by decide) (by decide) h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inr (.inl h)

/-! ## `fp + end ≥ MAX_CELLS`: `OutOfMemory` -/

omit [Host] in
theorem framesE_oom (h : ¬ c.fp + stop < maxCells) :
    AllocKit.framesE c.s c.fp nf ptr size stop si tail = .error .outOfMemory := by
  simp only [AllocKit.framesE, AllocKit.cellThen, h, ↓reduceIte]

omit [Host] in
theorem framesE_notInK (hlt : c.fp + stop < maxCells)
    (hnk : ¬ ((AllocKit.obsW c.s (c.fp + stop)).c1 = 0 ∧ (AllocKit.obsW c.s (c.fp + stop)).c2 = 0)) :
    AllocKit.framesE c.s c.fp nf ptr size stop si tail =
      .error (.notInK (AllocKit.obsW c.s (c.fp + stop))) := by
  unfold AllocKit.framesE AllocKit.cellThen
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have e : ProverAsm.Model.Execute.inK (AllocKit.obsW c.s (c.fp + stop)) =
      .error (.notInK (AllocKit.obsW c.s (c.fp + stop))) :=
    ite_eq_right_of_eq_false _ _ (eq_false hnk)
  rw [e]

/-- **`fp + end ≥ MAX_CELLS`**: the call of `ExecError::new` from the entry, then the error exit
9660, or a stop entry in the call. -/
theorem err1_at (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : Pre c nf)
    (hh : FramesAt c.m0.dmem c.q ptr size stop si tail) (hlt : ¬ c.fp + stop < maxCells)
    {st1 : MachineState} (hm : Match (E0 k c ptr size stop si tail) wEntry.S1 st1.data)
    (hpc : Stop.Ok (E0 k c ptr size stop si tail) k st1 (.call execErrorNewLabel 778)) :
    Eventually ρ.tr
      (AllocKit.SpecQ ρ k framesExits c (AllocKit.framesE c.s c.fp nf ptr size stop si tail)) st1 := by
  have hA := entry_at (k := k) H hh
  have hg : Gh (X c ptr size stop si tail) (gE (X c ptr size stop si tail)) := hA.p.1
  have ho := ObsKit.ogh hg
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_entryErr
  refine (ObsKit.err_leaf hp.ok hp.full hp.hin (X := X c ptr size stop si tail) (fr := fr) (B := afterErr1)
    (restA := [(50, 32)]) (tag := 6) hE H.toPieceCore (PutKit.frIn_of H.toHFrame fr_ok) rfl rfl rfl
    hA (fun r b n hb i hi ↦ hA.wf.mapped r b n hb i hi) hA.p rfl hm hpc rfl hok hlim (by decide)
    hcov hrsp hrdi hrcx hrsi ho.prog htag (by decide) (by decide) rfl rfl rfl).bindR
    fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · refine hp.walk h2 (obs_cut hp h2.p) wAfterErr1 ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨hB, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr1) (E := exit9660)
        H.toHFrame h2 hm3 hpc3 ok_err1Exit.1 ok_err1Exit.2 rfl rfl rfl rfl rfl exit_dirty.1
      have h0 : (exit9660.envAt k (gOf [] (afterErr1.envAt k
          (gC [] [] errRes (E0 k c ptr size stop si tail) st2.data) st2.data)) st3.data).regions[0]? =
          some (c.R - 8#64, FrameAddress.frameBytes + 8) := by
        rw [PutKit.regions_rs (k := k) (B := exit9660) (rest := []) rfl]
        exact congrArg (fun x ↦ some (x, 2808)) hB.p.1
      have hR := errIn_of (ra := .rax) (rb := .r12) hB h0 (by decide) (by decide)
        rfl rfl
      exact .done _ (.inr (.inl ⟨9660, by simp [framesExits], hpc3, .outOfMemory, 6, c.s,
        framesE_oom hlt, rfl, AllocArm.errOut_lift (fun _ h ↦ fwRs_fw H.toHFrame h) hEo
          fun _ h ↦ ⟨h, hR⟩⟩))
    · obtain ⟨-, hc, -⟩ := hl
      have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
          (afterErr1.envAt k (gC [] [] errRes (E0 k c ptr size stop si tail) st2.data) st2.data) =
            false := hc.1
      rw [niche_ne h2.p.2.2.1] at h0
      exact absurd h0 (by decide)
  · exact .done _ (.inr (.inr h2))

end

end ProverX64V3Clmul.Execute.SegWalk.AllocFrames
