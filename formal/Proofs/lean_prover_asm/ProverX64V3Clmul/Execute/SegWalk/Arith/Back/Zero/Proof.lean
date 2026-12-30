module

public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero.Walks
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s zero error: `ZeroSpec`

From the zero's error path (10497) under `ZeroPre` (`Mid` at the machine `m` after `get(k)`):
`ErrCall.err_spec` from `Mid`'s step, the program and the pc kept in the frame (`fw_num`), the
path's dirty bytes `fw`'s (`dirty_fw`), the walk's tag `4` at `528(%rsp)`: the error exit (9807)
with `OpErrOut`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (sub8_add)
open ProverX64V3Clmul.Execute.SegWalk.ErrCall (DirtyN)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx}

/-- **A dirty byte of the zero's path is `fw`'s**: the return slot, `48(%rsp)`, the tag, the error,
the fault's tag. -/
theorem dirty_fw (H : OpPre c) {p : BitVec 64} (hp : DirtyN 4 c.R p) : fw c p := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have hfr : ∀ {o n : Nat}, 0 < n → o + n ≤ 2800 → c.R.toNat + o ≤ p.toNat →
      p.toNat < c.R.toNat + o + n → InRange (c.R + BitVec.ofNat 64 o) n p := fun hn hon a b ↦ by
    obtain ⟨hnw, he, -⟩ := frame_range H.toHFrame hn hon
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]
    omega
  simp only [ErrCall.dirtyE, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2
  · left
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
    omega
  · exact .inr ⟨(48, 8), by simp, hfr (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(112, 1), by simp, hfr (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(192, errBytes), by simp, hfr (by decide) (by decide) (by omega)
      (by simp only [errBytes]; omega)⟩
  · exact .inr ⟨(528, 4), by simp, hfr (by decide) (by decide) (by omega) (by omega)⟩

/-- A frame byte of `fw` as a number: from `R - 8` to `R + 2080`, and in one of its ranges. -/
theorem fw_num (H : OpPre c) {p : BitVec 64} (hp : fw c p) :
    (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) ∨
      ∃ q ∈ [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32), (192, errBytes), (472, 8),
        (528, 4), (rowsOff 0, 64), (2048, 32)],
        c.R.toNat + q.1 ≤ p.toNat ∧ p.toNat < c.R.toNat + q.1 + q.2 := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  rcases hp with hw | ⟨q, hq, hw⟩
  · left
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hw
    omega
  · right
    refine ⟨q, hq, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact frame_in H.toHFrame (by decide) (by decide) hw

/-- **The zero's error**, `ExecError::new`'s contract given: `ErrCall`'s path from 10497, the
walk storing the tag `4` at `528(%rsp)`. -/
theorem zero_spec (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hp : Placed code k) (hE : ExecErrorNewE ρ c.rt c.S) :
    ZeroSpec ρ k c := by
  intro ac s m H hAF hsr hroom hZ
  have M := hZ.toMid
  obtain ⟨σ1, h1, tb1, hs0, hra, hOn, hFr, hlk, hro⟩ := M.step
  -- The words the path reads: the program (`88(%rsp)`), the pc (`12`), kept since the entry.
  have kw : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 → (o + n ≤ 24 ∨ (80 ≤ o ∧ o + n ≤ 96)) →
      WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
    fun {o n v} hn hon hsep hw ↦ hw.of_agree fun i hi ↦ by
      obtain ⟨hnw, he, hin⟩ := frame_range H.toHFrame hn hon
      have hpi := inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi
      refine M.keep _ (hin _ hpi) fun hw ↦ ?_
      have hpn := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hpi
      rw [he] at hpn
      rcases fw_num H hw with h | ⟨q, hq, h⟩
      · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [errBytes, show rowsOff 0 = 1152 from rfl] at h <;> omega
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := Zero.ok_ZErr
  refine ErrCall.err_spec (i := 10497) (ret := 10505) (x := 9807) (o := 528)
    (t := faultTag .backSolveThroughZero) hR hF hp hE H (by decide) (fun _ ↦ dirty_fw H) M.toOpEnd hs0 hra
    hOn hFr hlk hro (hI.of_segStep H.toPieceCore hs0 hsr hroom) M.entry M.own (kw (o := 88) (by decide) (by decide) (by decide) hAF.2.2)
    (kw (o := 12) (by decide) (by decide) (by decide) H.opLocals.pc32) (by decide) (by decide)
    (by decide) (by decide) Zero.wZ ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩
    (fun env d hreg _ _ hm ↦ ?_) (.inr ⟨_, _, _, Zero.wZE, Zero.ok_ZExit⟩) fun _ ↦ trivial
  -- The tag `4`, stored by the walk at `528(%rsp)`.
  have hbw := hm.bytesAt_write (r := 0) (o := 536) (n := 4) (v := .lit 4)
    (b := c.R - 8#64) (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide)
    Zero.ok_ZErr_tag
  show WordAt d.dmem (c.R + BitVec.ofNat 64 528) 4 4
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  rw [show c.R + BitVec.ofNat 64 528 = c.R - 8#64 + BitVec.ofNat 64 536 from
    (sub8_add _ 536 (by decide)).symm, hbw i (by simpa using hi)]
  interval_cases i <;> rfl

end

#guard_axioms zero_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
