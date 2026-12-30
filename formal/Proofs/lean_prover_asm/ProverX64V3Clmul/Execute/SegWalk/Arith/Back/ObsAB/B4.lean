module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.B3

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(b)`, the cell's state

From `CB` (7667), `observe(ab)`'s decision on the cell's state: kept, given up on, or an
`Unwritten` event (`GB0`, `GB`); each kept or given-up leaf branches on `a`'s code to the exits.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

/-- **From `GB`**: the event pushed, the exits. -/
theorem from_GB (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hE : EvB r)
    (hA : AtP k r GB (fun g d ↦ QS r ((sA r).slot r.ab).2 g d ∧ XJ r g) g st) :
    Eventually ρ.tr (TX ρ k r) st := by
  obtain ⟨hQS, hX⟩ := hA.p
  have hg := hQS.1
  have hx : Lo32 ((GB.envAt k g st.data).vars 7) r.ab := lo_ab P hA
  have hC2 := code2_eval (env := GB.envAt k g st.data) (r := r) (by rw [envAt_vars]; exact hX)
  have hB : hasB r.s r.aa r.ab = false := by
    have hw := hE.2
    rw [hasB_slot]; revert hw; cases (((sA r).slot r.ab).1.state) <;> simp
  have wr := wr_ev
  have hv : ((Sym.un .trunc .W32 (.var 7)).eval (GB.envAt k g st.data)).toNat = r.ab := by
    rw [trunc32_eval hx, toNat_ofNat_lt (by have := hx.lt; omega)]
  have hg' : r.Gh (gOf [] (GB.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  refine At2.walkE Y.ok hp hA (Y.cut_ev hQS rfl) wGB ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc, hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hC2, and_true] at hc
  · exact .done _ (exitK (AtP.pushEvent (σ := []) (C := XK) P hA hQS GB_ok XK_ok rfl hm hpc
      ok_GB_XK.1 ⟨rfl, rfl, rfl, rfl⟩ wr.2.2.2.2.1 wr.2.2.2.2.2.1 wr.2.2.2.2.2.2.1
      wr.2.2.2.2.2.2.2 hv hx.lt fun M2 ↦ ⟨hg', by rw [obsAB_eq, hE.1]; exact M2, xj_of rfl hX⟩)
      (by rw [hc, hB]; decide))
  · exact .done _ (exitR (AtP.pushEvent (σ := []) (C := XR) P hA hQS GB_ok XR_ok rfl hm hpc
      ok_GB_XR.1 ⟨rfl, rfl, rfl, rfl⟩ wr.2.2.2.2.1 wr.2.2.2.2.2.1 wr.2.2.2.2.2.2.1
      wr.2.2.2.2.2.2.2 hv hx.lt fun M2 ↦ ⟨hg', by rw [obsAB_eq, hE.1]; exact M2, xj_of rfl hX⟩)
      (by rw [hc, hB]))

/-- **From `GB0`**: to the event's slot (`GB`). -/
theorem from_GB0 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hE : EvB r)
    (hA : AtP k r GB0 (fun g d ↦ QE r ((sA r).slot r.ab).2 g d ∧ XJ r g) g st) :
    Eventually ρ.tr (TX ρ k r) st := by
  obtain ⟨hQE, hX⟩ := hA.p
  refine At2.walkE Y.ok hp hA (Y.cut0 hQE.1 rfl) wGB0 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact from_GB Y hp P hE (AtP.toEvent P hA hQE GB0_ok GB_ok rfl hm hpc ok_GB0_GB.1
    wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fun d h ↦ ⟨h, xj_of rfl hX⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
