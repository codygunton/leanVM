module

public import ProverX64V3Clmul.Ntt.Transform.ValDpEnd
public import ProverX64V3Clmul.Ntt.Transform.ValTpOut
public import ProverX64V3Clmul.Ntt.Transform.ValHoLin

/-!
# The deep pass, fusing rows: its tasks hand the sink the codeword's rows

When the plan fuses rows the deep pass defers: task `i` reads its rows from the window, runs the deep layers in the
worker's scratch, and hands the result to the sink. The window then holds `Call.final`, the codeword before its
layers from `deep_start` on (`beforeDeepAt`).

- `Call.dp_rowsF`: the rows task `i` hands over (`deepRows` of the window) are the codeword's (`blockRows`), from the
  model's equations (`beforeDeepAt_eq`, `codewordAt_eq`, `layers_add`) and the layers reading only the window
  (`layers_congr_win`).
- `Call.dpEff_hoEff`: so a deep claim's effect is the effect `SinkAdmissible` states for the blocks of `2^kL` rows
  (`Call.hoEff`), on memory whose window holds `Call.final` and whose heap is off the window.
- `Call.dp_ready_of_claimReady`: the deep job's readiness (`deepReady`) from `SinkAdmissible`'s (`claimReady`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.Equiv

@[expose] public section

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- Task `i`'s first row in the domain is the window's block `i`'s. -/
theorem Call.dp_first {i : Nat} (hd : 2 ^ c.dpLt ∣ c.a.firstRow) :
    (c.a.firstRow / 2 ^ c.dpLt + i) * 2 ^ c.dpLt = c.a.firstRow + i * 2 ^ c.dpLt := by
  rw [Nat.add_mul, Nat.div_mul_cancel hd]

/-- **The deep layers of a window holding `Call.final` are the codeword's rows**, fusing rows. -/
theorem Call.dp_layersF (h : Pre c) (hfr : c.plan.fusesRows = true) {d : DataMem} (hw : c.WinAt c.final d)
    {r l : Nat} (hr : r < c.a.windowRows) (hl : l < c.a.numNtts) :
    layers (AdditiveNtt.standard c.plan.logD).twiddle c.plan.logD c.plan.deepStart (c.plan.logD - c.plan.deepStart)
        (winBuf d c.a.w c.a.numNtts c.a.firstRow) (c.a.firstRow + r) l =
      codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l := by
  obtain ⟨hN, hdf, hdw, hin⟩ := h.dp_rows
  have hds : c.plan.deepStart ≤ c.a.N := h.dp_deepStart_le
  have hsd : c.a.start ≤ c.plan.deepStart := Plan.start_le_deepStart _ _ _ _
  have hls := c.dp_logSub_le
  have eN : c.plan.logD = c.a.N := rfl
  rw [eN] at hN hin hls ⊢
  -- the window's rows are the layers `start, …, deep_start - 1` of the lanes' replicas
  have hwin : ∀ q, InWin c.a.firstRow c.a.windowRows q →
      winBuf d c.a.w c.a.numNtts c.a.firstRow q l =
        layers (AdditiveNtt.standard c.a.N).twiddle c.a.N c.a.start (c.plan.deepStart - c.a.start)
          (fun q l ↦ (c.a.lane l).getD (q % 2 ^ (c.a.N - c.a.start)) 0) q l := by
    rintro q ⟨h1, h2⟩
    obtain ⟨r', rfl⟩ : ∃ r', q = c.a.firstRow + r' := ⟨q - c.a.firstRow, by omega⟩
    rw [hw.winEq r' (by omega) l hl]
    unfold Call.final
    rw [ite_eq_left hfr]
    exact beforeDeepAt_eq c.a.N c.a.start c.plan.deepStart hsd hds hN c.a.lane _ l (by omega)
  rw [layers_congr_win _ (m := c.dpLt) hdf hdw hls (count := c.a.N - c.plan.deepStart) (by omega) _ _ l hwin
      (c.a.firstRow + r)
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hr _⟩,
    codewordAt_eq c.a.N c.a.start (hsd.trans hds) hN c.a.lane (c.a.firstRow + r) l (by omega),
    show c.a.N - c.a.start = (c.plan.deepStart - c.a.start) + (c.a.N - c.plan.deepStart) by omega, layers_add,
    show c.a.start + (c.plan.deepStart - c.a.start) = c.plan.deepStart by omega]

/-- **The rows a deferred task hands the sink are the codeword's**, on memory whose window holds `Call.final`. -/
theorem Call.dp_rowsF (h : Pre c) (hfr : c.plan.fusesRows = true) {d : DataMem} (hw : c.WinAt c.final d) {i : Nat}
    (hi : i < c.dpN) :
    deepRows c.plan c.dpLt (c.a.firstRow / 2 ^ c.dpLt + i) (winBuf d c.a.w c.a.numNtts c.a.firstRow) =
      blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL) := by
  rw [c.kL_fuses hfr]
  unfold deepRows blockRows
  refine List.map_congr_left fun x hx ↦ ?_
  have hx' : x < 2 ^ c.dpLt * c.a.numNtts := List.mem_range.mp hx
  have hn : 0 < c.a.numNtts := h.dp_numNtts_pos
  have hq : x / c.a.numNtts < 2 ^ c.dpLt := (Nat.div_lt_iff_lt_mul hn).mpr hx'
  have hb : (i + 1) * 2 ^ c.dpLt ≤ c.a.windowRows := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hi
  rw [Nat.succ_mul] at hb
  have e : (c.a.firstRow / 2 ^ c.dpLt + i) * 2 ^ c.dpLt + x / c.a.numNtts =
      c.a.firstRow + (i * 2 ^ c.dpLt + x / c.a.numNtts) := by
    rw [c.dp_first h.dp_rows.2.1, Nat.add_assoc]
  have hlay := c.dp_layersF h hfr hw (r := i * 2 ^ c.dpLt + x / c.a.numNtts) (by omega) (Nat.mod_lt x hn)
  rw [← e] at hlay
  refine hlay.trans ?_
  rw [e, Nat.add_assoc]

end

section
variable [Host] {c : Call}

/-- **A deep claim's effect, fusing rows, is the blocks' effects on the codeword's rows** (`Call.hoEff`), on memory
whose window holds `Call.final` and whose heap is off the window. -/
theorem Call.dpEff_hoEff (h : Pre c) (hfr : c.plan.fusesRows = true) (hcomp : c.j.Composes c.J c.H)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) {cl : Claim} (hcl : cl.stop ≤ c.dpN) {d : DataMem}
    (hw : c.WinAt c.final d) (hh : ∀ p, c.dpWin p → ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H d p) :
    c.dpEff cl d = c.hoEff cl d := by
  have hdf := h.dp_rows.2.1
  have e : deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w (c.dpSink.map (·.2)) c.plan.fusesRows =
      fun i d ↦ c.j.eff (c.a.firstRow + i * 2 ^ c.kL)
        (deepRows c.plan c.dpLt (c.a.firstRow / 2 ^ c.dpLt + i) (winBuf d c.a.w c.a.numNtts c.a.firstRow)) d := by
    funext i d
    rw [c.dpSink_of_fuses hfr, hfr, c.kL_fuses hfr, ← c.dp_first hdf]
    rfl
  show loopEff _ cl d = claimEff _ cl d
  rw [e]
  unfold loopEff claimEff TransformArgs.blockEff
  refine sinkFold_eq hcomp (Win := c.dpWin) (fun p hp ↦ h.win_off_J hp) hWF
    (fun i ↦ c.a.firstRow + i * 2 ^ c.kL) _ _ d _ (fun i hi d' hd' ↦ ?_) d (fun _ _ ↦ rfl) hh
  have hi' : i < c.dpN := by have := List.mem_range'_1.mp hi; omega
  exact c.dp_rowsF h hfr (hw.congr hd') hi'

end

section
variable [Kraken.Labels] {c : Call}

/-- **The deep job's readiness from `SinkAdmissible`'s**, fusing rows, on memory whose window holds `Call.final`. -/
theorem Call.dp_ready_of_claimReady (h : Pre c) (hfr : c.plan.fusesRows = true) {cl : Claim} (hcl : cl.stop ≤ c.dpN)
    {d : DataMem} (hw : c.WinAt c.final d) (hr : c.a.claimReady c.j c.kL cl d) (ev tb : BitVec 64) :
    (c.dpArgs ev tb).ready cl d := by
  intro j' hj' i h1 h2
  have hj : j' = c.j := by
    have e : (c.dpArgs ev tb).sink.map (·.2) = some c.j := by
      show c.dpSink.map (·.2) = _
      rw [c.dpSink_of_fuses hfr]
      rfl
    rw [e] at hj'
    exact (Option.some_inj.mp (Option.mem_def.mp hj')).symm
  subst hj
  obtain ⟨n1, n2, n3⟩ := hr i h1 h2
  rw [← c.dp_rowsF h hfr hw (Nat.lt_of_lt_of_le h2 hcl)] at n3
  rw [c.kL_fuses hfr, ← c.dp_first h.dp_rows.2.1] at n1 n2 n3
  exact ⟨n1, n2, n3⟩

end

#guard_axioms Call.dpEff_hoEff
#guard_axioms Call.dp_ready_of_claimReady

end

end ProverX64V3Clmul.Ntt.Transform
