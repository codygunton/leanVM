module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.PairOut12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair12

/-!
# `Closure12`: a pair of rows, from its start to the next one's or past the pairs
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)

public section

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t p : Nat}

/-- **A pair of rows**, to the next pair, or past the pairs. -/
theorem s159 (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c159 (P159 x A I t p) g st) : Eventually tr (fun st' ↦
      (p + 1 < chunkLen x.n t / 2 ∧ AtC k x c159 (P159 x A I t (p + 1)) st') ∨ (p + 1 = chunkLen x.n t / 2 ∧ AtC k x c705 (P705 x A I t) st')) st := by
  refine Eventually.bindR (enter hp h hl hA) fun st0 ⟨_, hA0⟩ ↦ ?_
  obtain ⟨g0, hA0, hE0, hE1⟩ := names h hA0
  have hQ := hA0.p
  have hO := hQ.objs h
  have hn := h.nums hQ.t2
  have hpp := hQ.hp
  refine Eventually.bindR (pairRun (d0 := st0.data.dmem) hp h hl hO (withP hA0 ⟨hQ.keep, fun _ _ ↦ rfl, look_nil, .refl _ _⟩)) fun st1 ⟨g1, hA1⟩ ↦ ?_
  have hP := hA1.p
  have l : ∀ j, j < 200 → g1 j = g0 j := hP.low
  obtain ⟨ha, hb, hrows⟩ := pair_end h hQ rfl hE0 hE1 hA1
  have hB : Base x A I g1 st1.data := ⟨hP.keep, (hO.of_eq hP.low).cs, (hO.of_eq hP.low).tag⟩
  have hR1 := h.regsP (by decide) (hO.of_eq hP.low) (B := c697) (by decide +kernel)
  have vv : ∀ {j : Nat} {v : BitVec 64}, g1 j = v → (Sym.var j).eval (c697.envAt k g1 st1.data) = v := fun h ↦ h
  have ev := pair_cond (E := c697.envAt k g1 st1.data) (R := x.E.rowsP) (t := t) (p := p) (m := chunkLen x.n t / 2)
    (vv ((l 54 (by decide)).trans hQ.g54)) (vv ((l 66 (by decide)).trans hQ.g66)) (vv ((l 63 (by decide)).trans hQ.g63)) (by omega) hpp
  refine At2.walkR hl hp hA1 (hR1.cutIn h.toGood hA1.fixed) w697 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st2 ⟨hm, hc, hpc⟩
    have hne : p + 1 ≠ chunkLen x.n t / 2 := by simpa using ev.symm.trans hc.1
    have hlt : p + 1 < chunkLen x.n t / 2 := by omega
    refine .done _ (.inl ⟨hlt, _, h.edgeS (B := c159) hA1 hB hR1 hm hpc k697_159 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := (l 62 (by decide)).trans hQ.g62, g57 := (l 57 (by decide)).trans hQ.g57, g56 := (l 56 (by decide)).trans hQ.g56
      g58 := (l 58 (by decide)).trans hQ.g58, g59 := (l 59 (by decide)).trans hQ.g59, g60 := (l 60 (by decide)).trans hQ.g60
      t1 := hQ.t1, t2 := hQ.t2, g54 := (l 54 (by decide)).trans hQ.g54, g61 := (l 61 (by decide)).trans hQ.g61, g64 := (l 64 (by decide)).trans hQ.g64
      hp := hlt
      accR := fun i hi ↦ by have := ha i hi; interval_cases i <;> exact this
      accS := fun i hi ↦ by have := hb i hi; interval_cases i <;> exact this
      rows := by rw [show rowChunk * t + 2 * (p + 1) = 1024 * t + 2 * p + 2 by unfold rowChunk; omega]; exact hN _ hrows
      g63 := (l 63 (by decide)).trans hQ.g63
      g65 := (nv_add (vv ((l 65 (by decide)).trans hQ.g65)) (nv_lit 2)).trans (num_eq (by omega))
      g66 := (nv_add (vv ((l 66 (by decide)).trans hQ.g66)) (nv_lit 48)).trans (num_eq (by omega)) }
  · rintro st2 ⟨hm, hc, hpc⟩
    have heq : p + 1 = chunkLen x.n t / 2 := by simpa using ev.symm.trans hc.1
    have ea : accAt x (t + 1) = pairAt x t (p + 1) := by rw [accAt_succ hQ.t1, heq]
    refine .done _ (.inr ⟨heq, _, h.edgeS (B := c705) hA1 hB hR1 hm hpc k697_705 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := (l 62 (by decide)).trans hQ.g62, g57 := (l 57 (by decide)).trans hQ.g57, g56 := (l 56 (by decide)).trans hQ.g56
      g58 := (l 58 (by decide)).trans hQ.g58, g59 := (l 59 (by decide)).trans hQ.g59, g60 := (l 60 (by decide)).trans hQ.g60
      t1 := hQ.t1, t2 := hQ.t2, g54 := (l 54 (by decide)).trans hQ.g54, g61 := (l 61 (by decide)).trans hQ.g61, g64 := (l 64 (by decide)).trans hQ.g64
      accR := fun i hi h0 ↦ by rw [ea]; have := ha i hi; interval_cases i <;> exact this
      accS := fun i hi ↦ by rw [ea]; have := hb i hi; interval_cases i <;> exact this
      rows := by rw [show rowChunk * t + 2 * (chunkLen x.n t / 2) = 1024 * t + 2 * p + 2 by unfold rowChunk; omega]; exact hN _ hrows }

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
