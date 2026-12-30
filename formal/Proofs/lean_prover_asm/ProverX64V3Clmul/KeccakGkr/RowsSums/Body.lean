module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Kit
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc

/-!
# `rows_and_sums`' claim closures: the code of a pair of rows

- `PB`: at a cut inside the code: the ghosts below `200` are as at its start, the others have the terms of the cut's table;
- `stageG`: from one of its cuts to the next.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)

@[expose] public section

variable [Kraken.Labels]

/-- **At a cut of the code of `n` rows** that started with the memory `d0` and the ghosts `g0`, its other ghosts' terms `e`, the rows written from the
ghost `rv` on. -/
structure PB (x : Cx) (el : Nat → F192) (rv n : Nat) (d0 : DataMem) (g0 : Nat → BitVec 64) (e : Tab) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  keep : Keep x d
  low : ∀ j < 200, g j = g0 j
  tab : ∀ j l, look e j = some l → g j = den (limbN el) l
  ch : SameOutside d0 d.dmem fun a ↦ scratch x.m0 x.S a ∨ InRange (g0 26) 104 a ∨ InRange (g0 rv) (96 * n) a

end

public section

theorem limbN_at (el : Nat → F192) {q k : Nat} (hk : k < 3) : limbN el (3 * q + k) = limb (el q) k := by
  unfold limbN
  rw [show (3 * q + k) / 3 = q by omega, show (3 * q + k) % 3 = k by omega]

theorem den_v (b : Nat → BitVec 64) (i : Nat) (l : List Term) : den b ((0, .v i) :: l) = b i ^^^ den b l := by
  rw [den_cons]
  simp [opV, Atom.val]

variable [Host] {x : Cx} {k n rv : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {d0 : DataMem} {g0 : Nat → BitVec 64}

/-- The writes `lim` are in the frame, the slot or the rows from the ghost `rv` on. -/
@[expose] def limR (rv n : Nat) (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ decide (q.1 = 0) || decide (A.rs[q.1]? = some (26, 104)) || decide (A.rs[q.1]? = some (rv, 96 * n))

/-- **From one cut of the code to the next.** -/
theorem stageG {code : List Directive} {cuts : List Nat} {D : Nat → List Term} {el : Nat → F192} (hp : Placed code k) (h : Good x) (hl : Lift tr x.Rd x.Wr)
    (hD : ∀ i, den (limbN el) (D i) = limbN el i) {A' B : Cut2} (hRA : ∀ g, (∀ j < 200, g j = g0 j) → Regs x A' g)
    (hRB : ∀ g, (∀ j < 200, g j = g0 j) → Regs x B g) {S : SState} {nm : List (Nat × List Nat)} {gs : List Nat} {p : Nat}
    {lim lf : List (Nat × Nat × Nat)} {eA eB : Tab} (hw : run code (jumpTable code) cuts A'.i A'.S = some [⟨[], S, .at B.i⟩])
    (hs : stageOk D nm gs A' B p S lim lf eA eB = true) (hli' : limC x.fsz A' lim lf = true) (hlr : limR rv n A' lim = true)
    (hrv : rv < 200 := by decide) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 x.fsz x.Out noH A' (PB x el rv n d0 g0 eA) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 x.fsz x.Out noH B (PB x el rv n d0 g0 eB) g' st') st := by
  have hP := hA.p
  have hR := hRA g hP.low
  refine At2.walkR hl hp hA (hR.cutIn h hA.fixed) hw ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  unfold stageOk at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  obtain ⟨hK, hS⟩ := leafX h hA hR hm (edgeC_low h2).1 hli'
  have hlow : ∀ j < 200, gOf (mkσ B S) (A'.envAt k g st.data) j = g j := fun j hj ↦ by
    have : sv (mkσ B S) j = .var j := by
      unfold sv
      have : (mkσ B S).lookup j = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        have := h1 p hp
        have hne : j ≠ p.1 := by omega
        simpa using hne
      rw [this]; rfl
    unfold gOf
    rw [this]; rfl
  have hlow' : ∀ j < 200, gOf (mkσ B S) (A'.envAt k g st.data) j = g0 j := fun j hj ↦ (hlow j hj).trans (hP.low j hj)
  refine .done _ ⟨_, edgeX h hA hR hm hpc h2 hli' (hRB _ hlow') (fun q hq ↦ by cases hq) ⟨hK hP.keep, hlow', fun j l hj ↦ ?_, ?_⟩⟩
  · by_cases hc : 100 ≤ j ∧ j < 172
    · refine (hlow j (by omega)).trans (hP.tab j l ?_)
      unfold look at hj ⊢
      rw [ite_eq_left hc] at hj ⊢
      exact hj
    · unfold look at hj
      rw [ite_eq_right hc] at hj
      exact stepTab_sound (env := A'.envAt k g st.data) hD hP.tab h3 j l hj
  · refine (hP.ch.trans hS).mono fun a ha ↦ ?_
    rcases ha with ha | ha | ⟨q, hq, hq0, v, m, hv, ha⟩
    · exact ha
    · exact .inl ha
    · have := List.all_eq_true.mp hlr q hq
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with (h | h) | h
      · omega
      · rw [hv] at h; cases h
        rw [← hP.low 26 (by decide)]
        exact .inr (.inl ha)
      · rw [hv] at h; cases h
        rw [← hP.low rv (by omega)]
        exact .inr (.inr ha)

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
