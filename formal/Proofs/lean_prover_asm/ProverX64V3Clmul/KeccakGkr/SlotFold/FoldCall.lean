module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldFirst
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldExec

/-!
# `slot_sumcheck`'s `fold`: a cut's known words, the runtime's calls

- `At2.refine`: a cut with more known words, which memory holds (the walks branch on them as
  literals).
- `lit_word`: a word a cut knows as a ghost, as the ghost's literal value.
- `base_mapped0`: the base regions are data memory at the entry, none born.
- `rtEff`: a runtime call from a cut over the base regions as a callee's effect (`CallEff`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre Area)

set_option Elab.async false

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut with other known words**, which memory holds. -/
theorem At2.refine (hA : At2 k m0 fsz Out H A P g st) {ws : List Write}
    (hw : ∀ w ∈ ws, w ∈ A.words ∨ ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with words := ws } P g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, { hA.m with known := fun w hw' i hi ↦ ?_ }, hA.kept, hA.frame,
    hA.outer, hA.born, hA.p⟩
  rcases hw w hw' with h | h
  · exact hA.m.known w h i hi
  · exact h i hi

/-- **A word a cut knows as ghost `j`**, as the ghost's value `v`, a literal. -/
theorem lit_word (hA : At2 k m0 fsz Out H A P g st) {r o j v : Nat}
    (hmem : (⟨r, o, 8, .var j⟩ : Write) ∈ A.words) (hg : g j = BitVec.ofNat 64 v) :
    ∀ i < 8, st.data.dmem.get? ((A.envAt k g st.data).base r + BitVec.ofNat 64 (o + i)) =
      some (Sym.byteOf ((Sym.lit v).eval (A.envAt k g st.data)) i) := fun i hi ↦ by
  have := hA.m.known _ hmem i hi
  rw [show (Sym.var j).eval (A.envAt k g st.data) = g j from rfl, hg] at this
  exact this

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ σc σ2 : RtState} {T cp : BitVec 64} {d : MachineData}
  {tab : List E} {c : E} {m0 : MachineData}

/-- **The base regions are data memory at the entry.** -/
theorem base_mapped0 (hpre : FoldPre rt S σ T cp tab c m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)][r]? = some (b, n)) {i : Nat}
    (hi : i < n) : (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  have hn := hpre.nums
  have hr : r < 3 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  have hfb := fb_eq hn
  have hbo := bot_eq hn
  interval_cases r <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact stack_mapped hpre (d := m0) (fun _ h ↦ h) (a := Fb m0) (by omega) (by omega) i hi
  · exact hpre.out.1 i hi
  · exact (hpre.rt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).1.1 i hi

/-- **A byte of a base region is not the runtime's** at a later state of the run. -/
theorem base_not_own (hpre : FoldPre rt S σ T cp tab c m0)
    (hf : Frame rt σ σc (W S m0) (fun _ ↦ False) m0 d) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)][r]? = some (b, n)) {i : Nat}
    (hi : i < n) (hout : ¬ Out S σ m0 (b + BitVec.ofNat 64 i)) : ¬ σc.own (b + BitVec.ofNat 64 i) :=
  fun ho ↦ by
    rcases hf.2.2.2.2.1 _ ho with h | h | h
    · exact hout (.inl h)
    · exact not_isNone_of_isSome (base_mapped0 hpre hb hi) h
    · exact h

/-- **A runtime call** from a cut over the base regions, RSP the frame's base, the run's `Frame`
to `σc`, the call's `RtPost` with gifts `G` in the call's ranges `clim` or in born bytes `X`: as a
callee's effect, its footprint the runtime's memory, its stack, `X` and unmapped bytes. -/
theorem rtEff (hpre : FoldPre rt S σ T cp tab c m0) {env : Env}
    (hr : env.regions = [(Fb m0, 408), (reg m0 .rdi, 24), (gotAddr "malloc", 8)])
    {d1 d2 : MachineData} (hf : Frame rt σ σc (W S m0) (fun _ ↦ False) m0 d1)
    (hrsp : rspOf d1 = Fb m0) {G : BitVec 64 → Prop} (hpost : RtPost rt S σc σ2 G d1 d2)
    {clim : List (Nat × Nat × Nat)} {X : BitVec 64 → Prop} (hX : ∀ p, X p → Born σ m0 p)
    (hG : ∀ p, G p → InLim env clim p ∨ X p)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬ Out S σ m0 (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff env (Out S σ m0) m0 B g' p clim
      (fun a ↦ σc.own a ∨ scratch d1 S a ∨ X a ∨ (d1.dmem.get? a).isNone) d1 d2 := by
  have hn := hpre.nums
  refine ⟨fun a ha ↦ hpost.2.2.2.1 a fun h ↦ ha ?_, fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_,
    hpost.1.2, hpost.1.1⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases hG a h with h | h
      · exact .inl h
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · rcases h with h | h | h | h
    · rcases hf.2.2.2.2.1 a h with h' | h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
      · exact h'.elim
    · exact .inl (.inr (scratch_callee hpre (by rw [hrsp]) h).2)
    · rcases hX a h with h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
    · exact .inr (isNone_of_kept hf.1 h)
  · have ho := hout r b n hb i hi
    rw [hr] at hb
    rcases h with h | h | h | h
    · exact base_not_own hpre hf hb hi ho h
    · exact ho (.inr (scratch_callee hpre (by rw [hrsp]) h).2)
    · rcases hX _ h with h' | h'
      · exact ho (.inl h')
      · exact not_isNone_of_isSome (base_mapped0 hpre hb hi) h'
    · exact not_isNone_of_isSome (hf.1 _ (base_mapped0 hpre hb hi)) h

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Fold
