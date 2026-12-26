module

public import Elf.X64.Sym.Cfg.At2

/-!
# Refining a cut's words in place (B2.7)

A call leaf reaches a cut whose words hold the callee's memory results as ghosts (`c2982r`: a `duplex`'s count and
ground). The walk from there needs them literals (`c2982`: nothing waiting, no ground). `At2.recut`: at `A`, the
machine is at `B`, which is `A` with other words `ws`, when each word of `ws` is the word of `A` at its position, the
same bytes, with a value that evaluates the same; `recutOk` checks the positions and names the values that differ
(`eqs`), whose equalities the caller proves from its facts.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`ws` is `ws0` with the values `eqs` names changed**: the same length; at each position the same region, offset
and size, and the same value or a pair `(old, new)` of `eqs`. -/
def recutOk (ws0 ws : List Write) (eqs : List (Sym × Sym)) : Bool :=
  ws0.length == ws.length && (ws0.zip ws).all fun p ↦
    p.1.r == p.2.r && p.1.off == p.2.off && p.1.n == p.2.n && (p.1.v == p.2.v || eqs.contains (p.1.v, p.2.v))

theorem recutOk_spec {ws0 ws : List Write} {eqs : List (Sym × Sym)} (h : recutOk ws0 ws eqs = true) :
    ∀ w ∈ ws, ∃ w' ∈ ws0, w'.r = w.r ∧ w'.off = w.off ∧ w'.n = w.n ∧ (w'.v = w.v ∨ (w'.v, w.v) ∈ eqs) := by
  intro w hw
  simp only [recutOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi0 : i < ws0.length := by omega
  have hp := hall (ws0[i], ws[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
  simp only [beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at hp
  exact ⟨ws0[i], List.getElem_mem hi0, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **The same cut with other words**: `B` is `A` with the words `ws`, each one of `A`'s at its position with a value
that evaluates the same, the values that differ the pairs `eqs`. -/
theorem At2.recut (hA : At2 k m0 fsz Out H A P g st) {ws : List Write} (hB : B = { A with words := ws })
    {eqs : List (Sym × Sym)} (hok : recutOk A.words ws eqs = true)
    (heqs : ∀ p ∈ eqs, p.1.eval (A.envAt k g st.data) = p.2.eval (A.envAt k g st.data)) :
    At2 k m0 fsz Out H B P g st := by
  have he : B.envAt k g st.data = A.envAt k g st.data := by rw [hB]; rfl
  have hreg : B.regions g = A.regions g := by rw [hB]; rfl
  have hm := hA.m
  refine ⟨by rw [hB]; exact hA.pc, hA.fixed, he ▸ hA.wf, ?_, hA.kept, ?_, ?_, ?_, hA.p⟩
  · rw [he, hB]
    refine { hm with known := fun w hw i hi ↦ ?_ }
    obtain ⟨w', hw', hr, ho, hn, hv⟩ := recutOk_spec hok w hw
    have hk := hm.known w' hw' i (by rw [hn]; exact hi)
    rw [hr, ho] at hk
    rw [hk]
    rcases hv with hv | hv
    · rw [hv]
    · rw [heqs _ hv]
  · rw [he, show B.dirty = A.dirty by rw [hB]]; exact hA.frame
  · intro r b n h; rw [hreg] at h; rw [show B.born = A.born by rw [hB]]; exact hA.outer r b n h
  · intro r hr b n h; rw [hreg] at h; rw [show B.born = A.born by rw [hB]] at hr; exact hA.born r hr b n h

/-- **A cut's facts weakened.** -/
theorem At2.mapP {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 fsz Out H A P g st)
    (hP : P g st.data → P' g st.data) : At2 k m0 fsz Out H A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP hA.p⟩

end

end

end ProverX64V3Clmul.Shim.ProveExec
