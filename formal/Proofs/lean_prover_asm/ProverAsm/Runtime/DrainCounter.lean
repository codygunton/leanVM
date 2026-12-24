module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The pool's counter across a dispatch's claims (untrusted)

`drain` adds to the pool's counter before each claim and reads it back after the claim returns. Under
`CounterSep` (the counter apart from the job, the runtime's changeable memory, the job's heap, every claim's
footprint and the renaming's blocks and pointers) the counter's bytes survive each returning claim
(`ctr_kept`, from `ClaimPost`, `UpToBlocks` and `Confined` alone), stay off the runtime's changeable memory
across the claim's `RtStep` (`ctr_offRtMem_step`), so the next claim's `ctr_kept` applies again: by induction
the counter survives any number of claims, none included (`ctr_kept_claims`). In the other direction a change
of the counter alone keeps the job's heap (`heap_of_ctr`, from `HeapReads`) and what each claim writes
(`eff_of_ctr`, from `Confined`); the invariant and the readiness are `CounterSep`'s own clause.
-/

namespace ProverAsm.Runtime.DrainCounter

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **A returning claim keeps a byte** that is outside its footprint, the renaming's blocks and pointer
words, its scratch stack and the memory the runtime may change. -/
theorem ctr_kept {S T : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
    {cell : BitVec 64} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {c : Claim}
    {m m' : MachineData} {q : BitVec 64}
    (hU : UpToBlocks eff Same B P) (hC : Confined eff W R cell)
    (hP : ClaimPost S eff Same σ σ' T lines lines' c m m')
    (hW : ¬ W c q) (hB : ∀ d, ¬ B d q) (hPq : ¬ P q) (hs : ¬ scratch m S q)
    (hR : ¬ RtMem σ T lines m.dmem q) :
    m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨⟨d, hSame, hout⟩, -⟩ := hP
  calc m'.dmem.get? q = d.get? q := hout q fun h ↦ h.elim hs fun h ↦ hR h.1
    _ = (eff c m.dmem).get? q := hU.agree _ _ hSame q (hB d) (hB _) hPq
    _ = m.dmem.get? q := hC.1 c m.dmem q hW

/-- **The byte stays off the runtime's changeable memory** across a claim's `RtStep`, while mapped: the
runtime owns afterwards only what it owned, what was unmapped or an old scratch line, and each new line
comes from that memory. -/
theorem ctr_offRtMem_step [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {q : BitVec 64}
    (hR : ¬ RtMem σ T lines m.dmem q) (hk : (m'.dmem.get? q).isSome)
    (hst : RtStep rt T tbs off σ lines σ' lines' m m') : ¬ RtMem σ' T lines' m'.dmem q := by
  rintro (h | h | ⟨i, hi, h⟩)
  · rcases hst.2.2.2.2.1 q h with h | h | h
    · exact hR (.inl h)
    · exact hR (.inr (.inl h))
    · exact hR (.inr (.inr h))
  · rw [Option.isNone_iff_eq_none.mp h] at hk
    cases hk
  · exact hR (hst.2.2.1 i hi q h)

/-- **The counter survives a run of returning claims**, none included: each claim `cs[i]` from `ms[i]` to
`ms[i+1]` meets `ClaimPost` and `RtStep` (from `σs[i]`, `lines i`), and the byte is outside every claim's
footprint, the renaming's blocks and pointer words and every claim's scratch stack, and off the runtime's
changeable memory at the first. -/
theorem ctr_kept_claims [Kraken.Labels] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
    {cell : BitVec 64} (hU : UpToBlocks eff Same B P) (hC : Confined eff W R cell) {q : BitVec 64}
    (hW : ∀ c, ¬ W c q) (hB : ∀ d, ¬ B d q) (hPq : ¬ P q) :
    ∀ (n : Nat) (cs : Nat → Claim) (ms : Nat → MachineData) (σs : Nat → RtState)
      (ls : Nat → Nat → BitVec 64 × Nat),
      (∀ i < n, ClaimPost S eff Same (σs i) (σs (i + 1)) T (ls i) (ls (i + 1)) (cs i) (ms i) (ms (i + 1)) ∧
        RtStep rt T tbs off (σs i) (ls i) (σs (i + 1)) (ls (i + 1)) (ms i) (ms (i + 1)) ∧
        ¬ scratch (ms i) S q) →
      ¬ RtMem (σs 0) T (ls 0) (ms 0).dmem q →
      (ms n).dmem.get? q = (ms 0).dmem.get? q ∧ ¬ RtMem (σs n) T (ls n) (ms n).dmem q
  | 0, _, _, _, _, _, hR => ⟨rfl, hR⟩
  | n + 1, cs, ms, σs, ls, h, hR => by
    obtain ⟨ih, hRn⟩ := ctr_kept_claims hU hC hW hB hPq n cs ms σs ls (fun i hi ↦ h i (by omega)) hR
    obtain ⟨hpost, hst, hs⟩ := h n (by omega)
    have hk := ctr_kept hU hC hpost (hW _) hB hPq hs hRn
    refine ⟨hk.trans ih, ctr_offRtMem_step hRn ?_ hst⟩
    rw [hk]
    cases e : (ms n).dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [e]; rfl))) hRn
    | some _ => rfl

/-- **The counter's increments keep the job's heap**: `H` reads only `J` and its own blocks, which hold
no byte of the counter. -/
theorem heap_of_ctr {J ctr : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {d d' : DataMem}
    (hH : HeapReads J H) (hJ : ∀ q, ctr q → ¬ J q) (hb : ∀ b ∈ H d, ∀ q, InRange b.1 b.2 q → ¬ ctr q)
    (hs : SameOutside d d' ctr) : H d = H d' :=
  hH d d' fun p hp ↦ (hs p fun hc ↦ hp.elim (hJ p hc) fun ⟨b, hb', hin⟩ ↦ hb b hb' p hin hc).symm

/-- **The counter's increments keep what each claim writes**: a claim's writes depend only on its
footprint `R c ∪ W c`, which holds no byte of the counter. -/
theorem eff_of_ctr {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {cell : BitVec 64}
    {ctr : BitVec 64 → Prop} {c : Claim} {d d' : DataMem} (hC : Confined eff W R cell)
    (hRW : ∀ q, ctr q → ¬ R c q ∧ ¬ W c q) (hs : SameOutside d d' ctr) :
    ∀ p, W c p → (eff c d).get? p = (eff c d').get? p :=
  hC.2.1 c d d' fun p hp ↦ (hs p fun hc ↦ hp.elim (hRW p hc).1 (hRW p hc).2).symm

end

end ProverAsm.Runtime.DrainCounter
