module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Bytes

/-!
# The pool's counter across a dispatch's claims (untrusted)

`drain` alternates two kinds of step: it adds to the pool's counter (`lock xaddq`, a change of the counter's 8
bytes alone that keeps mapped memory mapped), then runs a claim, which returns. `Round` is one such pair.

Under `CounterSep`'s separation the counter's bytes survive each returning claim (`ctr_kept`, from `ClaimPost`,
`UpToBlocks` and `Confined` alone) and stay off the runtime's changeable memory across the increment
(`notRtMem_of_kept`) and the claim's `RtStep` (`ctr_offRtMem_step`). By induction over any number of rounds,
none included (`ctr_rounds`): the counter's VALUE after `k` rounds is its value at `drain`'s entry plus the
increments, it stays off the runtime's changeable memory, and so it stays mapped (`mapped_of_notRtMem`).

What the increments keep: the job's invariant and the readiness of every claim the dispatch can make
(`CounterSep.inv`, `CounterSep.ready`, `CounterSep.allReady`), the job's heap in a memory meeting the
invariant (`CounterSep.heap`), and what each claim writes (`CounterSep.eff`). `rounds_carry` carries any
property the increments keep through the rounds, given that each claim carries it: the claims' own part is
`drain`'s sequential argument, not this module's, so the carried property is a CONDITIONAL result.
-/

namespace ProverAsm.Runtime.DrainCounter

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- Byte `i < n` past `a` is in the `n` bytes from `a`, for `n ≤ 2 ^ 64`. -/
theorem inRange_ofNat {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_ofNat_sub a (by omega)]
  exact hi

/-- A byte off the runtime's changeable memory is mapped. -/
theorem isSome_of_notRtMem {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    {q : BitVec 64} (hR : ¬ RtMem σ T lines d q) : (d.get? q).isSome := by
  cases e : d.get? q with
  | none => exact absurd (.inr (.inl (by rw [e]; rfl))) hR
  | some _ => rfl

/-- Bytes off the runtime's changeable memory are mapped. -/
theorem mapped_of_notRtMem {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) (hR : ∀ q, InRange a n q → ¬ RtMem σ T lines d q) :
    Mapped d a n := fun i hi ↦ isSome_of_notRtMem (hR _ (inRange_ofNat hi hn))

/-- **A change that keeps mapped memory mapped keeps a byte off the runtime's changeable memory**: the
runtime's state and the lines are the same, and the byte stays mapped. -/
theorem notRtMem_of_kept {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    {q : BitVec 64} (hR : ¬ RtMem σ T lines d q) (hk : Kept d d') : ¬ RtMem σ T lines d' q := by
  rintro (h | h | h)
  · exact hR (.inl h)
  · have hs := hk q (isSome_of_notRtMem hR)
    rw [Option.isNone_iff_eq_none.mp h] at hs
    cases hs
  · exact hR (.inr (.inr h))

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

/-- **One round of `drain`** with the counter's 8 bytes at `a`: from `e`, the increment by `δ` to `x` (a change
of the counter alone that keeps mapped memory mapped), then claim `c` from `x` returning at `e'`, with the
runtime from `σ` and `lines` to `σ'` and `lines'`; the counter is off the claim's scratch stack. -/
structure Round [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop) (a : BitVec 64) (δ : Nat)
    (c : Claim) (σ σ' : RtState) (lines lines' : Nat → BitVec 64 × Nat) (e x e' : MachineData) : Prop where
  kept : Kept e.dmem x.dmem
  inc : SameOutside e.dmem x.dmem (InRange a 8)
  add : wordOf x.dmem a 8 = wordOf e.dmem a 8 + δ
  post : ClaimPost S eff Same σ σ' T lines lines' c x e'
  step : RtStep rt T tbs off σ lines σ' lines' x e'
  scr : ∀ q, InRange a 8 q → ¬ scratch x S q

/-- **The counter across alternating increments and returning claims**: after `k` rounds (none included),
each with a claim the dispatch can make, the counter holds its value at `drain`'s entry plus the `k`
increments, and stays off the runtime's changeable memory (so mapped, `mapped_of_notRtMem`), given it is
off that memory at the entry and outside every such claim's footprint and the renaming's blocks and
pointer words. -/
theorem ctr_rounds [Kraken.Labels] {rt : Runtime} {S T n : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
    {cell a : BitVec 64} (hU : UpToBlocks eff Same B P) (hC : Confined eff W R cell)
    (hsep : ∀ q, InRange a 8 q → (∀ c, ClaimOf T n c → ¬ W c q) ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    ∀ (k : Nat) (cs : Nat → Claim) (δ : Nat → Nat) (es xs : Nat → MachineData) (σs : Nat → RtState)
      (ls : Nat → Nat → BitVec 64 × Nat),
      (∀ i < k, ClaimOf T n (cs i) ∧ Round rt S T tbs off eff Same a (δ i) (cs i) (σs i) (σs (i + 1))
        (ls i) (ls (i + 1)) (es i) (xs i) (es (i + 1))) →
      (∀ q, InRange a 8 q → ¬ RtMem (σs 0) T (ls 0) (es 0).dmem q) →
      wordOf (es k).dmem a 8 = wordOf (es 0).dmem a 8 + ((List.range k).map δ).sum ∧
        ∀ q, InRange a 8 q → ¬ RtMem (σs k) T (ls k) (es k).dmem q
  | 0, _, _, _, _, _, _, _, hR => ⟨by simp, hR⟩
  | k + 1, cs, δ, es, xs, σs, ls, h, hR => by
    obtain ⟨ihv, ihR⟩ := ctr_rounds hU hC hsep k cs δ es xs σs ls (fun i hi ↦ h i (by omega)) hR
    obtain ⟨hcl, r⟩ := h k (by omega)
    have hRx : ∀ q, InRange a 8 q → ¬ RtMem (σs k) T (ls k) (xs k).dmem q :=
      fun q hq ↦ notRtMem_of_kept (ihR q hq) r.kept
    have hk : ∀ q, InRange a 8 q → (es (k + 1)).dmem.get? q = (xs k).dmem.get? q := fun q hq ↦
      ctr_kept hU hC r.post ((hsep q hq).1 _ hcl) (hsep q hq).2.1 (hsep q hq).2.2 (r.scr q hq) (hRx q hq)
    refine ⟨?_, fun q hq ↦ ctr_offRtMem_step (hRx q hq) ?_ r.step⟩
    · rw [wordOf_congr fun i hi ↦ hk _ (inRange_ofNat hi (by decide)), r.add, ihv, List.range_succ,
        List.map_append, List.sum_append]
      simp [Nat.add_assoc]
    · rw [hk q hq]
      exact isSome_of_notRtMem (hRx q hq)

/-- **A property through the rounds**: one that every increment keeps (a change of the counter alone that
keeps mapped memory mapped) and that each claim carries from its entry to its return holds at every
round's start and every claim's entry. CONDITIONAL on the claims' part `hclaim`. -/
theorem rounds_carry {a : BitVec 64} {I : MachineData → Prop}
    (hinc : ∀ e x, I e → Kept e.dmem x.dmem → SameOutside e.dmem x.dmem (InRange a 8) → I x) :
    ∀ (k : Nat) (es xs : Nat → MachineData),
      (∀ i < k, Kept (es i).dmem (xs i).dmem ∧ SameOutside (es i).dmem (xs i).dmem (InRange a 8)) →
      (∀ i < k, I (xs i) → I (es (i + 1))) → I (es 0) →
      I (es k) ∧ ∀ i < k, I (xs i)
  | 0, _, _, _, _, h0 => ⟨h0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, es, xs, hr, hclaim, h0 => by
    obtain ⟨ihk, ihx⟩ := rounds_carry hinc k es xs (fun i hi ↦ hr i (by omega))
      (fun i hi ↦ hclaim i (by omega)) h0
    have hx : I (xs k) := hinc _ _ ihk (hr k (by omega)).1 (hr k (by omega)).2
    refine ⟨hclaim k (by omega) hx, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ihx i hi
    · exact hx

section Sep

variable [Kraken.Labels] {T n : Nat} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {W R : Claim → BitVec 64 → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {Inv : DataMem → Prop}
  {Ready : Claim → DataMem → Prop} {m : MachineData}

/-- No byte of the counter is a byte of the running thread's `WORKER_ID`. -/
theorem CounterSep.cell (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) :
    ∀ i < 8, ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 (cell + BitVec.ofNat 64 i) :=
  fun i hi hc ↦ (h.1 _ hc).2.2.1 i hi rfl

/-- The counter's separation from the claims and the renaming, as `ctr_rounds` takes it. -/
theorem CounterSep.claims (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) :
    ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q →
      (∀ c, ClaimOf T n c → ¬ W c q) ∧ (∀ d, ¬ B d q) ∧ ¬ P q :=
  fun q hq ↦ ⟨fun c hc ↦ ((h.1 q hq).2.2.2.2.1 c hc).1, (h.1 q hq).2.2.2.2.2.1, (h.1 q hq).2.2.2.2.2.2⟩

/-- **An increment keeps the invariant.** -/
theorem CounterSep.inv (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) {d d' : DataMem}
    (hk : Kept d d') (hs : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8))
    (hi : Inv d) : Inv d' :=
  (h.2 d d' hk hs).1 hi

/-- **An increment keeps a claim's readiness.** -/
theorem CounterSep.ready (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) {d d' : DataMem}
    (hk : Kept d d') (hs : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8))
    {c : Claim} (hc : ClaimOf T n c) (hr : Ready c d) : Ready c d' :=
  (h.2 d d' hk hs).2 c hc hr

/-- **An increment keeps every remaining claim's readiness** (`AllReady` from any counter value). -/
theorem CounterSep.allReady {job : Job} (h : CounterSep T job.tasks cell σ lines J H W R B P Inv Ready m)
    {d d' : DataMem} (hk : Kept d d')
    (hs : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)) {c : Nat}
    (hr : AllReady T job c Ready d) : AllReady T job c Ready d' :=
  fun k hk' hc ↦ h.ready hk hs hk' (hr k hk' hc)

/-- **An increment keeps the job's heap** in a memory meeting the invariant: `H` reads only `J` and its own
blocks (`HeapReads`), and in such a memory neither holds a byte of the counter. With `rounds_carry` this holds
at every increment at which the invariant does, not only at `drain`'s entry. -/
theorem CounterSep.heap (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) (hH : HeapReads J H)
    {d d' : DataMem} (hi : Inv d)
    (hs : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)) : H d = H d' :=
  hH d d' fun p hp ↦ (hs p fun hc ↦ hp.elim (h.1 p hc).1
    fun ⟨b, hb, hin⟩ ↦ (h.1 p hc).2.2.2.1 d hi b hb hin).symm

/-- **An increment keeps what a claim the dispatch can make writes**: its writes depend only on its
footprint, which holds no byte of the counter. -/
theorem CounterSep.eff {eff : Claim → DataMem → DataMem}
    (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) (hC : Confined eff W R cell) {c : Claim}
    (hc : ClaimOf T n c) {d d' : DataMem}
    (hs : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)) :
    ∀ p, W c p → (eff c d).get? p = (eff c d').get? p :=
  hC.2.1 c d d' fun p hp ↦ (hs p fun hq ↦
    hp.elim ((h.1 p hq).2.2.2.2.1 c hc).2 ((h.1 p hq).2.2.2.2.1 c hc).1).symm

end Sep

end

end ProverAsm.Runtime.DrainCounter
