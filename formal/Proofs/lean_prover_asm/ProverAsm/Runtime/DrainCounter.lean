module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Bytes

/-!
# The pool's counter across a dispatch's claims (untrusted)

`drain` alternates two kinds of step: it adds to the pool's counter (`lock xaddq`, a change of the counter's 8
bytes alone that keeps mapped memory mapped, modulo `2 ^ 64`), then runs a claim, which returns. `Round` is one
such pair.

Under `CounterSep`'s separation the counter's bytes survive each returning claim (`ctr_kept`, from `ClaimPost`,
`UpToBlocks` and `Confined` alone) and stay off the runtime's changeable memory across the increment
(`notRtMem_of_kept`) and the claim's `RtStep` (`ctr_offRtMem_step`). By induction over any number of rounds,
none included (`ctr_rounds`): the counter's VALUE after `k` rounds is its value at `drain`'s entry plus the
increments modulo `2 ^ 64`, it stays off the runtime's changeable memory, and so it stays mapped
(`mapped_of_notRtMem`). The sum never wraps (`fetch_bound`, `fetch_bound_room`): over every fetch of the counter,
the overshooting ones (a thread's last, at or past the task count) included, under `CounterRoom`.

The job's heap stays off the counter (`heap_rounds`): an increment keeps the heap (`heap_of_ctr`), and a claim
whose heap gains only blocks that were not live or were old scratch lines (`HeapGain`, the per-claim `HeapOld`;
CONDITIONAL: lane B's `JobSpecInOr` does not give it) adds only blocks of the runtime's changeable memory, which
holds no byte of the counter (`heap_off_step`).

What the increments keep: the job's invariant and the readiness of every claim the dispatch can make
(`CounterSep.inv`, `CounterSep.ready`, `CounterSep.allReady`), the job's heap where it is off the counter
(`heap_of_ctr`), and what each claim writes (`CounterSep.eff`). `rounds_carry` carries any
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
  rw [toNat_add_ofNat_sub a (Nat.lt_of_lt_of_le hi hn)]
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
    Mapped d a n := fun _ hi ↦ isSome_of_notRtMem (hR _ (inRange_ofNat hi hn))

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

/-- An 8-byte word is below `2 ^ 64`. -/
theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  have h := wordOf_lt_pow d a 8
  rwa [show (256 : Nat) ^ 8 = 2 ^ 64 from rfl] at h

/-- **One round of `drain`** with the counter's 8 bytes at `a`: from `e`, the increment by `δ` to `x` (a change
of the counter alone that keeps mapped memory mapped), then claim `c` from `x` returning at `e'`, with the
runtime from `σ` and `lines` to `σ'` and `lines'`; the counter is off the claim's scratch stack. -/
structure Round [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop) (a : BitVec 64) (δ : Nat)
    (c : Claim) (σ σ' : RtState) (lines lines' : Nat → BitVec 64 × Nat) (e x e' : MachineData) : Prop where
  kept : Kept e.dmem x.dmem
  inc : SameOutside e.dmem x.dmem (InRange a 8)
  add : wordOf x.dmem a 8 = (wordOf e.dmem a 8 + δ) % 2 ^ 64
  post : ClaimPost S eff Same σ σ' T lines lines' c x e'
  step : RtStep rt T tbs off σ lines σ' lines' x e'
  scr : ∀ q, InRange a 8 q → ¬ scratch x S q

/-- **The counter across alternating increments and returning claims**: after `k` rounds (none included),
each with a claim the dispatch can make, the counter holds its value at `drain`'s entry plus the `k`
increments modulo `2 ^ 64` (no wrap: `fetch_bound_room`), and stays off the runtime's changeable memory (so mapped, `mapped_of_notRtMem`), given it is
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
      wordOf (es k).dmem a 8 = (wordOf (es 0).dmem a 8 + ((List.range k).map δ).sum) % 2 ^ 64 ∧
        ∀ q, InRange a 8 q → ¬ RtMem (σs k) T (ls k) (es k).dmem q
  | 0, _, _, _, _, _, _, _, hR => ⟨by
      rw [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero, Nat.mod_eq_of_lt (wordOf8_lt _ _)], hR⟩
  | k + 1, cs, δ, es, xs, σs, ls, h, hR => by
    obtain ⟨ihv, ihR⟩ := ctr_rounds hU hC hsep k cs δ es xs σs ls (fun i hi ↦ h i (by omega)) hR
    obtain ⟨hcl, r⟩ := h k (by omega)
    have hRx : ∀ q, InRange a 8 q → ¬ RtMem (σs k) T (ls k) (xs k).dmem q :=
      fun q hq ↦ notRtMem_of_kept (ihR q hq) r.kept
    have hk : ∀ q, InRange a 8 q → (es (k + 1)).dmem.get? q = (xs k).dmem.get? q := fun q hq ↦
      ctr_kept hU hC r.post ((hsep q hq).1 _ hcl) (hsep q hq).2.1 (hsep q hq).2.2 (r.scr q hq) (hRx q hq)
    refine ⟨?_, fun q hq ↦ ctr_offRtMem_step (hRx q hq) ?_ r.step⟩
    · rw [wordOf_congr fun i hi ↦ hk _ (inRange_ofNat hi (by decide)), r.add, ihv, Nat.mod_add_mod,
        List.range_succ, List.map_append, List.sum_append]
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

/-- The number of the first `k` fetches that overshoot (`ov`). -/
def ovCount (ov : Nat → Bool) (k : Nat) : Nat := ((List.range k).filter fun i ↦ ov i).length

theorem ovCount_succ (ov : Nat → Bool) (k : Nat) :
    ovCount ov (k + 1) = ovCount ov k + if ov k then 1 else 0 := by
  unfold ovCount
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : ov k <;> simp [h]

/-- **The counter never wraps**: fetches `i < k` add `δ i ≤ M` modulo `N` (`2 ^ 64` for `lock xaddq`) to the
counter's value `v i`, from `c`; a fetch that does not overshoot (`ov i = false`) starts below the task count `n`;
at most `R` overshoot. Then each value is `c` plus the fetches so far, exactly, and at most `max c (n - 1 + M)`
plus `M` per overshoot, when that bound with `R` overshoots is below `N`. The fetches are every `lock xaddq` on the counter in the
order x86-TSO gives them, the overshooting ones (a thread's last fetch, at or past `n`) included. -/
theorem fetch_bound {N M n c R : Nat} (hroom : max c (n - 1 + M) + R * M < N) :
    ∀ (k : Nat) (v δ : Nat → Nat) (ov : Nat → Bool), v 0 = c →
      (∀ i < k, δ i ≤ M ∧ v (i + 1) = (v i + δ i) % N ∧ (ov i = false → v i < n)) →
      ovCount ov k ≤ R →
      v k = c + ((List.range k).map δ).sum ∧ v k ≤ max c (n - 1 + M) + ovCount ov k * M
  | 0, v, _, _, h0, _, _ => ⟨by simp [h0], by
    rw [h0]
    simp only [ovCount, List.range_zero, List.filter_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_max_left _ _⟩
  | k + 1, v, δ, ov, h0, h, hR => by
    have hc := ovCount_succ ov k
    obtain ⟨ihv, ihb⟩ := fetch_bound hroom k v δ ov h0 (fun i hi ↦ h i (by omega)) (by
      split at hc <;> omega)
    obtain ⟨hδ, hv, hn⟩ := h k (by omega)
    have hRM : ovCount ov (k + 1) * M ≤ R * M := Nat.mul_le_mul_right _ hR
    have hle : v k + δ k ≤ max c (n - 1 + M) + ovCount ov (k + 1) * M := by
      cases e : ov k
      · have := hn e
        rw [hc, e]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have : n - 1 + M ≤ max c (n - 1 + M) := Nat.le_max_right _ _
        omega
      · rw [hc, e]
        simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
        omega
    have hlt : v k + δ k < N := by omega
    rw [hv, Nat.mod_eq_of_lt hlt]
    refine ⟨?_, hle⟩
    rw [ihv, List.range_succ, List.map_append, List.sum_append]
    simp [Nat.add_assoc]

/-- `fetch_bound` under `CounterRoom` with at most `T` overshooting fetches (one per thread that drains).

NAMED ASSUMPTIONS (not proved; TCB prose until a Lean link exists), under which the fetches of a dispatch meet
the hypotheses here:
- `TSO-FETCH-ORDER`: the `lock xaddq` fetches of the counter by all threads are totally ordered (x86-TSO orders
  `lock`-prefixed read-modify-writes), and each returns the value the previous one left; so they form one
  sequence `v`, `δ` as `fetch_bound` takes it.
- `SINGLE-GENERATION`: each thread runs `drain` at most once per dispatch (`worker_main` waits for a new
  generation, joins once, drains, counts its exit; the dispatcher waits for every joined worker before it
  returns), and the participants are the dispatcher and at most `T - 1` workers; so `ovCount ov k ≤ T`.
The pinned `drain` (canonical `prover-x86v3clmul.s`, sha256 `643eaaae…`, from line 234172) gives the rest: each
fetch adds `δ ∈ [1, 4096]` (`claimBatchMax`), a run's fetch that returns a start at or past `n` is its last
(`jae .LBB578_18`, lines 234239 and 234278), and a fetch is made only after a load below `n`. -/
theorem fetch_bound_room {T n c : Nat} (hroom : CounterRoom T n c) {k : Nat} {v δ : Nat → Nat}
    {ov : Nat → Bool} (h0 : v 0 = c)
    (h : ∀ i < k, δ i ≤ claimBatchMax ∧ v (i + 1) = (v i + δ i) % 2 ^ 64 ∧ (ov i = false → v i < n))
    (hR : ovCount ov k ≤ T) :
    v k = c + ((List.range k).map δ).sum ∧ v k < 2 ^ 64 := by
  obtain ⟨hcn, hb⟩ := hroom
  -- keep the `2 ^ 64` literal away from `omega`
  generalize hN : (2 : Nat) ^ 64 = N at hb h ⊢
  have hTM : T * claimBatchMax + claimBatchMax = (T + 1) * claimBatchMax := by
    rw [Nat.add_mul, Nat.one_mul]
  have hroom' : max c (n - 1 + claimBatchMax) + T * claimBatchMax < N := by
    have : max c (n - 1 + claimBatchMax) ≤ n + claimBatchMax := by
      rcases Nat.le_total c (n - 1 + claimBatchMax) with h | h
      · rw [Nat.max_eq_right h]; omega
      · rw [Nat.max_eq_left h]; omega
    omega
  obtain ⟨hv, hle⟩ := fetch_bound hroom' k v δ ov h0 h hR
  have : ovCount ov k * claimBatchMax ≤ T * claimBatchMax := Nat.mul_le_mul_right _ hR
  exact ⟨hv, by omega⟩

/-- **An increment keeps the job's heap** where the heap is off the counter: `H` reads only `J` and its own
blocks (`HeapReads`), neither holding a byte of the counter. -/
theorem heap_of_ctr {J ctr : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {d d' : DataMem}
    (hH : HeapReads J H) (hJ : ∀ q, ctr q → ¬ J q) (hb : ∀ b ∈ H d, ∀ q, ctr q → ¬ InRange b.1 b.2 q)
    (hs : SameOutside d d' ctr) : H d = H d' :=
  hH d d' fun p hp ↦ (hs p fun hc ↦ hp.elim (hJ p hc) fun ⟨b, hb', hin⟩ ↦ hb b hb' p hc hin).symm

/-- **A claim's heap gains only blocks that were not live or were old scratch lines**, from `x` to `x'` with
the runtime at `σ` and the lines `lines` at `x`: the per-claim `HeapOld` without its last clause. -/
def HeapGain (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (x x' : MachineData) : Prop :=
  ∀ b ∈ H x'.dmem, b ∈ H x.dmem ∨ b ∉ σ.live ∨ ∃ j < T, b = lineBlock (lines j)

/-- **A claim keeps the job's heap off a byte range off the runtime's changeable memory**: each block the
heap gains (`HeapGain`) was not live, so the runtime's changeable memory (`RtStep`'s last clause, the block live
after the claim by `JobHeap`), or an old scratch line, so that memory too. -/
theorem heap_off_step [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {x x' : MachineData}
    {H : DataMem → List (BitVec 64 × Nat)} {ctr : BitVec 64 → Prop}
    (hR : ∀ q, ctr q → ¬ RtMem σ T lines x.dmem q) (hst : RtStep rt T tbs off σ lines σ' lines' x x')
    (hJH : JobHeap σ' T tbs off lines' H x'.dmem) (hg : HeapGain H σ T lines x x')
    (hprev : ∀ b ∈ H x.dmem, ∀ q, ctr q → ¬ InRange b.1 b.2 q) :
    ∀ b ∈ H x'.dmem, ∀ q, ctr q → ¬ InRange b.1 b.2 q := by
  intro b hb q hq hin
  rcases hg b hb with h | h | ⟨j, hj, rfl⟩
  · exact hprev b h q hq hin
  · exact hR q hq (hst.2.2.2.2.2 b (hJH b hb).1 h q hin)
  · exact hR q hq (.inr (.inr ⟨j, hj, hin⟩))

/-- **The job's heap stays off the counter across the rounds**, none included: the increment keeps the heap
(`heap_of_ctr`) and the claim adds only blocks off the counter (`heap_off_step`), given each claim's
`HeapGain` (CONDITIONAL) and `JobHeap` at its return, the counter off the job's bytes and off the runtime's
changeable memory at each claim's entry (`ctr_rounds`, `notRtMem_of_kept`), and the heap off the counter at
`drain`'s entry (`CounterSep`). -/
theorem heap_rounds [Kraken.Labels] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {a : BitVec 64}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} (hH : HeapReads J H)
    (hJ : ∀ q, InRange a 8 q → ¬ J q) :
    ∀ (k : Nat) (cs : Nat → Claim) (δ : Nat → Nat) (es xs : Nat → MachineData) (σs : Nat → RtState)
      (ls : Nat → Nat → BitVec 64 × Nat),
      (∀ i < k, Round rt S T tbs off eff Same a (δ i) (cs i) (σs i) (σs (i + 1)) (ls i) (ls (i + 1))
          (es i) (xs i) (es (i + 1)) ∧
        JobHeap (σs (i + 1)) T tbs off (ls (i + 1)) H (es (i + 1)).dmem ∧
        HeapGain H (σs i) T (ls i) (xs i) (es (i + 1)) ∧
        ∀ q, InRange a 8 q → ¬ RtMem (σs i) T (ls i) (xs i).dmem q) →
      (∀ b ∈ H (es 0).dmem, ∀ q, InRange a 8 q → ¬ InRange b.1 b.2 q) →
      (∀ b ∈ H (es k).dmem, ∀ q, InRange a 8 q → ¬ InRange b.1 b.2 q) ∧
        ∀ i < k, H (xs i).dmem = H (es i).dmem
  | 0, _, _, _, _, _, _, _, h0 => ⟨h0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, cs, δ, es, xs, σs, ls, h, h0 => by
    obtain ⟨ihk, ihx⟩ := heap_rounds hH hJ k cs δ es xs σs ls (fun i hi ↦ h i (by omega)) h0
    obtain ⟨r, hJH, hg, hR⟩ := h k (by omega)
    have hx : H (xs k).dmem = H (es k).dmem := (heap_of_ctr hH hJ ihk r.inc).symm
    refine ⟨heap_off_step hR r.step hJH hg (hx ▸ ihk), fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ihx i hi
    · exact hx

section Sep

variable [Kraken.Labels] {T n : Nat} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {W R : Claim → BitVec 64 → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {Inv : DataMem → Prop}
  {Ready : Claim → DataMem → Prop} {m : MachineData}

/-- No byte of the counter is a byte of the running thread's `WORKER_ID`. -/
theorem CounterSep.workerCell (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) :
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

/-- **An increment keeps a claim's readiness**, for an arbitrary `Ready`: `CounterSep`'s generic readiness
clause, which the caller proves for its own readiness. -/
theorem CounterSep.ready (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) {d d' : DataMem}
    (hk : Kept d d') (hs : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8))
    {c : Claim} (hc : ClaimOf T n c) (hr : Ready c d) : Ready c d' :=
  (h.2 d d' hk hs).2 c hc hr

/-- **An increment keeps every remaining claim's readiness** (`AllReady` from any counter value). -/
theorem CounterSep.allReady {job : Job} (h : CounterSep T job.tasks cell σ lines J H W R B P Inv Ready m)
    {d d' : DataMem} (hk : Kept d d')
    (hs : SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)) {c : Nat}
    (hr : AllReady T job c Ready d) : AllReady T job c Ready d' :=
  fun k hk' hc ↦ CounterSep.ready h hk hs hk' (hr k hk' hc)

/-- **The counter off a site's job**, for a site whose job keeps no heap, renames no block, reads only its
bytes `J` and is always ready: the counter off `J`, the runtime's changeable memory, `WORKER_ID` and the writes
`W` of every claim the dispatch can make, and the invariant surviving a change of the counter alone. A site
states it in its precondition (`CounterOwed`); `counterSep_of_off` gives `CounterSep`. -/
def CounterOff [Kraken.Labels] (T n : Nat) (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (J : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (Inv : DataMem → Prop) (m : MachineData) : Prop :=
  (∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p →
    ¬ J p ∧ ¬ RtMem σ T lines m.dmem p ∧ (∀ i < 8, p ≠ cell + BitVec.ofNat 64 i) ∧
      ∀ c, ClaimOf T n c → ¬ W c p) ∧
    ∀ d d', Inv d → Kept d d' → SameOutside d d' (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) →
      Inv d'

/-- `CounterSep` for a site's job with no heap, reads `R` and a renaming of blocks `B`, always ready, from
`CounterOff` and the counter off the claims' reads and the renamed blocks. Its readiness is `True`, so the
readiness clause holds trivially here: this proves nothing for a job with another readiness, which owes
`CounterSep`'s readiness clause itself. -/
theorem counterSep_of_off_rb {R : Claim → BitVec 64 → Prop} {B : DataMem → BitVec 64 → Prop}
    (h : CounterOff T n cell σ lines J W Inv m)
    (hR : ∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p →
      (∀ c, ClaimOf T n c → ¬ R c p) ∧ ∀ d, ¬ B d p) :
    CounterSep T n cell σ lines J (fun _ ↦ []) W R B (fun _ ↦ False) Inv (fun _ _ ↦ True) m :=
  ⟨fun p hp ↦ ⟨(h.1 p hp).1, (h.1 p hp).2.1, (h.1 p hp).2.2.1, fun _ hb ↦ absurd hb List.not_mem_nil,
      fun c hc ↦ ⟨(h.1 p hp).2.2.2 c hc, (hR p hp).1 c hc⟩, (hR p hp).2, id⟩,
    fun d d' hk hs ↦ ⟨fun hi ↦ h.2 d d' hi hk hs, fun _ _ _ ↦ trivial⟩⟩

/-- `CounterSep` for a site's job (no heap, no renaming, no reads but `J`, always ready) from `CounterOff`
(`counterSep_of_off_rb` with no reads and no renaming). -/
theorem counterSep_of_off (h : CounterOff T n cell σ lines J W Inv m) :
    CounterSep T n cell σ lines J (fun _ ↦ []) W (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ ↦ False) Inv
      (fun _ _ ↦ True) m :=
  counterSep_of_off_rb h fun _ _ ↦ ⟨fun _ _ ↦ id, fun _ ↦ id⟩

/-- **The counter facts a dispatch site owes its producer**, a NAMED CONDITIONAL premise: `CounterOff` for the
site's job and `CounterRoom` from the counter `0`. A site lemma stated at `drain`'s entry takes it in its
precondition beside its other entry facts (`DrainPre`, the invariant, `OffRt`); the site does NOT discharge it.
Its producer owes it: the inlined dispatch that resets the counter to `0` in the `Pool` (a live block of the
runtime's heap, apart from the job's bytes, the scratch lines and `WORKER_ID`) and calls `drain`, with a task
count and a thread count leaving room. Where that dispatch is not walked, it stays OPEN, one ledger row per
site. -/
def CounterOwed [Kraken.Labels] (T n : Nat) (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (J : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (Inv : DataMem → Prop) (m : MachineData) : Prop :=
  CounterOff T n cell σ lines J W Inv m ∧ CounterRoom T n 0

/-- The counter's separation from the job's bytes and its heap at `drain`'s entry, as `heap_rounds` takes it. -/
theorem CounterSep.heap (h : CounterSep T n cell σ lines J H W R B P Inv Ready m) :
    (∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → ¬ J q) ∧
      ∀ b ∈ H m.dmem, ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → ¬ InRange b.1 b.2 q :=
  ⟨fun q hq ↦ (h.1 q hq).1, fun b hb q hq ↦ (h.1 q hq).2.2.2.1 b hb⟩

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
