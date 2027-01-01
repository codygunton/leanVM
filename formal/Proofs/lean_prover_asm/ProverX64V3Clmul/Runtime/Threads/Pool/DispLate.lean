import ProverX64V3Clmul.Runtime.Threads.Pool.Wake0
import ProverX64V3Clmul.Runtime.Ghost.Bound
import ProverAsm.Runtime.Late
import ProverAsm.Runtime.ThereOf
import ProverAsm.Runtime.LibcWitness.Steps
import Elf.X64.Sym.AccFrame
import Elf.X64.Sym.WalkIn

/-!
# A site's certificate on the real view of its opening (`DispatchAt.late`)

The sequential site proofs give `DispatchAt` at the opening `o` of a dispatch and the view `m` of its call of `drain`,
with the runtime at `σ`. In the real run thread 0 stands at `o`'s place and registers, but its view `d₀` of memory
is `o`'s only where no other thread writes: the workers start late, sleep and wake (`Late σ σ'` from `o`'s memory to
`d₀`, the pool's invariant), and `Pool::entry`, the generation, the site's slots and stack, the pool's words and the
GOT are as at `o` (`hK`: thread 0 is the only writer of the generation and of a closed entry word). `DispatchAt.late`:
the certificate holds again at the real opening `⟨{ o.data with dmem := d₀ }, o.pc⟩`, with the runtime at `σ'`
(`σ'.live = σ.live`) and the call's view `{ m with dmem := lateView … d₀ }`: `m`'s registers, `m`'s bytes where the
site puts them (its `priv` slots, its stack, the generation, the entry word, the started workers' parker words:
`SiteB`, `QuietOpen.same`'s exceptions), `d₀`'s elsewhere. That view is a `Late` change of `m`
(`DispatchAt.late_view`), so on every byte that no pool thread writes and the runtime does not own it is `m`'s.

`m` cannot stay: `QuietOpen.same` ties the call's view to the opening's memory off the site's own bytes, and the
thread proof uses more of it than RSP and RDI (`QuietOpen.opens`, `others`, `quiet` with `OpenKeep`'s slots and stack,
`QuietWait.enter` and `site0_q`'s `hslot` with the slots' values). Those bytes are the same in both views.

- `SiteB`, `lateView`: the site's bytes, and the view built from `m` on them and `d₀` elsewhere;
- `DispatchAt.site`, `DispatchAt.arr_notSite`: the site's bytes are off the runtime and mapped, and none is in the
  workers' array;
- `DispatchAt.of_late`: the certificate at any `Late` change `d'` of the call's memory, given `QuietOpen` there;
- `DispatchAt.late_view`: the view is a `Late` change of `m`;
- `DispatchAt.quietOpen_late`: `QuietOpen` at the real opening and the view (its first step by the read frame
  `step1Acc_agree` and the write frame `step1Acc_frame`, then `QuietOpen.others`);
- `DispatchAt.late`: the three together.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime

/-- A parker word is its handle's word past `threadParker`. -/
theorem parkerOf_eq {d : DataMem} {wp : BitVec 64} {i : Nat} :
    parkerOf d wp i = threadOf d wp i + BitVec.ofNat 64 threadParker := rfl

/-- A byte that is not data memory in a memory that maps the byte is none. -/
theorem some_of_not_none {d : DataMem} {q : BitVec 64} (h : ¬ (d.get? q).isNone = true) : (d.get? q).isSome = true := by
  cases hq : d.get? q <;> simp_all

theorem inRange_mono {a q : BitVec 64} {n N : Nat} (h : InRange a n q) (hN : n ≤ N) : InRange a N q := by
  unfold InRange at *; omega

/-- A word in another memory with the same bytes. -/
theorem wordAt_of {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, (wordOf_congr fun i hi ↦ he i hi).trans h.2⟩

theorem inP {p : BitVec 64} {k n : Nat} (hk : k + n ≤ poolBytes) :
    ∀ i < n, InRange p poolBytes (p + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
  fun i hi ↦ by unfold InRange; unfold poolBytes at *; bv_omega

/-- A byte of a worker's entry is a byte of the workers' array. -/
theorem arr_in {wp q : BitVec 64} {T i : Nat} (nw : NoWrap wp (workerBytes * T)) (hi : i < T)
    (h : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : InRange wp (workerBytes * T) q := by
  have nw' := nw
  unfold NoWrap workerBytes at nw'
  unfold InRange workerBytes at *
  bv_omega

/-- Worker `0`'s entry is apart from every other worker's. -/
theorem entry0_apart {wp : BitVec 64} {T j k : Nat} (nw : NoWrap wp (workerBytes * T)) (hk : k < workerBytes)
    (h0 : 0 < j) (hj : j < T) : ¬ InRange (wp + BitVec.ofNat 64 (workerBytes * j)) workerBytes (wp + BitVec.ofNat 64 k) := by
  have nw' := nw
  unfold NoWrap workerBytes at nw'
  unfold InRange workerBytes at *
  bv_omega

/-- The `Once` word of worker `i` is in its entry. -/
theorem once_in {wp : BitVec 64} {i k : Nat} (hk : k < 4) :
    InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes (onceAddr wp i + BitVec.ofNat 64 k) := by
  unfold onceAddr InRange workerBytes workerOnce
  bv_omega

/-- The handle of worker `i` is in its entry. -/
theorem thr_in {wp : BitVec 64} {i k : Nat} (hk : k < 8) :
    InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes (wp + BitVec.ofNat 64 (workerBytes * i) + BitVec.ofNat 64 k) := by
  unfold InRange workerBytes
  bv_omega

/-- **`Woken` reads only the workers' entries**: memories that agree on them have the same changes. -/
theorem woken_congr {T : Nat} {wp : BitVec 64} {thr : Nat → BitVec 64} {d₁ d₂ e₁ e₂ : DataMem}
    (h : Woken T wp thr d₁ d₂)
    (h₁ : ∀ i < T, ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q → e₁.get? q = d₁.get? q)
    (h₂ : ∀ i < T, ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q → e₂.get? q = d₂.get? q) :
    Woken T wp thr e₁ e₂ := by
  have once : ∀ {e d : DataMem}, (∀ i < T, ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      e.get? q = d.get? q) → ∀ i < T, (WordAt e (onceAddr wp i) 4 0 ↔ WordAt d (onceAddr wp i) 4 0) := fun he i hi ↦
    ⟨fun hw ↦ wordAt_of hw fun k hk ↦ (he i hi _ (once_in hk)).symm,
      fun hw ↦ wordAt_of hw fun k hk ↦ he i hi _ (once_in hk)⟩
  have thr : ∀ {e d : DataMem}, (∀ i < T, ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      e.get? q = d.get? q) → ∀ i < T, threadOf e wp i = threadOf d wp i := fun he i hi ↦ by
    unfold threadOf
    exact congrArg _ (wordOf_congr fun k hk ↦ he i hi _ (thr_in hk))
  intro i h0 hi
  obtain ⟨a1, a2⟩ := h i h0 hi
  refine ⟨fun hw ↦ ?_, fun hn hw ↦ ?_⟩
  · obtain ⟨b1, b2⟩ := a1 ((once h₁ i hi).1 hw)
    exact ⟨(once h₂ i hi).2 b1, (thr h₂ i hi).trans (b2.trans (thr h₁ i hi).symm)⟩
  · exact (thr h₂ i hi).trans (a2 (fun h' ↦ hn ((once h₁ i hi).2 h')) ((once h₂ i hi).1 hw))

/-- Nothing changes in the workers' entries of one memory. -/
theorem woken_refl {T : Nat} {wp : BitVec 64} {thr : Nat → BitVec 64} {d : DataMem} : Woken T wp thr d d :=
  fun _ _ _ ↦ ⟨fun h ↦ ⟨h, rfl⟩, fun h h' ↦ absurd h' h⟩

section
variable {S T : Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData} {priv : BitVec 64 → Prop}

/-- **The site's bytes of the call's view** (`QuietOpen.same`'s exceptions): its `priv` slots, `drain`'s stack with
the return address, the generation, `Pool::entry`, and the parker words of the workers that had started at the
opening `o`. The view `m` holds the site's values there, `o`'s elsewhere. -/
def SiteB (S T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop) (o : MachineState) (m : MachineData)
    (q : BitVec 64) : Prop :=
  priv q ∨ scratchRet m (S + drainFrame) q ∨ InRange (reg m .rdi) 8 q ∨
    InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
    ∃ i, 0 < i ∧ i < T ∧ WordAt o.data.dmem (onceAddr wp i) 4 0 ∧ InRange (parkerOf o.data.dmem wp i) 4 q

open Classical in
/-- **The call's view from the real opening's memory `d₀`**: `m`'s bytes on the site's (`SiteB`), `d₀`'s elsewhere. -/
noncomputable def lateView (S T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop) (o : MachineState)
    (m : MachineData) (d₀ : DataMem) : DataMem :=
  Classical.choose (exists_mem fun q ↦ if SiteB S T wp priv o m q then m.dmem.get? q else d₀.get? q)

open Classical in
theorem lateView_get {d₀ : DataMem} (q : BitVec 64) :
    (lateView S T wp priv o m d₀).get? q = if SiteB S T wp priv o m q then m.dmem.get? q else d₀.get? q :=
  Classical.choose_spec (exists_mem fun q ↦ if SiteB S T wp priv o m q then m.dmem.get? q else d₀.get? q) q

theorem lateView_site {d₀ : DataMem} {q : BitVec 64} (h : SiteB S T wp priv o m q) :
    (lateView S T wp priv o m d₀).get? q = m.dmem.get? q := by
  classical
  rw [lateView_get, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem lateView_off {d₀ : DataMem} {q : BitVec 64} (h : ¬ SiteB S T wp priv o m q) :
    (lateView S T wp priv o m d₀).get? q = d₀.get? q := by
  classical
  rw [lateView_get, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The dispatch as the certificate's `BarFix` names it (any claims' stacks). -/
abbrev dispM [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (slot priv : BitVec 64 → Prop)
    (stop : MachineState → Prop) : Disp :=
  dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem

theorem not_rtMem {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64}
    (h : ¬ RtMem σ T lines d q) : ¬ σ.own q ∧ (d.get? q).isSome :=
  ⟨fun h' ↦ h (.inl h'), some_of_not_none fun h' ↦ h (.inr (.inl h'))⟩

end

end ProverAsm.Threads.Pool

namespace ProverAsm.Runtime.DispatchAt

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads.Pool ProverAsm.Threads.X64

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData}
  {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop}

section
variable (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop)
include h

theorem two : 2 ≤ T := h.there.two

/-- The certificate's `Disp` names the array at `wp`. -/
theorem wpEq : (dispM rt S T tbs off job cell σ lines m slot priv stop).wp = wp := by
  show BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp
  rw [h.there.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte that no claim may touch is off the runtime and mapped (`BarFix.bar`). -/
theorem barred {q : BitVec 64} (hq : (dispM rt S T tbs off job cell σ lines m slot priv stop).Barred q) :
    ¬ σ.own q ∧ (m.dmem.get? q).isSome :=
  not_rtMem ((h.pool _ _).bar q hq).2.2.1

/-- A byte that no claim may write is off the runtime and mapped (`BarFix.fix`). -/
theorem fixed {q : BitVec 64} (hq : (dispM rt S T tbs off job cell σ lines m slot priv stop).Fixed q) :
    ¬ σ.own q ∧ (m.dmem.get? q).isSome :=
  not_rtMem ((h.pool _ _).fix q hq).2.1

theorem poolMem {q : BitVec 64} (hq : PoolMem (reg m .rdi) wp T m.dmem q) : ¬ σ.own q ∧ (m.dmem.get? q).isSome :=
  h.barred (.inl (.inr (.inl (by rw [h.wpEq]; exact hq))))

theorem startMem {q : BitVec 64} (hq : StartMem σ T tbs q) : ¬ σ.own q ∧ (m.dmem.get? q).isSome :=
  h.barred (.inl (.inr (.inr (.inr (.inr ⟨h.two, hq⟩)))))

theorem idMapped {q : BitVec 64} {w : Nat} (hw : w < T) (hq : InRange (tbs w + addrOf workerIdDtpoffLabel) 8 q) :
    ¬ σ.own q ∧ (m.dmem.get? q).isSome :=
  h.fixed (.inr (.inr (.inr (.inl ⟨w, hw, hq⟩))))

theorem nwArr : NoWrap wp (workerBytes * T) := (h.rtAt.2.1.2.2 _ h.there.live.2.1).2.1

/-- The workers' array is apart from the `Pool`. -/
theorem arr_pool {q : BitVec 64} (hq : InRange wp (workerBytes * T) q) : ¬ InRange (reg m .rdi) poolBytes q := by
  have hne : ((wp, workerBytes * T) : BitVec 64 × Nat) ≠ (reg m .rdi, poolBytes) := fun e ↦ by
    have := congrArg Prod.snd e
    have := h.two
    simp only [workerBytes, poolBytes] at *
    omega
  exact apart_off (live_apart h.rtAt.2.1.2.1 _ h.there.live.2.1 _ h.there.live.1 hne) h.nwArr
    (h.rtAt.2.1.2.2 _ h.there.live.1).2.1 hq

theorem arrPool {q : BitVec 64} (hq : InRange wp (workerBytes * T) q) : PoolMem (reg m .rdi) wp T m.dmem q :=
  ⟨h.two, .inr (.inl hq)⟩

theorem poolPool {q : BitVec 64} (hq : InRange (reg m .rdi) poolBytes q) : PoolMem (reg m .rdi) wp T m.dmem q :=
  ⟨h.two, .inl hq⟩

/-- A started worker's record at the opening is its record `σ.thr i`, a live block apart from the array. -/
theorem record {μ : MachineState → Nat} (hQ : QuietOpen Host.exe rt S T wp σ slot priv o m J μ) {i : Nat}
    (h0 : 0 < i) (hi : i < T) (hw : WordAt o.data.dmem (onceAddr wp i) 4 0) :
    threadOf o.data.dmem wp i = σ.thr i := by
  by_cases hm : WordAt m.dmem (onceAddr wp i) 4 0
  · exact ((hQ.woken i h0 hi).1 hm).2.trans ((h.there.live.2.2.2 i h0 hi).2.2.1 hm)
  · exact (hQ.woken i h0 hi).2 hm hw

/-- **The site's bytes are off the runtime and mapped.** -/
theorem site {μ : MachineState → Nat} (hQ : QuietOpen Host.exe rt S T wp σ slot priv o m J μ) {q : BitVec 64}
    (hq : SiteB S T wp priv o m q) : OffRt σ T tbs off lines q ∧ (m.dmem.get? q).isSome := by
  have far := fun {q} (h' : PoolMem (reg m .rdi) wp T m.dmem q) ↦ (h.there.far q (.inl h')).1
  rcases hq with hq | hq | hq | hq | ⟨i, h0, hi, hw, hq⟩
  · obtain ⟨a1, -, -, -, a5, -⟩ := h.slots (fun _ ↦ 0) m.dmem q (.inr hq)
    exact ⟨a5, a1⟩
  · exact ⟨h.loc q hq, LocalJob.mapped_at h.pre.1.2.2 hq⟩
  · have hp := h.poolPool (inRange_mono hq (by decide))
    exact ⟨far hp, (h.poolMem hp).2⟩
  · have hp := h.poolPool (BarFix.sub (k := poolEntry) hq (by decide) (by decide))
    exact ⟨far hp, (h.poolMem hp).2⟩
  · have hr := prk_rec hq
    rw [h.record hQ h0 hi hw] at hr
    have hs : StartMem σ T tbs q := .inl ⟨i, h0, hi, .inl hr⟩
    exact ⟨(h.there.far q (.inr (.inr (.inr (.inl (.inl hs)))))).1, (h.startMem hs).2⟩

/-- **No byte of the workers' array is the site's.** -/
theorem arr_notSite {μ : MachineState → Nat} (hQ : QuietOpen Host.exe rt S T wp σ slot priv o m J μ)
    {q : BitVec 64} (hq : InRange wp (workerBytes * T) q) : ¬ SiteB S T wp priv o m q := by
  rintro (h1 | h1 | h1 | h1 | ⟨i, h0, hi, hw, h1⟩)
  · obtain ⟨-, -, -, a4, -⟩ := h.slots (fun _ ↦ 0) m.dmem q (.inr h1)
    exact a4 (.inr (.inl (by rw [h.wpEq]; exact h.arrPool hq)))
  · exact (h.there.far q (.inl (h.arrPool hq))).2 h1
  · exact h.arr_pool hq (inRange_mono h1 (by decide))
  · exact h.arr_pool hq (BarFix.sub (k := poolEntry) h1 (by decide) (by decide))
  · have hr := prk_rec h1
    rw [h.record hQ h0 hi hw] at hr
    obtain ⟨l1, l2, -, -⟩ := h.there.live.2.2.2 i h0 hi
    exact apart_off (live_apart h.rtAt.2.1.2.1 _ l1 _ h.there.live.2.1 l2) (h.rtAt.2.1.2.2 _ l1).2.1 h.nwArr hr hq

/-- The workers' entries, each in the array. -/
theorem entry_arr {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : InRange wp (workerBytes * T) q :=
  arr_in h.nwArr hi hq

/-- **A worker's `WORKER_ID` word (`0 < w`) is none of the site's bytes.** -/
theorem id_notSite {μ : MachineState → Nat} (hQ : QuietOpen Host.exe rt S T wp σ slot priv o m J μ)
    {w : Nat} (h0 : 0 < w) (hw : w < T) {q : BitVec 64} (hq : InRange (tbs w + addrOf workerIdDtpoffLabel) 8 q) :
    ¬ SiteB S T wp priv o m q := by
  have hl : LateMem σ T tbs q := .inr ⟨w, h0, hw, hq⟩
  rintro (h1 | h1 | h1 | h1 | ⟨i, h0', hi, hw', h1⟩)
  · obtain ⟨-, -, a3, -⟩ := h.slots (fun _ ↦ 0) m.dmem q (.inr h1)
    exact a3 (.inr ⟨h.there.ids, w, hw, hq⟩)
  · exact (h.there.far q (.inr (.inr (.inr (.inl hl))))).2 h1
  · exact (h.there.late h.two q hl).1 (inRange_mono h1 (by decide))
  · exact (h.there.late h.two q hl).1 (BarFix.sub (k := poolEntry) h1 (by decide) (by decide))
  · have hr := prk_rec h1
    rw [h.record hQ h0' hi hw'] at hr
    exact (h.there.start h.two).2.1.1 q (.inl ⟨i, h0', hi, .inl hr⟩) w hw hq

end

/-! ## The certificate at a later memory of the call -/

section
variable (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop)
  {d' : DataMem} (hL : Late rt T wp tbs σ m.dmem σ' d')
include h hL

omit h in
theorem offRt' {q : BitVec 64} (ho : OffRt σ T tbs off lines q) (hm : (m.dmem.get? q).isSome) :
    OffRt σ' T tbs off lines q :=
  ⟨fun h' ↦ (hL.own q h').elim ho.1 fun hn ↦ not_isSome hn hm, ho.2⟩

omit h in
theorem rtMem' {q : BitVec 64} (hq : ¬ RtMem σ T lines m.dmem q) : ¬ RtMem σ' T lines d' q := by
  obtain ⟨ho, hm⟩ := not_rtMem hq
  rintro (h1 | h1 | h1)
  · exact (hL.own q h1).elim ho fun hn ↦ not_isSome hn hm
  · exact not_isSome h1 (hL.mapped hm ho)
  · exact hq (.inr (.inr h1))

omit h in
theorem lateMem_iff {q : BitVec 64} : LateMem σ' T tbs q ↔ LateMem σ T tbs q :=
  ⟨lateMem_same hL.threads, lateMem_same ⟨hL.threads.1.symm, hL.threads.2.symm⟩⟩

omit h in
theorem startMem_iff {q : BitVec 64} : StartMem σ' T tbs q ↔ StartMem σ T tbs q := by
  unfold StartMem; rw [hL.threads.2]

omit h in
/-- A byte in no worker's entry but worker `0`'s, of no thread's start, the runtime's or unmapped is as it was. -/
theorem eq_of {q : BitVec 64} (ho : ¬ σ.own q) (hm : (m.dmem.get? q).isSome) (hl : ¬ LateMem σ T tbs q)
    (ha : ∀ i, 0 < i → i < T → ¬ InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) :
    d'.get? q = m.dmem.get? q :=
  hL.eq hm ho fun h' ↦ h'.elim hl fun ⟨i, h0, hi, h1⟩ ↦ ha i h0 hi h1

/-- A byte of the `Pool`. -/
theorem eq_pool {q : BitVec 64} (hq : InRange (reg m .rdi) poolBytes q) : d'.get? q = m.dmem.get? q := by
  have hp := h.poolPool hq
  exact eq_of hL (h.poolMem hp).1 (h.poolMem hp).2 (fun hl ↦ (h.there.late h.two q hl).1 hq)
    fun _ _ hi h1 ↦ h.arr_pool (h.entry_arr hi h1) hq

/-- A byte of the statics a dispatch reads, or of `GLOBAL_PANIC_COUNT`. -/
theorem eq_stat {q : BitVec 64} (hq : DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q) :
    d'.get? q = m.dmem.get? q := by
  have hf : (dispM rt S T tbs off job cell σ lines m slot priv stop).Fixed q :=
    hq.elim (fun h1 ↦ .inl h1) fun h1 ↦ .inr (.inr (.inl h1))
  refine eq_of hL (h.fixed hf).1 (h.fixed hf).2 (fun hl ↦ ?_) fun _ _ hi h1 ↦ ?_
  · have := h.there.late h.two q hl
    exact hq.elim this.2.2.1 this.2.2.2
  · have := h.there.apart q (h.arrPool (h.entry_arr hi h1))
    exact hq.elim this.1 this.2

/-- A read-only word of the threads' code. -/
theorem eq_ro {q : BitVec 64} (hq : ThreadRo q) : d'.get? q = m.dmem.get? q := by
  have hf : (dispM rt S T tbs off job cell σ lines m slot priv stop).Fixed q := .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.two, hq⟩))))))
  exact eq_of hL (h.fixed hf).1 (h.fixed hf).2 (h.there.ro q hq).2 fun _ _ hi h1 ↦
    (h.there.ro q hq).1 (h.arrPool (h.entry_arr hi h1))

/-- A byte of `drain`'s stack with its return address. -/
theorem eq_scr {q : BitVec 64} (hq : scratchRet m (S + drainFrame) q) : d'.get? q = m.dmem.get? q :=
  eq_of hL (h.loc q hq).1 (LocalJob.mapped_at h.pre.1.2.2 hq)
    (fun hl ↦ (h.there.far q (.inr (.inr (.inr (.inl hl))))).2 hq)
    fun _ _ hi h1 ↦ (h.there.far q (.inl (h.arrPool (h.entry_arr hi h1)))).2 hq

/-- A slot of the site. -/
theorem eq_slot {q : BitVec 64} (hq : slot q ∨ priv q) : d'.get? q = m.dmem.get? q := by
  obtain ⟨a1, -, a3, a4, a5, -⟩ := h.slots (fun _ ↦ 0) m.dmem q hq
  refine eq_of hL a5.1 a1 (fun hl ↦ ?_) fun _ _ hi h1 ↦
    a4 (.inr (.inl (by rw [h.wpEq]; exact h.arrPool (h.entry_arr hi h1))))
  rcases hl with hs | ⟨w, _, hw, h1⟩
  · exact a4 (.inr (.inr (.inr (.inr ⟨h.two, hs⟩))))
  · exact a3 (.inr ⟨h.there.ids, w, hw, h1⟩)

/-- A word of the job's vtable. -/
theorem eq_vt {q : BitVec 64} (hq : InRange (job.vtable + BitVec.ofNat 64 vtableCall) 8 q) :
    d'.get? q = m.dmem.get? q := by
  obtain ⟨v1, -, -, v4, v5⟩ := h.there.vtable q hq
  exact eq_of hL v1 (h.fixed (.inr (.inl hq))).2 v5 fun _ _ hi h1 ↦ v4 (h.arrPool (h.entry_arr hi h1))

/-- Worker `0`'s entry of the array. -/
theorem eq_entry0 {k : Nat} (hk : k < workerBytes) :
    d'.get? (wp + BitVec.ofNat 64 k) = m.dmem.get? (wp + BitVec.ofNat 64 k) := by
  have h0T : 0 < T := by have := h.two; omega
  have ha : InRange wp (workerBytes * T) (wp + BitVec.ofNat 64 k) :=
    h.entry_arr h0T (by simpa using LocalJob.inRange_add0 (a := wp) hk (by decide))
  have hp := h.arrPool ha
  exact eq_of hL (h.poolMem hp).1 (h.poolMem hp).2 (fun hl ↦ (h.there.late h.two _ hl).2.1 ha)
    fun j h0 hj ↦ entry0_apart h.nwArr hk h0 hj

/-- A word of the `Pool` as it was. -/
theorem wordP {k n v : Nat} (hk : k + n ≤ poolBytes)
    (hw : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 k) n v) : WordAt d' (reg m .rdi + BitVec.ofNat 64 k) n v :=
  wordAt_of hw fun i hi ↦ h.eq_pool hL (inP hk i hi)

/-- **A worker that has started in `d'`** had started in `m` with the same handle, or has its record `σ.thr i`. -/
theorem st' (i : Nat) (hi : i < T) (hw : WordAt d' (onceAddr wp i) 4 0) :
    (WordAt m.dmem (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf m.dmem wp i) ∨
      (0 < i ∧ threadOf d' wp i = σ.thr i) := by
  by_cases h0 : 0 < i
  · by_cases hd : WordAt m.dmem (onceAddr wp i) 4 0
    · exact .inl ⟨hd, ((hL.woken i h0 hi).1 hd).2⟩
    · exact .inr ⟨h0, (hL.woken i h0 hi).2 hd hw⟩
  · obtain rfl : i = 0 := by omega
    have e : ∀ k < workerBytes, d'.get? (wp + BitVec.ofNat 64 k) = m.dmem.get? (wp + BitVec.ofNat 64 k) :=
      fun k hk ↦ h.eq_entry0 hL hk
    refine .inl ⟨wordAt_of hw fun k hk ↦ ?_, ?_⟩
    · have := e (8 + k) (by unfold workerBytes; omega)
      rw [show onceAddr wp 0 + BitVec.ofNat 64 k = wp + BitVec.ofNat 64 (8 + k) by
        unfold onceAddr workerOnce workerBytes; bv_omega]
      exact this.symm
    · unfold threadOf
      refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
      rw [show wp + BitVec.ofNat 64 (workerBytes * 0) + BitVec.ofNat 64 j = wp + BitVec.ofNat 64 j by simp]
      exact e j (by unfold workerBytes; omega)

/-- **The pool's memory in `d'`** is `m`'s, or a late worker's record. -/
theorem grow {q : BitVec 64} (hq : PoolMem (reg m .rdi) wp T d' q) :
    PoolMem (reg m .rdi) wp T m.dmem q ∨ StartMem σ T tbs q := by
  rcases hq with ⟨-, hq | hq | ⟨i, hi, hw, hq⟩⟩
  · exact .inl (h.poolPool hq)
  · exact .inl (h.arrPool hq)
  · replace hq : InRange (parkerOf d' wp i) 4 q := hq
    rcases h.st' hL i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [parkerOf_eq, s2, ← parkerOf_eq] at hq
      exact .inl ⟨h.two, .inr (.inr ⟨i, hi, s1, hq⟩)⟩
    · have hr := prk_rec hq
      rw [s2] at hr
      exact .inr (.inl ⟨i, s1, hi, .inl hr⟩)

theorem poolMem_off {q : BitVec 64} (hq : PoolMem (reg m .rdi) wp T d' q) :
    OffRt σ T tbs off lines q ∧ ¬ scratchRet m (S + drainFrame) q ∧ ¬ DispatchStatics cell q ∧
      ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧ (m.dmem.get? q).isSome ∧ ¬ ThreadRo q := by
  rcases h.grow hL hq with hp | hs
  · have := h.there.far q (.inl hp)
    exact ⟨this.1, this.2, (h.there.apart q hp).1, (h.there.apart q hp).2, (h.poolMem hp).2,
      fun hr ↦ (h.there.ro q hr).1 hp⟩
  · have hl : LateMem σ T tbs q := .inl hs
    have := h.there.far q (.inr (.inr (.inr (.inl hl))))
    have hlo := h.there.late h.two q hl
    exact ⟨this.1, this.2, hlo.2.2.1, hlo.2.2.2, (h.startMem hs).2, fun hr ↦ (h.there.ro q hr).2 hl⟩

/-- **`PoolThere` at the later memory.** -/
theorem there' : PoolThere S T tbs off cell σ' lines job wp { m with dmem := d' } := by
  have L := h.there.live
  have thr : σ'.thr = σ.thr := hL.threads.2
  have rcd : ∀ i < T, WordAt d' (onceAddr wp i) 4 0 → (threadOf d' wp i, threadBytes) ∈ σ.live ∧
      (threadOf d' wp i, threadBytes) ≠ (wp, workerBytes * T) := fun i hi hw ↦ by
    rcases h.st' hL i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s2]; exact L.2.2.1 i hi s1
    · rw [s2]; exact ⟨(L.2.2.2 i s1 hi).1, (L.2.2.2 i s1 hi).2.1⟩
  have far := h.there.far
  refine ⟨h.two, h.there.align, ⟨h.wordP hL (by decide) h.there.array.1, h.wordP hL (by decide) h.there.array.2⟩,
    ⟨hL.live ▸ L.1, hL.live ▸ L.2.1, fun i hi hw ↦ hL.live ▸ rcd i hi hw, fun i h0 hi ↦ ?_⟩,
    fun _ ↦ ⟨fun q hq ↦ ?_, ?_, ?_⟩, fun i h0 hi ↦ by rw [hL.threads.1]; exact h.there.made i h0 hi,
    fun w hw q hq ↦ ?_, hL.ids h.there.vals, fun q hq ↦ ?_, fun q hq ↦ ?_, fun _ q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩
  · -- `PoolLive`'s last clause
    obtain ⟨l1, l2, -, l4⟩ := L.2.2.2 i h0 hi
    refine ⟨by rw [thr, hL.live]; exact l1, by rw [thr]; exact l2, fun hw ↦ ?_, by rw [thr]; exact l4⟩
    rw [thr]
    rcases h.st' hL i hi hw with ⟨s1, s2⟩ | ⟨-, s2⟩
    · exact s2.trans ((L.2.2.2 i h0 hi).2.2.1 s1)
    · exact s2
  · -- `StartReady`: mapped
    rcases hq with hs | hr
    · have hs' := (startMem_iff hL).1 hs
      exact hL.mapped (h.startMem hs').2 (h.startMem hs').1
    · have hf : (dispM rt S T tbs off job cell σ lines m slot priv stop).Fixed q :=
        .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.two, hr⟩))))))
      exact hL.mapped (h.fixed hf).2 (h.fixed hf).1
  · -- `StartApart`
    obtain ⟨a1, a2⟩ := (h.there.start h.two).2.1
    exact ⟨fun q hq ↦ a1 q ((startMem_iff hL).1 hq), a2⟩
  · -- `ThreadImage`
    obtain ⟨t1, t2, t3, t4⟩ := (h.there.start h.two).2.2
    have ro : ∀ {a : BitVec 64} {n N v : Nat} {b : BitVec 64} (k : Nat), WordAt m.dmem (b + BitVec.ofNat 64 k) n v →
        k + n ≤ N → N ≤ 2 ^ 32 → (∀ q, InRange b N q → ThreadRo q) → a = b + BitVec.ofNat 64 k →
        WordAt d' a n v := fun k hw hk hN hb ha ↦ by
      subst ha
      exact wordAt_of hw fun i hi ↦ h.eq_ro hL (hb _ (BarFix.sub (by simpa using LocalJob.inRange_add0 hi (by omega)) hk hN))
    refine ⟨fun l hl ↦ ro 0 (by simpa using t1 l hl) (by simp) (by decide)
      (fun q hq ↦ .inl (.inl ⟨l, hl, hq⟩)) (by simp), ro 24 t2 (by decide) (by decide)
      (fun q hq ↦ .inl (.inr (.inl hq))) rfl, ro 32 t3 (by decide) (by decide) (fun q hq ↦ .inl (.inr (.inr hq))) rfl,
      fun l hl ↦ ro 8 (t4 l hl) (by decide) (by decide) (fun q hq ↦ .inr ⟨l, hl, hq⟩) rfl⟩
  · -- `WorkerIdsOk`
    obtain ⟨i1, i2, i3, i4, i5⟩ := h.there.ids w hw q hq
    exact ⟨offRt' hL i1 i2, hL.mapped i2 i1.1, i3, i4, i5⟩
  · -- `far`
    rcases hq with hq | hq | hq | hq | hq
    · obtain ⟨a1, a2, -, -, a5, -⟩ := h.poolMem_off hL hq
      exact ⟨offRt' hL a1 a5, a2⟩
    · have := far q (.inr (.inl hq))
      exact ⟨offRt' hL this.1 (h.fixed (.inl hq)).2, this.2⟩
    · have := far q (.inr (.inr (.inl hq)))
      exact ⟨offRt' hL this.1 (h.fixed (.inr (.inr (.inl hq)))).2, this.2⟩
    · have hl := (lateMem_iff hL).1 hq
      have := far q (.inr (.inr (.inr (.inl hl))))
      have hm : (m.dmem.get? q).isSome := by
        rcases hl with hs | ⟨w, _, hw, h1⟩
        · exact (h.startMem hs).2
        · exact (h.idMapped hw h1).2
      exact ⟨offRt' hL this.1 hm, this.2⟩
    · have := far q (.inr (.inr (.inr (.inr hq))))
      exact ⟨offRt' hL this.1 (h.fixed (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h.two, hq⟩)))))))).2, this.2⟩
  · -- `apart`
    obtain ⟨-, -, a3, a4, -⟩ := h.poolMem_off hL hq
    exact ⟨a3, a4⟩
  · -- `late`
    exact h.there.late h.two q ((lateMem_iff hL).1 hq)
  · -- `ro`
    exact ⟨fun hp ↦ (h.poolMem_off hL hp).2.2.2.2.2 hq, fun hl ↦ (h.there.ro q hq).2 ((lateMem_iff hL).1 hl)⟩
  · -- `vtable`
    obtain ⟨v1, v2, v3, -, v5⟩ := h.there.vtable q hq
    refine ⟨fun ho ↦ (hL.own q ho).elim v1 fun hn ↦ not_isSome hn (h.fixed (.inr (.inl hq))).2, v2, v3,
      fun hp ↦ ?_, fun hl ↦ v5 ((lateMem_iff hL).1 hl)⟩
    rcases h.grow hL hp with hp | hs
    · exact (h.there.vtable q hq).2.2.2.1 hp
    · exact v5 (.inl hs)

/-- `drain`'s precondition at the later memory. -/
theorem pre' : DrainPre S T job cell 0 0 { m with dmem := d' } := by
  obtain ⟨⟨s1, s2, s3⟩, a2, ⟨perf, eff, t1, t2, t3, t4, t5⟩, a4, a5, ⟨j1, j2, j3, j4, v1, v2⟩, a7, a8, a9⟩ := h.pre
  have inT : ∀ {k n : Nat}, k + n ≤ topoBytes → ∀ i < n,
      InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun hk i hi ↦ by unfold InRange; unfold topoBytes at *; bv_omega
  have wT : ∀ {k n v : Nat}, k + n ≤ topoBytes → WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 k) n v →
      WordAt d' (addrOf topologyLabel + BitVec.ofNat 64 k) n v :=
    fun hk hw ↦ wordAt_of hw fun i hi ↦ h.eq_stat hL (.inl (.inl (inT hk i hi)))
  refine ⟨⟨s1, s2, fun i hi ↦ ?_⟩, a2, ⟨perf, eff, by simpa using wT (k := 0) (by decide) (by simpa using t1),
    wT (k := 8) (by decide) t2, wT (k := 16) (by decide) t3, t4, t5⟩, a4, h.wordP hL (by decide) a5,
    ⟨j1, h.wordP hL (by decide) j2, ?_, ?_, ?_, v2⟩, ?_, a8, a9⟩
  · have hq : scratchRet m (S + drainFrame) (rspOf m - BitVec.ofNat 64 (S + drainFrame) + BitVec.ofNat 64 i) :=
      inRange_ofNat hi (by omega)
    exact hL.mapped (s3 i hi) (h.loc _ hq).1
  · exact h.wordP hL (k := poolJob + 8) (n := 8) (by decide) j3
  · exact h.wordP hL (k := poolJob + 16) (n := 8) (by decide) j4
  · exact wordAt_of v1 fun i hi ↦ h.eq_vt hL (inRange_ofNat hi (by decide))
  · exact wordAt_of a7 fun i hi ↦ h.eq_stat hL (.inl (.inr (.inr (inRange_ofNat hi (by decide)))))

/-- The later dispatch's pool bytes are the certificate's (the handles of late workers are their records,
`StartMem`). -/
theorem poolBar' {q : BitVec 64}
    (hq : (dispM rt S T tbs off job cell σ' lines { m with dmem := d' } slot priv stop).PoolBar q) :
    (dispM rt S T tbs off job cell σ lines m slot priv stop).PoolBar q := by
  have hwp' : (dispM rt S T tbs off job cell σ' lines { m with dmem := d' } slot priv stop).wp = wp := by
    show BitVec.ofNat 64 (wordOf d' (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp
    rw [(h.wordP hL (by decide) h.there.array.1).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hst : StartMem σ T tbs q → (dispM rt S T tbs off job cell σ lines m slot priv stop).PoolBar q :=
    fun hs ↦ .inr (.inr (.inr (.inr ⟨h.two, hs⟩)))
  rcases hq with hq | hq | ⟨i, hi, h0, hw, hq⟩ | hq | ⟨-, hq⟩
  · exact .inl hq
  · rw [hwp'] at hq
    rcases h.grow hL hq with hp | hs
    · exact .inr (.inl (by rw [h.wpEq]; exact hp))
    · exact hst hs
  · rw [hwp'] at hw hq
    replace hq : InRange (threadOf d' wp i) threadBytes q := hq
    rcases h.st' hL i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s2] at hq
      exact .inr (.inr (.inl ⟨i, hi, h0, by rw [h.wpEq]; exact s1, by rw [h.wpEq]; exact hq⟩))
    · rw [s2] at hq
      exact hst (.inl ⟨i, s1, hi, .inl hq⟩)
  · exact .inr (.inr (.inr (.inl hq)))
  · exact hst ((startMem_iff hL).1 hq)

omit hL in
theorem id' {q : BitVec 64} (hq : (dispM rt S T tbs off job cell σ' lines { m with dmem := d' } slot priv stop).Id q) :
    (dispM rt S T tbs off job cell σ lines m slot priv stop).Id q :=
  hq.imp id fun ⟨_, w⟩ ↦ ⟨h.there.ids, w⟩

/-- **The certificate at a `Late` change `d'` of the call's memory**, given the site's walk from the opening `o'`
to that call (`QuietOpen`). -/
theorem of_late {o' : MachineState} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ' slot priv o' { m with dmem := d' } J μ) :
    DispatchAt rt S T tbs off job cell σ' lines wp o' { m with dmem := d' } slot priv out J I stop := by
  have cells : ∀ q, LateFree σ wp T tbs q → ∀ i < T, ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q := by
    rintro q (hl | ⟨j, _, hj, h1⟩) i hi hc
    · exact (h.there.far q (.inr (.inr (.inr (.inl hl))))).1.2.2 i hi (.inl hc)
    · exact (h.there.far q (.inl (h.arrPool (h.entry_arr hj h1)))).1.2.2 i hi (.inl hc)
  refine ⟨h.pre' hL, h.cellEq, hL.rt, Late.tls h.rtAt h.tls cells hL, h.cells,
    fun q hq ↦ offRt' hL (h.loc q hq) (LocalJob.mapped_at h.pre.1.2.2 hq), h.there' hL, h.room,
    h.wordP hL (by decide) h.entry0, h.wordP hL (by decide) h.exited0, ⟨μ, hQ⟩, ?_, h.stops,
    fun stk mem q hq ↦ ?_, fun stk mem ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun l hl hne q hq hb ↦ ?_⟩⟩
  · -- `QuietWait` with the later view: the slots and the return address are as they were
    obtain ⟨e1, e2, e3, e4⟩ := h.quiet
    refine ⟨fun st₀ st hJ hpc hsp hdi hret hsp' hcs hdf hsl hc ho ↦ e1 st₀ st hJ hpc hsp hdi
      (hret.trans (LibcWitness.retOf_congr rfl fun q hq ↦ h.eq_scr hL (BarFix.ret h.pre.1 hq).1)) hsp' hcs hdf
      (fun q hq ↦ (hsl q hq).trans (h.eq_slot hL (.inl hq))) hc ho, e2, e3, e4⟩
  · -- `SlotsOk`
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.slots stk mem q hq
    exact ⟨hL.mapped a1 a5.1, a2, fun hi ↦ a3 (h.id' (d' := d') (σ' := σ') hi), fun hp ↦ a4 (h.poolBar' hL hp), offRt' hL a5 a1, a6⟩
  · -- `BarFix.bar`
    have hb : (dispM rt S T tbs off job cell σ lines m slot priv stop).Barred q :=
      hq.imp (h.poolBar' hL) id
    obtain ⟨b1, b2, b3, b4⟩ := (h.pool (fun _ ↦ 0) m.dmem).bar q hb
    exact ⟨b1, fun hi ↦ b2 (h.id' (d' := d') (σ' := σ') hi), rtMem' hL b3, b4⟩
  · -- `BarFix.fix`
    obtain ⟨b1, b2, b3⟩ := (h.pool (fun _ ↦ 0) m.dmem).fix q hq
    exact ⟨b1, rtMem' hL b2, b3⟩
  · exact (h.pool (fun _ ↦ 0) m.dmem).got l hl hne q hq (hb.imp (h.poolBar' hL) id)

end

/-! ## The real opening -/

section
variable (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop)
  {μ : MachineState → Nat} (hQ : QuietOpen Host.exe rt S T wp σ slot priv o m J μ)
  {d₀ : DataMem} (hl : Late rt T wp tbs σ o.data.dmem σ' d₀)
include h hQ hl

omit hl in
theorem arr_eq {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) :
    (lateView S T wp priv o m d₀).get? q = d₀.get? q :=
  lateView_off (h.arr_notSite hQ (h.entry_arr hi hq))

omit hl in
theorem arr_same {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : m.dmem.get? q = o.data.dmem.get? q := by
  have hn := h.arr_notSite hQ (h.entry_arr hi hq)
  exact hQ.same q (fun h1 ↦ hn (.inl h1)) (fun h1 ↦ hn (.inr (.inl h1)))
    (fun h1 ↦ hn (.inr (.inr (.inl h1)))) (fun h1 ↦ hn (.inr (.inr (.inr (.inl h1))))) fun i h0 hi hw h1 ↦
      hn (.inr (.inr (.inr (.inr ⟨i, h0, hi, hw, h1⟩))))

omit h hl in
theorem same_off {q : BitVec 64} (hn : ¬ SiteB S T wp priv o m q) : m.dmem.get? q = o.data.dmem.get? q :=
  hQ.same q (fun h1 ↦ hn (.inl h1)) (fun h1 ↦ hn (.inr (.inl h1))) (fun h1 ↦ hn (.inr (.inr (.inl h1))))
    (fun h1 ↦ hn (.inr (.inr (.inr (.inl h1))))) fun i h0 hi hw h1 ↦ hn (.inr (.inr (.inr (.inr ⟨i, h0, hi, hw, h1⟩))))

/-- **The view is a `Late` change of the call's memory `m`.** -/
theorem late_view : Late rt T wp tbs σ m.dmem σ' (lateView S T wp priv o m d₀) := by
  have site := fun {q} (hq : SiteB S T wp priv o m q) ↦ h.site hQ hq
  have mo : ∀ q, (m.dmem.get? q).isSome → (o.data.dmem.get? q).isSome := hQ.mapped
  refine ⟨rtAt_congr hl.rt (fun q ho ↦ ?_) (fun b hb q hq ↦ ?_) (fun l hl' i hi ↦ ?_), hl.live, hl.threads,
    fun q ho ↦ (hl.own q ho).imp_right fun hn ↦ isNone_of fun hm ↦ not_isSome hn (mo q hm),
    fun q ho hm ↦ ?_, fun q hq ↦ ?_, fun q hh hn ↦ ?_, ?_, fun hi ↦ ?_⟩
  · by_cases hs : SiteB S T wp priv o m q
    · obtain ⟨⟨o1, -⟩, hm⟩ := site hs
      exact ((hl.own q ho).elim o1 fun hn ↦ not_isSome hn (mo q hm)).elim
    · exact lateView_off hs
  · by_cases hs : SiteB S T wp priv o m q
    · rw [lateView_site hs]; exact (site hs).2
    · rw [lateView_off hs]; exact live_mapped hl.rt hb hq
  · have hn : ¬ SiteB S T wp priv o m (gotAddr l + BitVec.ofNat 64 i) := fun hs ↦
      (site hs).1.2.1 l hl' i hi (BarFix.self _)
    exact lateView_off hn
  · by_cases hs : SiteB S T wp priv o m q
    · rw [lateView_site hs]; exact hm
    · rw [lateView_off hs]; exact hl.kept q ho (mo q hm)
  · by_cases hs : SiteB S T wp priv o m q
    · rw [lateView_site hs]
    · rw [lateView_off hs, same_off hQ hs]
      refine hl.same q fun h' ↦ hq (h'.imp id fun h' ↦ h'.imp id fun hn ↦ isNone_of fun hm ↦ ?_)
      exact not_isSome hn (mo q hm)
  · by_cases hs : SiteB S T wp priv o m q
    · exact absurd (site hs).2 (not_isSome hn)
    · rw [lateView_off hs]
      exact hl.hole q hh (by rw [← same_off hQ hs]; exact hn)
  · exact woken_congr hl.woken (fun i hi q hq ↦ h.arr_same hQ hi hq) fun i hi q hq ↦ h.arr_eq hQ hi hq
  · -- the workers' numbers: through the opening's memory
    have ido : ∀ {w : Nat}, 0 < w → w < T → ∀ k < 8,
        m.dmem.get? (tbs w + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 k) =
          o.data.dmem.get? (tbs w + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 k) ∧
        (lateView S T wp priv o m d₀).get? (tbs w + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 k) =
          d₀.get? (tbs w + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 k) := fun h0 hw k hk ↦ by
      have hn := h.id_notSite hQ h0 hw (inRange_ofNat hk (by decide))
      exact ⟨same_off hQ hn, lateView_off hn⟩
    have onc : ∀ {d e : DataMem}, (∀ i < T, ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
        e.get? q = d.get? q) → ∀ i < T, (WordAt e (onceAddr wp i) 4 0 ↔ WordAt d (onceAddr wp i) 4 0) := fun he i hi ↦
      ⟨fun hw ↦ wordAt_of hw fun k hk ↦ (he i hi _ (once_in hk)).symm,
        fun hw ↦ wordAt_of hw fun k hk ↦ he i hi _ (once_in hk)⟩
    have hio : WorkerIdsSet T wp tbs o.data.dmem := fun w h0 hw hon ↦
      wordAt_of (hi w h0 hw ((onc (fun i hi q hq ↦ h.arr_same hQ hi hq) w hw).2 hon))
        fun k hk ↦ ((ido h0 hw k hk).1).symm
    have hi' := hl.ids hio
    exact fun w h0 hw hon ↦ wordAt_of (hi' w h0 hw ((onc (fun i hi q hq ↦ h.arr_eq hQ hi hq) w hw).1 hon))
      fun k hk ↦ (ido h0 hw k hk).2

/-- **The site's walk from the real opening**, with the runtime at `σ'` and the view `lateView`, when the
opening's memory `d₀` agrees with `o`'s on what no other thread writes while the site opens (`OpenKeep`), on
`Pool::entry` and on the word above the return address. -/
theorem quietOpen_late
    (hK : ∀ q, OpenKeep S slot priv m q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
      InRange (rspOf m + 8#64) 8 q → d₀.get? q = o.data.dmem.get? q) :
    QuietOpen Host.exe rt S T wp σ' slot priv ⟨{ o.data with dmem := d₀ }, o.pc⟩
      { m with dmem := lateView S T wp priv o m d₀ } J μ := by
  have thr : σ'.thr = σ.thr := hl.threads.2
  have E := fun q ↦ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
  have mo : ∀ q, (m.dmem.get? q).isSome → (o.data.dmem.get? q).isSome := hQ.mapped
  have hE : ∀ i < 8, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8
      (reg m .rdi + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := fun i hi ↦ inRange_ofNat hi (by decide)
  refine ⟨?_, ?_, fun q h1 h2 h3 h4 h5 ↦ ?_, fun q hq ↦ ?_, ?_, fun st d hJ hO ↦ ?_, fun st hJ ↦ hQ.quiet st hJ,
    fun st hJ hpc hsp hdi ↦ ?_⟩
  · obtain ⟨v, hv, hw⟩ := hQ.shut
    exact ⟨v, hv, wordAt_of hw fun i hi ↦ hK _ (.inr (.inl (hE i hi)))⟩
  · -- the opening's store: `o`'s step from `d₀`, by the read and write frames, then `others`
    have h1 := Sym.step1Acc_iff.mpr hQ.opens
    have h2 := step1Acc_frame h1
    have hag : Ag (fun _ ↦ False) (InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8) o.data.dmem d₀ :=
      fun q hq ↦ (hK q (.inr (.inl (hq.elim False.elim id)))).symm
    have h3 := step1Acc_frame (step1Acc_agree (m := o.data) (pc := o.pc) hag h2)
    refine Sym.step1Acc_iff.mp (Kraken.Effects.AllAcc.post ?_ h3)
    rintro st ⟨⟨m₁, ⟨⟨hz, hJ₁⟩, hso⟩, hag₁, hst⟩, hso'⟩
    have hb : ∀ q, (InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨ d₀.get? q = o.data.dmem.get? q) →
        st.data.dmem.get? q = m₁.dmem.get? q := by
      rintro q (hq | hq)
      · exact (hag₁ q (.inr hq)).symm
      · by_cases he : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
        · exact (hag₁ q (.inr he)).symm
        · rw [hso' q he, hso q he]; exact hq
    have hwo : ∀ q, ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q →
        m₁.dmem.get? q = o.data.dmem.get? q ∧ st.data.dmem.get? q = d₀.get? q := fun q he ↦ ⟨hso q he, hso' q he⟩
    refine ⟨wordAt_of hz fun i hi ↦ hb _ (.inl (hE i hi)), ?_⟩
    have eq : (⟨{ m₁ with dmem := st.data.dmem }, st.pc⟩ : MachineState) = st := by rw [← hst]
    rw [← eq]
    refine (hQ.others ⟨m₁, st.pc⟩ st.data.dmem hJ₁ ⟨fun q hq ↦ hb q (.inr (hK q (.inl hq))), fun q hq hm ↦ ?_, ?_⟩).1
    · -- the pool's bytes, the array's, the records' and the word above the return address stay mapped
      by_cases he : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
      · rw [← hag₁ q (.inr he)]; exact hm
      · obtain ⟨w1, w2⟩ := hwo q he
        rw [w1] at hm
        rw [w2]
        rcases hq with hq | hq | ⟨i, h0, hi, hq⟩ | hq
        · exact hl.kept q (h.poolMem (h.poolPool hq)).1 hm
        · exact hl.kept q (h.poolMem (h.arrPool hq)).1 hm
        · exact hl.kept q (h.startMem (.inl ⟨i, h0, hi, .inl hq⟩)).1 hm
        · rw [hK q (.inr (.inr hq))]; exact hm
    · -- the workers' entries change as from `o` to `d₀`
      have harr : ∀ i < T, ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
          ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q := fun i hi q hq he ↦
        h.arr_pool (h.entry_arr hi hq) (BarFix.sub (k := poolEntry) he (by decide) (by decide))
      exact woken_congr hl.woken (fun i hi q hq ↦ (hwo q (harr i hi q hq)).1) fun i hi q hq ↦ (hwo q (harr i hi q hq)).2
  · -- `same`: off the site's bytes of `o`, which are those of the real opening
    refine lateView_off fun hs ↦ ?_
    rcases hs with hs | hs | hs | hs | ⟨i, h0, hi, hw, hq⟩
    · exact h1 hs
    · exact h2 hs
    · exact h3 hs
    · exact h4 hs
    · obtain ⟨hw', hth⟩ := (hl.woken i h0 hi).1 hw
      refine h5 i h0 hi hw' ?_
      show InRange (parkerOf d₀ wp i) 4 q
      rw [parkerOf_eq, hth, ← parkerOf_eq]
      exact hq
  · -- `mapped`
    by_cases hs : SiteB S T wp priv o m q
    · rw [lateView_site hs] at hq
      exact hl.kept q (h.site hQ hs).1.1 (mo q hq)
    · rwa [lateView_off hs] at hq
  · -- `woken`: the view's entries are the real opening's
    exact woken_congr woken_refl (fun i hi q hq ↦ h.arr_eq hQ hi hq) fun _ _ _ _ ↦ rfl
  · rw [thr] at hO
    exact hQ.others st d hJ hO
  · -- `last`: the site's bytes of the view are `m`'s
    obtain ⟨hdf, he⟩ := hQ.last st hJ hpc hsp hdi
    refine ⟨hdf, fun q hq ↦ (he q hq).trans (lateView_site ?_).symm⟩
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl (BarFix.ret h.pre.1 hq).1)
    · exact .inr (.inr (.inl hq))

end

/-- **`DispatchAt.late`: a site's certificate at the real opening.** From `DispatchAt` at the sequential opening
`o` and call `m` with the runtime at `σ`, a `Late` change of `o`'s memory to thread 0's real view `d₀` (the pool's
threads started, slept and woke; the runtime at `σ'`), in which the bytes that no other thread writes while the site
opens (`OpenKeep`: its slots and stack, the generation, the array's address and length, the GOT), `Pool::entry` and
the word above the return address are `o`'s: `DispatchAt` at `o`'s registers with memory `d₀`, the runtime at
`σ'` with the same live blocks, and the call's view `lateView`, a `Late` change of `m` (so `m`'s on every byte
that no pool thread writes, the runtime does not own and was data memory). -/
theorem late
    (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop) {d₀ : DataMem}
    (hl : Late rt T wp tbs σ o.data.dmem σ' d₀)
    (hK : ∀ q, OpenKeep S slot priv m q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
      InRange (rspOf m + 8#64) 8 q → d₀.get? q = o.data.dmem.get? q) :
    σ'.live = σ.live ∧ Late rt T wp tbs σ m.dmem σ' (lateView S T wp priv o m d₀) ∧
      DispatchAt rt S T tbs off job cell σ' lines wp ⟨{ o.data with dmem := d₀ }, o.pc⟩
        { m with dmem := lateView S T wp priv o m d₀ } slot priv out J I stop := by
  obtain ⟨μ, hQ⟩ := h.opened
  have hL := h.late_view hQ hl
  exact ⟨hl.live, hL, h.of_late hL (h.quietOpen_late hQ hl hK)⟩

/-! ## From the idle pool to `Late` -/

/-- **An idle pool's changes are a `Late` change** (the converse of `Late.idle`): from the sequential opening's
memory `d` to thread 0's real view `d₀`, the runtime at `σ'` there (`hrt`, the same live blocks and threads, owning
only what it owned or what was unmapped, keeping its mapped bytes and the hole: the runtime's view, `LibraryView`),
the others having changed only bytes an idle pool touches, the layout's statics, the runtime's and unmapped ones
(`hsame`, thread 0's `KeepMine`), where each idle byte or static is a byte the pool's threads may write (`LateFree`),
the runtime's, or one of the generation and `Pool::entry` (`hidle`, the layout), which are as they were (`hgen`:
thread 0 is their only writer between two dispatches); the workers' array changed as `Woken` allows and each started
worker holds its number (`hwk`, `hids`: a worker's start sets its number before its handle). -/
theorem late_of_idle {rt : Runtime} {L : PoolLayout} {T : Nat} {wp p : BitVec 64}
    {tbs : Nat → BitVec 64} {σ σ' : RtState} {d d₀ : DataMem}
    (hrt : RtAt rt σ' d₀) (hlive : σ'.live = σ.live) (hth : SameThreads σ σ')
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) (hkept : KeptOff σ.own d d₀)
    (hhole : ∀ q, InHole q → (d.get? q).isNone → (d₀.get? q).isNone)
    (hsame : SameOutside d d₀ fun q ↦ IdleBytes L q ∨ L.statics q ∨ σ.own q ∨ (d.get? q).isNone)
    (hidle : ∀ q, IdleBytes L q ∨ L.statics q →
      LateFree σ wp T tbs q ∨ σ.own q ∨ InRange p 8 q ∨ InRange (p + BitVec.ofNat 64 poolEntry) 8 q)
    (hgen : ∀ q, InRange p 8 q ∨ InRange (p + BitVec.ofNat 64 poolEntry) 8 q → d₀.get? q = d.get? q)
    (hwk : Woken T wp σ.thr d d₀) (hids : WorkerIdsSet T wp tbs d → WorkerIdsSet T wp tbs d₀) :
    Late rt T wp tbs σ d σ' d₀ := by
  refine ⟨hrt, hlive, hth, hown, hkept, fun q hq ↦ ?_, hhole, hwk, hids⟩
  by_cases hi : IdleBytes L q ∨ L.statics q
  · rcases hidle q hi with h | h | h
    · exact absurd (.inl h) hq
    · exact absurd (.inr (.inl h)) hq
    · exact hgen q h
  · exact hsame q fun h ↦ h.elim (fun h ↦ hi (.inl h)) fun h ↦ h.elim (fun h ↦ hi (.inr h)) fun h ↦ hq (.inr h)

/-- **`DispatchAt.late` from the idle pool**: the certificate at the real opening, thread 0's view `d₀` the idle
pool's change of `o`'s memory (`late_of_idle`) agreeing with `o`'s on `OpenKeep`, `Pool::entry` and the word above
the return address. -/
theorem late_idle
    (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop) {L : PoolLayout} {d₀ : DataMem}
    (hrt : RtAt rt σ' d₀) (hlive : σ'.live = σ.live) (hth : SameThreads σ σ')
    (hown : ∀ q, σ'.own q → σ.own q ∨ (o.data.dmem.get? q).isNone) (hkept : KeptOff σ.own o.data.dmem d₀)
    (hhole : ∀ q, InHole q → (o.data.dmem.get? q).isNone → (d₀.get? q).isNone)
    (hsame : SameOutside o.data.dmem d₀ fun q ↦ IdleBytes L q ∨ L.statics q ∨ σ.own q ∨ (o.data.dmem.get? q).isNone)
    (hidle : ∀ q, IdleBytes L q ∨ L.statics q →
      LateFree σ wp T tbs q ∨ σ.own q ∨ InRange (reg m .rdi) 8 q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q)
    (hwk : Woken T wp σ.thr o.data.dmem d₀)
    (hids : WorkerIdsSet T wp tbs o.data.dmem → WorkerIdsSet T wp tbs d₀)
    (hK : ∀ q, OpenKeep S slot priv m q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
      InRange (rspOf m + 8#64) 8 q → d₀.get? q = o.data.dmem.get? q) :
    σ'.live = σ.live ∧ Late rt T wp tbs σ m.dmem σ' (lateView S T wp priv o m d₀) ∧
      DispatchAt rt S T tbs off job cell σ' lines wp ⟨{ o.data with dmem := d₀ }, o.pc⟩
        { m with dmem := lateView S T wp priv o m d₀ } slot priv out J I stop :=
  h.late (late_of_idle hrt hlive hth hown hkept hhole hsame hidle
    (fun q hq ↦ hK q (hq.elim (fun h ↦ .inl (.inr (.inr (.inr (.inl h))))) fun h ↦ .inr (.inl h))) hwk hids) hK

end

end ProverAsm.Runtime.DispatchAt
