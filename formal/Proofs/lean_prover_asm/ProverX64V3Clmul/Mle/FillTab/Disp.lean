module

public import ProverX64V3Clmul.Mle.FillTab.Contract
public import ProverAsm.Runtime.FirstDispatch
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Mle.EqTabSer.Facts

/-!
# The dispatch's shared memory across a change of memory

`DispAt X σ lines d` survives a change of memory that keeps the dispatch's shared bytes
(`Disp.Shared`), to a runtime state `σ'` with the same threads that owns none of them and none of
the threads' words, keeps the scratches' lines live and takes its new blocks from its own memory
(`DispAt.of_agree`). `DispAt.of_kept` is that for the program's own writes, `DispAt.of_frame` for a
`Frame`, whose C library may unmap its own pages. `Disp.W` and `Disp.Shared` read only the workers'
array: they are the same in memory that agrees there (`Disp.W_congr`, `Disp.shared_congr`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

/-- `Work` reads only the workers' array. -/
theorem Disp.work_of [Kraken.Labels] {X : Disp} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    {q : BitVec 64} (hq : X.Work d' q) : X.Work d q := by
  rcases hq with ⟨i, hi, ⟨hT, h0, ho, hin⟩ | hin⟩ | hq
  · refine .inl ⟨i, hi, .inl ⟨hT, h0, once_congr hi (fun q hq ↦ (h hT q hq).symm) ho, ?_⟩⟩
    rwa [threadOf_congr hi (h hT)] at hin
  · exact .inl ⟨i, hi, .inr hin⟩
  · exact .inr hq

theorem Disp.work_congr [Kraken.Labels] {X : Disp} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q) (q : BitVec 64) :
    X.Work d' q ↔ X.Work d q :=
  ⟨Disp.work_of h, Disp.work_of fun hT q hq ↦ (h hT q hq).symm⟩

/-- `Bar` reads only the workers' array. -/
theorem Disp.bar_of [Kraken.Labels] {X : Disp} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    {q : BitVec 64} (hq : X.Bar d' q) : X.Bar d q := by
  rcases hq with hq | ⟨i, hi, hT, h0, ho, hin⟩ | hq
  · exact .inl ((poolMem_congr (h hq.1) q).mp hq)
  · refine .inr (.inl ⟨i, hi, hT, h0, once_congr hi (fun q hq ↦ (h hT q hq).symm) ho, ?_⟩)
    rwa [threadOf_congr hi (h hT)] at hin
  · exact .inr (.inr hq)

/-- **A scratch survives** a change of memory that keeps its cell's bytes and its lines mapped. -/
theorem scratchAt_of_agree {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat}
    (h : ScratchAt d cell line)
    (hc : ∀ i < scratchCellBytes, d'.get? (cell + BitVec.ofNat 64 i) = d.get? (cell + BitVec.ofNat 64 i))
    (hl : Mapped d' line.1 (lineBytes * line.2)) : ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, -, hcm, hcnw⟩ := h
  have off : ∀ k n, k + n ≤ scratchCellBytes → ∀ i < n,
      d'.get? (cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i) =
        d.get? (cell + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun k n hkn i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc _ (by omega)
  exact ⟨h0.of_agree fun i hi ↦ hc i (by unfold scratchCellBytes; omega),
    h8.of_agree (off 8 8 (by decide)), h16.of_agree (off 16 8 (by decide)),
    ⟨len, h24.of_agree (off 24 8 (by decide)), hlen⟩, ⟨s, h32.of_agree (off 32 1 (by decide)), hs32⟩,
    hal, hnw, hl, fun i hi ↦ by rw [hc i hi]; exact hcm i hi, hcnw⟩

variable [Kraken.Labels]

/-- **The blocks an allocation adds to the live ones come from the runtime**: its own bytes or
unmapped ones. -/
theorem allocated_fresh {rt : Runtime} {S n : Nat} {σ σ' : RtState} {m m' : MachineData}
    {p : BitVec 64} {al : BitVec 64 → Prop} (h : Allocated rt S σ σ' m m' p n al) :
    ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone := by
  obtain ⟨-, h, -⟩ := h
  intro b hb
  rcases h with ⟨-, he⟩ | ⟨-, hh, -, he⟩
  · exact .inl (he ▸ hb)
  · rw [he] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun q hq ↦ ?_
      obtain ⟨i, hi, rfl⟩ := EqTabSer.eq_add_of_inRange hq
      exact (hh.2.2 i hi).1.imp_right fun h ↦ h.resolve_right fun h ↦ h
    · exact .inl hb

/-- `W` reads only the workers' array. -/
theorem Disp.W_congr {X : Disp} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (q : BitVec 64) : X.W lines d' q ↔ X.W lines d q := by
  unfold Disp.W
  by_cases hT : 2 ≤ X.T
  · rw [poolMem_congr (h hT) q]
  · simp only [hT, false_and, false_or]

/-- `Shared` reads only the workers' array. -/
theorem Disp.shared_congr {X : Disp} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (q : BitVec 64) : X.Shared lines d' q ↔ X.Shared lines d q := by
  unfold Disp.Shared
  rw [Disp.W_congr h q, Disp.work_congr h q]

/-- `Fixed` reads only the workers' array. -/
theorem Disp.fixed_congr {X : Disp} {d d' : DataMem}
    (h : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (q : BitVec 64) : X.Fixed d' q ↔ X.Fixed d q := by
  unfold Disp.Fixed
  rw [Disp.work_congr h q]
  by_cases hT : 2 ≤ X.T
  · rw [poolMem_congr (h hT) q]
  · simp only [hT, false_and, false_or]

/-- The shared bytes are the fixed ones and the scratches' lines. -/
theorem Disp.shared_iff {X : Disp} {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64} :
    X.Shared lines d q ↔ X.Fixed d q ∨
      ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
  unfold Disp.Shared Disp.W Disp.Fixed
  constructor
  · rintro ((h | h | h) | h | h | h | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  · rintro ((h | h | h | h | h | h | h) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inl (.inr (.inr h))

/-- The workers' array, with two threads, is shared. -/
theorem Disp.shared_of_array {X : Disp} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (hT : 2 ≤ X.T) {q : BitVec 64} (h : InRange X.wp (workerBytes * X.T) q) : X.Shared lines d q :=
  .inl (.inl ⟨hT, hT, .inr (.inl h)⟩)

/-- The threads' words are shared: a worker's thread writes them at any time. -/
theorem Disp.shared_of_thread {X : Disp} {lines : Nat → BitVec 64 × Nat} {d : DataMem} {i : Nat} (hi : i < X.T)
    {q : BitVec 64} (h : ThreadWord X.tbs i q) : X.Shared lines d q :=
  .inr (.inr (.inr (.inr (.inr (.inr (h.elim (fun h ↦ .inl ⟨i, hi, .inr h⟩)
    fun ⟨h0, h⟩ ↦ .inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inr h⟩)⟩))))))

/-- **The dispatch's shared memory survives** a change of memory that keeps the shared bytes, to a
runtime state with the same threads that owns none of them, keeps the threads' words mapped and
none of its own (`hth`), and keeps the scratches' lines live, and whose new blocks hold no shared byte. -/
theorem DispAt.of_agree {X : Disp} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat}
    {d d' : DataMem} (h : DispAt X σ lines d)
    (hag : ∀ q, X.Shared lines d q → d'.get? q = d.get? q)
    (hown : ∀ q, X.Shared lines d q → ¬ σ'.own q)
    (hlive : ∀ i < X.T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ'.live) (hthr : SameThreads σ σ')
    (hth : ∀ i < X.T, ∀ q, ThreadWord X.tbs i q → (d'.get? q).isSome ∧ ¬ σ'.own q)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → ¬ X.Shared lines d q) :
    DispAt X σ' lines d' := by
  have hmp : ∀ q, X.Shared lines d q → (d'.get? q).isSome := fun q hq ↦ by
    rw [hag q hq]; exact h.mapped q hq
  -- The workers' array agrees, with two threads; with fewer it is empty or not read.
  have harr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q :=
    fun hT q hq ↦ hag q (Disp.shared_of_array hT hq)
  have hsh : ∀ q, X.Shared lines d' q ↔ X.Shared lines d q := Disp.shared_congr harr
  have hw : ∀ q, X.W lines d' q ↔ X.W lines d q := Disp.W_congr harr
  have hpb : ∀ q, PubBytes X.it X.cell q → X.Shared lines d q := fun q hq ↦ .inr (.inl hq)
  refine ⟨h.pub.of_agree (fun q hq ↦ hag q (hpb q hq)) (hown _ (hpb _ (.inr (.inl
      (inRange_add (a := X.it) (n := 1) (i := 0) (by decide) (by decide) |> fun h ↦ by rwa [BitVec.add_zero] at h))))),
    fun hT ↦ (h.pool hT).of_agree hT (fun q hq ↦ hag q (hq.elim (fun h ↦ .inl (.inl ⟨hT, h⟩))
      fun h ↦ hpb q (.inl h))) fun q hq ↦ hown q (.inl (.inl ⟨hT, hq⟩)),
    fun i hi ↦ ?_, ?_, ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, ?_, h.cellsGot, hthr.2.trans h.thr, h.w0E, h.cellE,
    fun j hj hw ↦ h.constWork j hj (Disp.work_of harr hw),
    fun i hi q hq ↦ (h.cellsApart i hi q hq).imp_right (And.imp_right fun hn hw ↦ hn (Disp.work_of harr hw)),
    fun q hq ↦ h.ids q (Disp.bar_of harr hq)⟩
  · obtain ⟨hs, -, hd, hc, htb, hw', hlv⟩ := h.tls i hi
    have hcell : ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q → X.Shared lines d q :=
      fun q hq ↦ .inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))
    refine ⟨scratchAt_of_agree hs (fun j hj ↦ hag _ (hcell _ (inRange_add (by decide) hj)))
        (fun j hj ↦ hmp _ (.inl (.inr (.inr ⟨i, hi, ?_⟩)))),
      hlive i hi, hd, fun q hq ↦ ⟨hown q (hcell q hq), (hc q hq).2⟩, by rw [hthr.1]; exact htb,
      fun q hq ↦ ⟨(hth i hi q hq).1, (hth i hi q hq).2, (hw' q hq).2.2⟩, fun q hq b hb hin ↦ ?_⟩
    · have hnw : NoWrap (lines i).1 (lineBytes * (lines i).2) := hs.2.2.2.2.2.2.1
      exact EqTabSer.inRange_add hnw hj
    · rcases hnew b hb with hb | hb
      · exact hlv q hq b hb hin
      · rcases hq with hq | hq
        · exact hb q hin (hcell q hq)
        · exact hb q hin (Disp.shared_of_thread hi hq)
  · obtain ⟨h1, h2, h3⟩ := h.tlsIdx
    have hti : ∀ j < 16, X.Shared lines d (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 j) :=
      fun j hj ↦ .inr (.inr (.inl (inRange_add (by decide) hj)))
    refine ⟨h1.of_agree fun j hj ↦ ?_, fun j hj ↦ by rw [hag _ (hti j hj)]; exact h2 j hj, h3⟩
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact hag _ (hti _ (by omega))
  · obtain ⟨h40, hnw⟩ := h.vt
    exact ⟨h40.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr (.inr (.inl (inRange_add (by decide) hj)))))),
      hnw⟩
  · obtain ⟨h1, h2, h3⟩ := h.const
    exact ⟨h1.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr (.inr (.inr (.inl
      (inRange_add (by decide) hj))))))), h2, h3⟩
  · rw [hsh] at hq
    exact ⟨hown q hq, (h.own q hq).2⟩
  · rw [hsh] at hq
    exact hmp q hq
  · rw [hw] at hq
    exact h.apart q hq
  · intro i hi q hq hf
    exact h.linesApart i hi q hq ((Disp.fixed_congr harr q).mp hf)
  · exact h.constCell

/-- **The dispatch's shared memory survives the program's own writes**, which keep mapped memory
mapped and the shared bytes. -/
theorem DispAt.of_kept {X : Disp} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (h : DispAt X σ lines d) (hk : Kept d d') (hag : ∀ q, X.Shared lines d q → d'.get? q = d.get? q) :
    DispAt X σ lines d' :=
  h.of_agree hag (fun q hq ↦ (h.own q hq).1) (fun i hi ↦ (h.tls i hi).2.1) ⟨rfl, rfl⟩
    (fun i hi q hq ↦ ((h.tls i hi).2.2.2.2.2.1 q hq).elim fun hm ho ↦ ⟨hk q hm, ho.1⟩) fun _ hb ↦ .inl hb

/-- **The dispatch's shared memory survives a run of the runtime** (a `Frame`) that keeps the shared
bytes and is given none of them and none of the threads' words. -/
theorem DispAt.of_frame {X : Disp} {rt : Runtime} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat}
    {W G : BitVec 64 → Prop} {m m' : MachineData} (h : DispAt X σ lines m.dmem)
    (hf : KeccakGkr.Frame rt σ σ' W G m m')
    (hag : ∀ q, X.Shared lines m.dmem q → m'.dmem.get? q = m.dmem.get? q)
    (hGS : ∀ q, G q → ¬ X.Shared lines m.dmem q)
    (hGT : ∀ i < X.T, ∀ q, ThreadWord X.tbs i q → ¬ G q)
    (hlive : ∀ i < X.T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone) :
    DispAt X σ' lines m'.dmem := by
  have hno : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ G q → ¬ σ'.own q := fun q hm ho hg h' ↦ by
    rcases hf.2.2.2.2.1 q h' with h' | h' | h'
    · exact ho h'
    · exact KeccakGkr.not_isNone_of_isSome hm h'
    · exact hg h'
  refine h.of_agree hag (fun q hq ↦ hno q (h.mapped q hq) (h.own q hq).1 fun hg ↦ hGS q hg hq) hlive
    hf.2.2.2.2.2.2 (fun i hi q hq ↦ ?_) fun b hb ↦ (hnew b hb).imp_right fun hb q hin hs ↦
      (hb q hin).elim (h.own q hs).1 (KeccakGkr.not_isNone_of_isSome (h.mapped q hs))
  obtain ⟨hm, ho, -⟩ := (h.tls i hi).2.2.2.2.2.1 q hq
  have hg := hGT i hi q hq
  exact ⟨KeccakGkr.Frame.kept_at hf hm ho hg, hno q hm ho hg⟩

/-- `of_frame`, given that the new blocks hold no shared byte; the threads' words are shared bytes. -/
theorem DispAt.of_run {X : Disp} {rt : Runtime} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat}
    {W G : BitVec 64 → Prop} {m m' : MachineData} (h : DispAt X σ lines m.dmem)
    (hf : KeccakGkr.Frame rt σ σ' W G m m')
    (hag : ∀ q, X.Shared lines m.dmem q → m'.dmem.get? q = m.dmem.get? q)
    (hG : ∀ q, G q → ¬ X.Shared lines m.dmem q)
    (hlive : ∀ i < X.T, 0 < (lines i).2 → lineBlock (lines i) ∈ σ'.live)
    (hnew : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → ¬ X.Shared lines m.dmem q) :
    DispAt X σ' lines m'.dmem := by
  have hno : ∀ q, X.Shared lines m.dmem q → ¬ σ'.own q := fun q hs h' ↦ by
    rcases hf.2.2.2.2.1 q h' with h' | h' | h'
    · exact (h.own q hs).1 h'
    · exact KeccakGkr.not_isNone_of_isSome (h.mapped q hs) h'
    · exact hG q h' hs
  refine h.of_agree hag hno hlive hf.2.2.2.2.2.2 (fun i hi q hq ↦ ?_) hnew
  have hs := Disp.shared_of_thread (lines := lines) (d := m.dmem) hi hq
  exact ⟨by rw [hag q hs]; exact h.mapped q hs, hno q hs⟩

/-- The block that an allocation hands out holds no shared byte. -/
theorem DispAt.new_off {X : Disp} {rt : Runtime} {S : Nat} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat}
    {m m' : MachineData} {p : BitVec 64} {n : Nat} {A : BitVec 64 → Prop} (h : DispAt X σ lines m.dmem)
    (ha : Allocated rt S σ σ' m m' p n A) : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → ¬ X.Shared lines m.dmem q := fun b hb ↦ by
  rcases ha.2.1 with ⟨-, hl⟩ | ⟨-, hh, -, hl⟩
  · exact .inl (hl ▸ hb)
  · rw [hl] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun q hin hs ↦ ?_
      obtain ⟨i, hi, rfl⟩ := EqTabSer.eq_add_of_inRange hin
      rcases (hh.2.2 i hi).1 with h' | h' | h'
      · exact (h.own _ hs).1 h'
      · exact KeccakGkr.not_isNone_of_isSome (h.mapped _ hs) h'
      · exact h'
    · exact .inl hb

/-- A byte of a live block is none of the threads' words. -/
theorem DispAt.thread_not_live {X : Disp} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : DispAt X σ lines d) {i : Nat} (hi : i < X.T) {q : BitVec 64} (hq : ThreadWord X.tbs i q)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) : ¬ InRange b.1 b.2 q :=
  (h.tls i hi).2.2.2.2.2.2 q (.inr hq) b hb

/-- A byte of a run apart from the GOT is apart from it. -/
theorem gotApart_byte {a : BitVec 64} {n j : Nat} (h : GotApart a n) (hnw : NoWrap a n)
    (hj : j < n) : GotApart (a + BitVec.ofNat 64 j) 1 := fun l hl i hi hin ↦
  h l hl i hi (by rw [eq_of_inRange_one hin]; exact EqTabSer.inRange_add hnw hj)

omit [Kraken.Labels] in
theorem inRange_self (x : BitVec 64) : InRange x 1 x := by
  unfold InRange
  simp

/-- **The dispatch's shared memory after a step of the runtime and a dispatch** that may regrow
the scratches' lines and rewrite the pool's memory: the threads the same, the fixed shared bytes kept mapped, those but
the pool's memory kept, the workers' array kept, the pool between two dispatches again and shut (`hen`), the runtime
at `σ'` owning none of them, the scratches in place with lines `lines'` made of the memory the
runtime could change (`RtMem`), live and apart from the runtime's memory and its GOT slots. -/
theorem DispAt.of_step_pool {X : Disp} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {d d' : DataMem} (h : DispAt X σ lines d) (hthr : SameThreads σ σ')
    (hk : ∀ q, X.Fixed d q → (d'.get? q).isSome)
    (hag : ∀ q, X.Fixed d q → ¬ (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q) → d'.get? q = d.get? q)
    (harr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → d'.get? q = d.get? q)
    (hpa : 2 ≤ X.T → PoolAt X.p X.wp X.T d')
    (hen : 2 ≤ X.T → ∃ v, entryClosed ≤ v ∧ WordAt d' (X.p + BitVec.ofNat 64 poolEntry) 8 v)
    (hown : ∀ q, X.Fixed d q → ¬ σ'.own q)
    (htls : TlsScratch σ' X.T X.tbs X.off lines' d')
    (hnl : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ X.T lines d q)
    (hla : LiveApart σ' d') (hgs : GotSlots σ' d') : DispAt X σ' lines' d' := by
  have hfix : ∀ q, X.Fixed d q → X.Shared lines d q := fun q hq ↦ Disp.shared_iff.mpr (.inl hq)
  -- The fixed bytes besides the pool's memory are none of it.
  have hap : ∀ q, (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q) → ¬ Statics q ∧ ¬ InRange X.cell 8 q ∧
      ¬ InRange (addrOf inTaskTlsIndexLabel) 16 q ∧ ¬ InRange vtSlot 8 q ∧
      ¬ InRange (addrOf fillConst) 32 q := fun q hm ↦
    have ha := h.apart q (.inl hm)
    ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2⟩
  have hfc : ∀ q, X.Fixed d' q ↔ X.Fixed d q := Disp.fixed_congr harr
  -- A new line's byte is none of the fixed bytes.
  have hnew : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      ¬ X.Fixed d q := fun i hi q hq hf ↦ by
    rcases hnl i hi q hq with h' | h' | ⟨j, hj, h'⟩
    · exact (h.own q (hfix q hf)).1 h'
    · exact KeccakGkr.not_isNone_of_isSome (h.mapped q (hfix q hf)) h'
    · exact h.linesApart j hj q h' hf
  -- A new line's byte is a live block's.
  have hlive : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      ¬ σ'.own q ∧ GotApart q 1 ∧ (d'.get? q).isSome := fun i hi q hq ↦ by
    have hpos : 0 < (lines' i).2 := by
      unfold InRange lineBlock lineBytes at hq; simp only at hq
      rcases Nat.eq_zero_or_pos (lines' i).2 with h0 | h0
      · rw [h0] at hq; omega
      · exact h0
    have hb := (htls i hi).2.1 hpos
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    exact ⟨hla.1 _ hb j hj, gotApart_byte (hgs.2.1 _ hb) (hla.2.2 _ hb).2.1 hj, (hla.2.2 _ hb).1 j hj⟩
  have hpb : ∀ q, PubBytes X.it X.cell q → X.Fixed d q := fun q hq ↦ .inr (.inr (.inl hq))
  refine ⟨h.pub.of_agree (fun q hq ↦ hag q (hpb q hq) fun hm ↦ by
      rcases hq with hs | hi | hc
      · exact (hap q hm).1 hs
      · exact (h.pool hm.1).itApart (eq_of_inRange_one hi ▸ hm.2)
      · exact (hap q hm).2.1 hc) (hown _ (.inr (.inl (inRange_self _)))),
    fun hT ↦ (h.pool hT).of_pool (hpa hT) (harr hT) (fun q hq ↦ hown q (.inl ⟨hT, hq⟩)) (hen hT),
    htls, ?_, ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun i hi q hq hf ↦ ?_, h.constCell, h.cellsGot,
    hthr.2.trans h.thr, h.w0E, h.cellE, fun j hj hw ↦ h.constWork j hj (Disp.work_of harr hw),
    fun i hi q hq ↦ (h.cellsApart i hi q hq).imp_right (And.imp_right fun hn hw ↦ hn (Disp.work_of harr hw)),
    fun q hq ↦ h.ids q (Disp.bar_of harr hq)⟩
  · obtain ⟨h1, -, h3⟩ := h.tlsIdx
    refine ⟨h1.of_agree fun j hj ↦ ?_,
      fun j hj ↦ hk _ (.inr (.inr (.inr (.inl (inRange_add (by decide) hj))))), h3⟩
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact hag _ (.inr (.inr (.inr (.inl (inRange_add (by decide) (by omega)))))) fun hm ↦
      (hap _ hm).2.2.1 (inRange_add (by decide) (by omega))
  · obtain ⟨h40, hnw⟩ := h.vt
    exact ⟨h40.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr (.inr (.inr (.inl (inRange_add (by decide) hj)))))))
      fun hm ↦ (hap _ hm).2.2.2.1 (inRange_add (by decide) hj), hnw⟩
  · obtain ⟨h1, h2, h3⟩ := h.const
    exact ⟨h1.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      (inRange_add (by decide) hj)))))))) fun hm ↦ (hap _ hm).2.2.2.2 (inRange_add (by decide) hj), h2, h3⟩
  · rcases Disp.shared_iff.mp hq with hf | ⟨i, hi, hl⟩
    · rw [hfc] at hf
      exact ⟨hown q hf, (h.own q (hfix q hf)).2⟩
    · exact ⟨(hlive i hi q hl).1, fun _ ↦ (hlive i hi q hl).2.1⟩
  · rcases Disp.shared_iff.mp hq with hf | ⟨i, hi, hl⟩
    · rw [hfc] at hf
      exact hk q hf
    · exact (hlive i hi q hl).2.2
  · -- What the dispatch writes is apart from the static bytes.
    have hW : X.W lines' d' q → X.W lines d q ∨ ∃ i < X.T,
        InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q := fun hq ↦ by
      rcases hq with ⟨hT, hp⟩ | hi | hl
      · exact .inl (.inl ⟨hT, (poolMem_congr (harr hT) q).mp hp⟩)
      · exact .inl (.inr (.inl hi))
      · exact .inr hl
    rcases hW hq with hw | ⟨i, hi, hl⟩
    · exact h.apart q hw
    · have hnf := hnew i hi q hl
      unfold Disp.Fixed at hnf
      simp only [not_or] at hnf
      exact ⟨fun hs ↦ hnf.2.2.1 (.inl hs), fun hc ↦ hnf.2.2.1 (.inr (.inr hc)), hnf.2.2.2.1,
        fun j hj hc ↦ hnf.2.2.2.2.1 ⟨j, hj, hc⟩, hnf.2.2.2.2.2.1, hnf.2.2.2.2.2.2.1⟩
  · exact hnew i hi q hq ((hfc q).mp hf)

/-- **The dispatch's shared memory after a step of the runtime** that may regrow the scratches'
lines: the fixed shared bytes kept, the runtime at `σ'` owning none of
them, the scratches in place with lines `lines'` made of the memory the runtime could change
(`RtMem`), live and apart from the runtime's memory and its GOT slots. -/
theorem DispAt.of_step {X : Disp} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {d d' : DataMem} (h : DispAt X σ lines d) (hthr : SameThreads σ σ')
    (hag : ∀ q, X.Fixed d q → d'.get? q = d.get? q)
    (hown : ∀ q, X.Fixed d q → ¬ σ'.own q)
    (htls : TlsScratch σ' X.T X.tbs X.off lines' d')
    (hnl : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ X.T lines d q)
    (hla : LiveApart σ' d') (hgs : GotSlots σ' d') : DispAt X σ' lines' d' :=
  have hP : ∀ hT : 2 ≤ X.T, PoolPre X.p X.wp X.T X.it X.cell σ d' := fun hT ↦
    (h.pool hT).of_agree hT (fun q hq ↦ hag q (hq.elim (fun h ↦ .inl ⟨hT, h⟩)
      fun h ↦ .inr (.inr (.inl (.inl h))))) (h.pool hT).own
  h.of_step_pool hthr (fun q hf ↦ by rw [hag q hf]; exact h.mapped q (Disp.shared_iff.mpr (.inl hf)))
    (fun q hf _ ↦ hag q hf) (fun hT q hq ↦ hag q (.inl ⟨hT, hT, .inr (.inl hq)⟩))
    (fun hT ↦ (hP hT).pool) (fun hT ↦ (hP hT).closed) hown htls hnl hla hgs

end

end ProverX64V3Clmul.Mle.FillTab
