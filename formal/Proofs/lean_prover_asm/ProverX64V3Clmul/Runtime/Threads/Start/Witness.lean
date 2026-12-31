import ProverX64V3Clmul.Runtime.Threads.Site.Witness

/-!
# `StartCalls` is no vacuous hypothesis (threads)

`startCalls_exist`: under `LibApart` and `StartApart`, a `LibCalls` exists that is `MemCalls`, `TlsCalls` and
`StartCalls`, for any live blocks `B0` (one size for each address) and live keys `K0` that do not depend on memory,
and so meets `LibCalls`'s own `frame` and `agree` at the entries of a worker's start too. Its library keeps no byte
(`mem` empty).

- `libCallAt_frame`: a call by `LibCallAt` changes only `libWr`;
- `libCallAt_agree`: from a memory that agrees on a set `G` that holds its footprint, every return is one from the
  old memory with the same registers, agreeing with it on `G`: the old memory with the return's bytes of `G` merged in
  (`mergeIf`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Site

/-! ## Memory merged on a set -/

open Classical in
/-- Some memory holds the bytes of `F` as `b` does and the others as `a` does: `a` merged with `b` on every address
that `F` holds. -/
theorem mergeIf_exists (a b : DataMem) (F : BitVec 64 → Prop) :
    ∃ c : DataMem, ∀ q, c.get? q = if F q then b.get? q else a.get? q := by
  refine ⟨mergeOn a b (((List.range (2 ^ 64)).map (BitVec.ofNat 64)).filter fun q ↦ decide (F q)), fun q ↦ ?_⟩
  have hm : q ∈ ((List.range (2 ^ 64)).map (BitVec.ofNat 64)).filter (fun q ↦ decide (F q)) ↔ F q := by
    rw [List.mem_filter]
    exact ⟨fun h ↦ of_decide_eq_true h.2, fun h ↦ ⟨mem_allAddrs q, decide_eq_true h⟩⟩
  rw [get?_mergeOn]
  by_cases h : F q
  · rw [ite_eq_left (hm.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (hm.1 h')), ite_eq_right h]

/-- `a` with the bytes of `F` as `b` has them. A choice, so that no reduction unfolds it to the list of every
address. -/
noncomputable def mergeIf (a b : DataMem) (F : BitVec 64 → Prop) : DataMem := (mergeIf_exists a b F).choose

theorem mergeIf_in {a b : DataMem} {F : BitVec 64 → Prop} {q : BitVec 64} (h : F q) :
    (mergeIf a b F).get? q = b.get? q := by
  rw [mergeIf, (mergeIf_exists a b F).choose_spec q, ite_eq_left h]

theorem mergeIf_out {a b : DataMem} {F : BitVec 64 → Prop} {q : BitVec 64} (h : ¬ F q) :
    (mergeIf a b F).get? q = a.get? q := by
  rw [mergeIf, (mergeIf_exists a b F).choose_spec q, ite_eq_right h]

/-! ## A call's frame and its agreement -/

section
variable [Kraken.Labels] {rt : Runtime} {l : Label} {R W Rel : MachineData → BitVec 64 → Prop}
  {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}

theorem libCallAt_mono {mem : DataMem → BitVec 64 → Prop} {ok : DataMem → Prop} {st : MachineState}
    {P Q : MachineState → Prop} (hPQ : ∀ s, P s → Q s) (h : LibCallAt rt mem ok l R W Rel Pre Post st P) :
    LibCallAt rt mem ok l R W Rel Pre Post st Q := by
  obtain ⟨hpc, hok, hst, hdf, hal, hnm, hpre, hpost⟩ := h
  exact ⟨hpc, hok, hst, hdf, hal, hnm, hpre, fun st' hr ↦ hPQ _ (hpost st' hr)⟩

/-- **A call by `LibCallAt` changes only `libWr`**, of any `W'` that holds its `W` at its place. -/
theorem libCallAt_frame {mem : DataMem → BitVec 64 → Prop} {ok : DataMem → Prop} {W' : MachineData → BitVec 64 → Prop}
    {st : MachineState} {P : MachineState → Prop} (hW : st.pc = Kraken.label! l → ∀ q, W st.data q → W' st.data q)
    (h : LibCallAt rt mem ok l R W Rel Pre Post st P) :
    LibCallAt rt mem ok l R W Rel Pre Post st fun st' ↦ P st' ∧
      SameOutside st.data.dmem st'.data.dmem (libWr rt mem W' st.data) := by
  obtain ⟨hpc, hok, hst, hdf, hal, hnm, hpre, hpost⟩ := h
  refine ⟨hpc, hok, hst, hdf, hal, hnm, hpre, fun st' hr ↦ ⟨hpost st' hr, fun q hq ↦ hr.2.2.1 q fun hw ↦ hq ?_⟩⟩
  rcases hw with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (hW hpc q h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- The library that keeps no byte. -/
def noMem : DataMem → BitVec 64 → Prop := fun _ _ ↦ False

/-- Its memory, always in order. -/
def allOk : DataMem → Prop := fun _ ↦ True

/-- **A call by `LibCallAt` from a memory that agrees on `G`**, `G` holding its footprint, with a library that keeps
no byte: every return is one from the old memory with the same registers and place, that agrees with it on `G`. `W`
and `Rel` read registers only; `Pre` and `Post` read memory on `G` only (`hPre`, `hPost`). -/
theorem libCallAt_agree {st : MachineState} {P : MachineState → Prop} {d : DataMem} {G : BitVec 64 → Prop}
    (hW : ∀ q, W { st.data with dmem := d } q ↔ W st.data q)
    (hRel : ∀ q, Rel { st.data with dmem := d } q ↔ Rel st.data q)
    (hG : st.pc = Kraken.label! l → ∀ q, libRd rt noMem R st.data q ∨ libWr rt noMem W st.data q → G q)
    (hag : ∀ q, G q → st.data.dmem.get? q = d.get? q)
    (hPre : st.pc = Kraken.label! l → Pre st.data → Pre { st.data with dmem := d })
    (hPost : st.pc = Kraken.label! l → ∀ m', Post { st.data with dmem := d } m' →
      Post st.data { m' with dmem := mergeIf st.data.dmem m'.dmem G })
    (h : LibCallAt rt noMem allOk l R W Rel Pre Post st P) :
    LibCallAt rt noMem allOk l R W Rel Pre Post (view st d) fun st' ↦ ∃ s₁, P s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧ ∀ q, G q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  obtain ⟨hpc, -, hst, hdf, hal, -, hpre, hpost⟩ := h
  have hG' := hG hpc
  have hagS : ∀ q, scratchRet st.data rt.budget q → st.data.dmem.get? q = d.get? q :=
    fun q hq ↦ hag q (hG' q (.inl (.inl hq)))
  refine ⟨hpc, trivial, stack_tr hst hagS, hdf, hal, fun _ _ h ↦ h, hPre hpc hpre, fun st' hr ↦ ?_⟩
  obtain ⟨hpc', hrsp', ⟨hso, ⟨hreg, hkept⟩, hhole, hdf', hP⟩⟩ := hr
  let s₁ : MachineState := ⟨{ st'.data with dmem := mergeIf st.data.dmem st'.data.dmem G }, st'.pc⟩
  have hin : ∀ q, G q → s₁.data.dmem.get? q = st'.data.dmem.get? q := fun q hq ↦ mergeIf_in hq
  have hout : ∀ q, ¬ G q → s₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ mergeIf_out hq
  have hret : retOf { st.data with dmem := d } = retOf st.data :=
    ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ (hagS _ (slot_in hst hj)).symm
  refine ⟨s₁, hpost s₁ ⟨hpc'.trans hret, hrsp', fun q hq ↦ ?_, ⟨hreg, fun q hq hs ↦ ?_⟩, fun q hh hn ↦ ?_, hdf',
    hPost hpc _ hP⟩, rfl, rfl, hin⟩
  · -- outside `libWr` the return is the old memory
    by_cases hg : G q
    · rw [hin q hg]
      have hnw : ¬ libWr rt noMem W { st.data with dmem := d } q := by
        rintro (h | h | h | h)
        · exact hq (.inl h)
        · exact hq (.inr (.inl ((hW q).1 h)))
        · exact h.elim
        · exact hq (.inr (.inr (.inr (by rw [hag q hg]; exact h))))
      exact (hso q hnw).trans (hag q hg).symm
    · exact hout q hg
  · -- a byte of data memory outside `Rel` stays data memory
    by_cases hg : G q
    · rw [hin q hg]
      exact hkept q (fun h ↦ hq (h.imp id (hRel q).1)) (by show (d.get? q).isSome; rw [← hag q hg]; exact hs)
    · rw [hout q hg]; exact hs
  · -- the hole stays unmapped
    have hg : G q := hG' q (.inr (.inr (.inr (.inr hn))))
    rw [hin q hg]
    exact hhole q hh (by show (d.get? q).isNone; rw [← hag q hg]; exact hn)

end

/-! ## The witness -/

section
variable [Kraken.Labels]

/-- **The entries of a worker's start are none of the others**, `StartApart` read off for one of them. -/
theorem start_apart (hS : StartApart) {pc : Int64} (h : StartPc pc) :
    pc ∉ [Kraken.label! "memcpy", Kraken.label! "memmove", Kraken.label! "memset", Kraken.label! "bcmp",
      Kraken.label! "__tls_get_addr@PLT", Kraken.label! "syscall", Kraken.label! "malloc", Kraken.label! "calloc",
      Kraken.label! "realloc", Kraken.label! "posix_memalign"] := by
  obtain ⟨l, hl, rfl⟩ := h
  simp only [startLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hS _ (by simp)

theorem start_not_mem (hS : StartApart) {pc : Int64} (h : StartPc pc) : ¬ MemPc pc := fun hm ↦
  start_apart hS h (by rcases hm with h | h | h | h <;> simp [h])

open Classical in
/-- The library's calls: `StartCallIn` at a worker's start's entries, else as `wCall`. -/
noncomputable def sCall (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (K0 : Nat → Prop) (tb : BitVec 64)
    (st : MachineState) (P : MachineState → Prop) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then StartCallIn rt noMem allOk (fun _ ↦ B0) (fun _ ↦ K0) st P
  else wCall rt tb st P

open Classical in
/-- Their reads. -/
noncomputable def sRd (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (st : MachineState) (q : BitVec 64) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data q else wRd rt st q

open Classical in
/-- Their writes. -/
noncomputable def sWr (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (st : MachineState) (q : BitVec 64) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data q else wWr rt st q

theorem start_frame (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (K0 : Nat → Prop) {st : MachineState}
    {P : MachineState → Prop} (h : StartCallIn rt noMem allOk (fun _ ↦ B0) (fun _ ↦ K0) st P) :
    StartCallIn rt noMem allOk (fun _ ↦ B0) (fun _ ↦ K0) st fun st' ↦ P st' ∧
      SameOutside st.data.dmem st'.data.dmem (libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data) := by
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h | h
  · exact .inl (libCallAt_frame (fun hpc q hq ↦ .inl ⟨hpc, hq⟩) h)
  · exact .inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h))
  · exact .inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (libCallAt_frame (fun hpc q hq ↦ .inr ⟨hpc, hq⟩) h))))))

theorem start_mono (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (K0 : Nat → Prop) {st : MachineState}
    {P Q : MachineState → Prop} (hPQ : ∀ s, P s → Q s)
    (h : StartCallIn rt noMem allOk (fun _ ↦ B0) (fun _ ↦ K0) st P) :
    StartCallIn rt noMem allOk (fun _ ↦ B0) (fun _ ↦ K0) st Q := by
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h | h
  · exact .inl (libCallAt_mono hPQ h)
  · exact .inr (.inl (libCallAt_mono hPQ h))
  · exact .inr (.inr (.inl (libCallAt_mono hPQ h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_mono hPQ h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_mono hPQ h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (libCallAt_mono hPQ h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (libCallAt_mono hPQ h))))))

theorem s_mono (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (K0 : Nat → Prop) (tb : BitVec 64) (st : MachineState)
    {P Q : MachineState → Prop} (hPQ : ∀ s, P s → Q s) (h : sCall rt B0 K0 tb st P) : sCall rt B0 K0 tb st Q := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, hs, and_self, not_false_eq_true, ite_true] at h ⊢
    exact start_mono rt B0 K0 hPQ h
  · simp only [sCall, hs, ite_false] at h ⊢
    exact w_mono rt tb st hPQ h

theorem start_agree (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (K0 : Nat → Prop) {st : MachineState}
    {P : MachineState → Prop} {d : DataMem} (h : StartCallIn rt noMem allOk (fun _ ↦ B0) (fun _ ↦ K0) st P)
    (hag : ∀ q, libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data q ∨
      libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data q → st.data.dmem.get? q = d.get? q) :
    StartCallIn rt noMem allOk (fun _ ↦ B0) (fun _ ↦ K0) (view st d) fun st' ↦ ∃ s₁, P s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data q ∨
        libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  -- the footprint of each clause is within the start's, at its place
  have hG : ∀ (R W : MachineData → BitVec 64 → Prop), (∀ q, R st.data q → startR (fun _ ↦ B0) st.pc st.data q) →
      (∀ q, W st.data q → startW (fun _ ↦ B0) st.pc st.data q) → ∀ q,
      libRd rt noMem R st.data q ∨ libWr rt noMem W st.data q →
      libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data q ∨ libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data q :=
    fun R W hR hW q hq ↦ hq.imp (fun h ↦ h.imp_right (Or.imp_left (hR q))) fun h ↦
      h.imp_right (Or.imp_left (hW q))
  have hmap : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data
      (a + BitVec.ofNat 64 i) ∨ libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data (a + BitVec.ofNat 64 i)) →
      Mapped st.data.dmem a n → Mapped d a n :=
    fun hF hm ↦ mapped_tr hm fun i hi ↦ hag _ (hF i hi)
  have hwr : ∀ {q}, startW (fun _ ↦ B0) st.pc st.data q →
      libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data q := fun h ↦ .inr (.inl h)
  have hrd : ∀ {q}, startR (fun _ ↦ B0) st.pc st.data q →
      libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data q := fun h ↦ .inr (.inl h)
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h | h
  · refine .inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun q hq ↦ .inl ⟨hpc, hq⟩) fun q hq ↦ .inl ⟨hpc, hq⟩) hag (fun hpc hp ↦ ?_)
      (fun _ _ hp ↦ hp) h)
    by_cases h0 : reg st.data .rdi = 0
    · exact .inl h0
    rcases hp with hp | ⟨n, hB, hm, hnw, hs⟩
    · exact .inl hp
    · exact .inr ⟨n, hB, hmap (fun i hi ↦ .inr (hwr (.inl ⟨hpc, h0, n, hB,
        inRange_add hi (by unfold NoWrap at hnw; omega)⟩))) hm, hnw, hs⟩
  · exact .inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) h))
  · exact .inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) h)))
  · refine .inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun q hq ↦ .inr ⟨hpc, hq⟩) fun _ h ↦ h.elim) hag (fun hpc hp ↦ ?_) (fun _ _ hp ↦ hp) h))))
    obtain ⟨hm, hnw, i, hi, hz⟩ := hp
    have hin : ∀ j < 16, libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data (reg st.data .rsi + BitVec.ofNat 64 j) :=
      fun j hj ↦ hrd (.inr ⟨hpc, inRange_add hj (by decide)⟩)
    exact ⟨hmap (fun j hj ↦ .inl (hin j hj)) hm, hnw, i, hi, by rw [← hag _ (.inl (hin i hi))]; exact hz⟩
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl)
      (fun _ ↦ Iff.rfl) (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp)
      (fun _ _ hp ↦ hp) h))))))
  · have hout : ∀ (hpc : st.pc = Kraken.label! "pthread_key_create") j, j < 4 →
        libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data (reg st.data .rdi + BitVec.ofNat 64 j) :=
      fun hpc j hj ↦ hwr (.inr ⟨hpc, inRange_add hj (by decide)⟩)
    refine .inr (.inr (.inr (.inr (.inr (.inr (libCallAt_agree (fun _ ↦ Iff.rfl)
      (fun _ ↦ Iff.rfl) (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ .inr ⟨hpc, hq⟩) hag
      (fun hpc hp ↦ ?_) (fun hpc m' hp ↦ ?_) h))))))
    · obtain ⟨hm, hnw, hga, hs⟩ := hp
      exact ⟨hmap (fun j hj ↦ .inr (hout hpc j hj)) hm, hnw, hga, hs⟩
    · refine ⟨hp.1, fun h0 ↦ ?_⟩
      obtain ⟨n, ⟨hm, hw⟩, hk, hnk⟩ := hp.2 h0
      have he : ∀ j < 4, (mergeIf st.data.dmem m'.dmem fun q ↦ libRd rt noMem (startR (fun _ ↦ B0) st.pc) st.data q ∨
          libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data q).get? (reg st.data .rdi + BitVec.ofNat 64 j) =
          m'.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 j) := fun j hj ↦
        mergeIf_in (Or.inr (hout hpc j hj))
      refine ⟨n, ⟨fun j hj ↦ by rw [he j hj]; exact hm j hj, ?_⟩, hk, hnk⟩
      rw [wordOf_congr (d' := m'.dmem) fun j hj ↦ (he j hj)]
      exact hw

theorem s_frame (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (K0 : Nat → Prop) (tb : BitVec 64) (st : MachineState)
    (P : MachineState → Prop) (h : sCall rt B0 K0 tb st P) :
    sCall rt B0 K0 tb st fun st' ↦ P st' ∧ SameOutside st.data.dmem st'.data.dmem (sWr rt B0 st) := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · have hw : sWr rt B0 st = libWr rt noMem (startW (fun _ ↦ B0) st.pc) st.data :=
      funext fun q ↦ by simp only [sWr, hs, and_self, not_false_eq_true, ite_true]
    rw [hw]
    simp only [sCall, hs, and_self, not_false_eq_true, ite_true] at h ⊢
    exact start_frame rt B0 K0 h
  · have hw : sWr rt B0 st = wWr rt st := funext fun q ↦ by simp only [sWr, hs, ite_false]
    rw [hw]
    simp only [sCall, hs, ite_false] at h ⊢
    exact w_frame rt tb st P h

theorem s_agree (rt : Runtime) (B0 : BitVec 64 → Nat → Prop) (K0 : Nat → Prop) (tb : BitVec 64) (st : MachineState)
    (P : MachineState → Prop) (d : DataMem) (h : sCall rt B0 K0 tb st P)
    (hag : ∀ q, sRd rt B0 st q ∨ sWr rt B0 st q → st.data.dmem.get? q = d.get? q) :
    sCall rt B0 K0 tb ⟨{ st.data with dmem := d }, st.pc⟩ fun st' ↦ ∃ s₁, P s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, sRd rt B0 st q ∨ sWr rt B0 st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, sRd, sWr, hs, and_self, not_false_eq_true, ite_true] at h hag ⊢
    exact start_agree rt B0 K0 h hag
  · simp only [sCall, sRd, sWr, hs, ite_false] at h hag ⊢
    exact w_agree rt tb st P d h hag

/-- **The library's calls exist, a worker's start's included**: under `LibApart` and `StartApart`, some `LibCalls`
is `MemCallIn` at the memory functions (`MemCalls`), `TlsCall` at `__tls_get_addr` (`TlsCalls`) and `StartCallIn` at
the entries of a worker's start (`StartCalls`), with any live blocks `B0`, one size for each address, and any live
keys `K0`, that do not depend on memory. -/
theorem startCalls_exist (hA : LibApart) (hS : StartApart) (rt : Runtime) (B0 : BitVec 64 → Nat → Prop)
    (hB : ∀ p n n', B0 p n → B0 p n' → n = n') (K0 : Nat → Prop) :
    ∃ C : LibCalls, MemCalls rt C ∧ TlsCalls C ∧ StartCalls rt C (fun _ ↦ B0) (fun _ ↦ K0) := by
  have htls : ∀ (st : MachineState), st.pc = Kraken.label! "__tls_get_addr@PLT" → ¬ MemPc st.pc :=
    fun st h hm ↦ hA.ne.2.2.2.2.2.2 _ hm h
  have hns : ∀ pc : Int64, MemPc pc → ¬ (StartPc pc ∧ ¬ MemPc pc) := fun _ hm h ↦ h.2 hm
  refine ⟨⟨sCall rt B0 K0, fun _ ↦ sRd rt B0, fun _ ↦ sWr rt B0, noMem, fun _ _ _ _ ↦ Iff.rfl, allOk,
    fun _ _ _ ↦ Iff.rfl, fun tb st _ h ↦ s_mono rt B0 K0 tb st (fun _ hs ↦ ⟨hs, fun _ ↦ trivial⟩) h,
    fun tb st _ _ hPQ h ↦ s_mono rt B0 K0 tb st hPQ h, s_frame rt B0 K0, s_agree rt B0 K0⟩,
    fun tb st hm ↦ ⟨?_, ?_, fun P ↦ ?_⟩, fun tb st P h ↦ ?_,
    ⟨fun _ _ _ ↦ ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩, fun _ p n n' ↦ hB p n n', fun tb st hs ↦ ?_⟩⟩
  · funext q; simp only [sRd, hm, not_true_eq_false, and_false, ite_false, wRd, ite_true]
  · funext q; simp only [sWr, hm, not_true_eq_false, and_false, ite_false, wWr, ite_true]
  · simp only [sCall, hm, not_true_eq_false, and_false, ite_false, wCall, ite_true]
  · have hn : ¬ StartPc st.pc := fun h' ↦ start_apart hS h' (by simp [h])
    simp only [sCall, hn, false_and, ite_false, wCall, htls st h]
  · have hs' : StartPc st.pc ∧ ¬ MemPc st.pc := ⟨hs, start_not_mem hS hs⟩
    refine ⟨?_, ?_, fun P ↦ ?_⟩
    · funext q; simp only [sRd, hs', and_self, not_false_eq_true, ite_true]
    · funext q; simp only [sWr, hs', and_self, not_false_eq_true, ite_true]
    · simp only [sCall, hs', and_self, not_false_eq_true, ite_true]

end

end ProverAsm.Threads.Start
