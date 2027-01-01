import ProverX64V3Clmul.Runtime.Threads.Site.Witness

/-!
# The library's contracts are no vacuous hypotheses (threads)

`libCalls_all_exist`: under `LibApart` and `StartApart A`, for any allocator's entries `A` and any distance `off` of
a thread's `errno` word from its block, one `LibCalls` exists that is at once `MemCalls`, `TlsCalls`, `ErrnoCalls`,
`StartCalls` and `AllocCalls`, fences everywhere (`OthersFenced`) and owns none of any given threads' own bytes `Th`
(`OwnApart`), and so meets `LibCalls`'s own `frame` and `agree` at the entries of a worker's start, of
`__errno_location` and of the allocator too. Its library's state (`WLib Th`) is live blocks (one size for each
address), live keys and owned bytes, none of the hole or of `Th`; it is always in order.

- `libCallAt_frame`: a call by `LibCallAt` changes only `libWr` and the library's bytes;
- `libCallAt_agree`: from a memory that agrees on a set `F` that holds its footprint, every return is one from the
  old memory with the same registers, agreeing with it on `F`: the old memory with the return's bytes of `F` and of
  the library merged in (`mergeIf`);
- `libCallAt_ret`: a call returns to the state `retWith` builds, its memory as it was, when that state meets the
  contract's post. The pthread calls and the allocations return an error, or nothing; `free` frees;
  `__errno_location` returns `tb + off`.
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

/-! ## The witness's library -/

/-- **The witness's state of the library**, the threads' own bytes being `Th`: live blocks `B`, one size for each
address, live keys `K`, and owned bytes `O`; no live block and no owned byte is in the hole or in `Th`. -/
structure WLib (Th : BitVec 64 → Prop) where
  B : BitVec 64 → Nat → Prop
  K : Nat → Prop
  O : BitVec 64 → Prop
  uniq : ∀ p n n', B p n → B p n' → n = n'
  bhole : ∀ p n, B p n → ∀ i < n, ¬ InHole (p + BitVec.ofNat 64 i) ∧ ¬ Th (p + BitVec.ofNat 64 i)
  ohole : ∀ q, O q → ¬ InHole q ∧ ¬ Th q

variable {Th : BitVec 64 → Prop}

/-- `free(p)` on it: the block at `p` is live no more, and its bytes are the library's. -/
def WLib.free (g : WLib Th) (p : BitVec 64) : WLib Th where
  B a n := g.B a n ∧ a ≠ p
  K := g.K
  O q := g.O q ∨ ∃ n, g.B p n ∧ ∃ i < n, q = p + BitVec.ofNat 64 i
  uniq a n n' h h' := g.uniq a n n' h.1 h'.1
  bhole a n h := g.bhole a n h.1
  ohole q h := h.elim (g.ohole q) fun ⟨n, hB, i, hi, e⟩ ↦ e ▸ g.bhole p n hB i hi

/-- The library that the contracts read `ok` and `own` of: its bytes `O`, always in order. Its calls are not used. -/
def C0 : LibCalls (WLib Th) where
  call _ _ _ _ := False
  rd _ _ _ _ := False
  wr _ _ _ _ := False
  own g := g.O
  ok _ := True
  ok_keep _ _ _ _ h := h.elim
  mono _ _ _ _ _ _ h := h
  frame _ _ _ _ h := h.elim
  agree _ _ _ _ _ h _ := h.elim
  fenced _ _ _ := true

/-! ## A call's frame, its agreement and its return -/

section
variable [Kraken.Labels] {rt : Runtime} {l : Label} {R W Rel : MachineData → BitVec 64 → Prop}
  {Pre : MachineData → Prop} {Post : WLib Th → MachineData → MachineData → Prop}

theorem libCallAt_mono {g : WLib Th} {st : MachineState} {P Q : WLib Th → MachineState → Prop}
    (hPQ : ∀ g' s, P g' s → Q g' s) (h : LibCallAt rt C0 l R W Rel Pre Post g st P) :
    LibCallAt rt C0 l R W Rel Pre Post g st Q := by
  obtain ⟨hpc, hok, hst, hdf, hal, hno, hpre, hpost⟩ := h
  exact ⟨hpc, hok, hst, hdf, hal, hno, hpre, fun g' st' hr ↦ hPQ _ _ (hpost g' st' hr)⟩

/-- **A call by `LibCallAt` changes only `libWr` and the library's bytes**, of any `W'` that holds its `W` at its
place. -/
theorem libCallAt_frame {g : WLib Th} {W' : MachineData → BitVec 64 → Prop} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (hW : st.pc = Kraken.label! l → ∀ q, W st.data q → W' st.data q)
    (h : LibCallAt rt C0 l R W Rel Pre Post g st P) :
    LibCallAt rt C0 l R W Rel Pre Post g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt W' st.data q ∨ g.O q ∨ g'.O q) := by
  obtain ⟨hpc, hok, hst, hdf, hal, hno, hpre, hpost⟩ := h
  exact ⟨hpc, hok, hst, hdf, hal, hno, hpre, fun g' st' hr ↦ ⟨hpost g' st' hr, fun q hq ↦
    hr.2.2.1 q fun hw ↦ hq (hw.imp_left (Or.imp_right (hW hpc q)))⟩⟩

/-- **A call by `LibCallAt` from a memory that agrees on `F`**, `F` holding its footprint: every return is one from
the old memory with the same registers and place, that agrees with it on `F`. `R`, `W` and `Rel` read registers
only; `Pre` and `Post` read memory on `F` and on the library's bytes only (`hPre`, `hPost`). The library owns no
byte of the hole, so a byte of the hole that it owns is never one that the old memory leaves unmapped. -/
theorem libCallAt_agree {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} {d : DataMem}
    {F : BitVec 64 → Prop}
    (hR : ∀ q, R { st.data with dmem := d } q ↔ R st.data q) (hW : ∀ q, W { st.data with dmem := d } q ↔ W st.data q)
    (hRel : ∀ q, Rel { st.data with dmem := d } q ↔ Rel st.data q)
    (hF : st.pc = Kraken.label! l → ∀ q, libRd rt R st.data q ∨ libWr rt W st.data q → F q)
    (hag : ∀ q, F q → st.data.dmem.get? q = d.get? q)
    (hPre : st.pc = Kraken.label! l → Pre st.data → Pre { st.data with dmem := d })
    (hPost : st.pc = Kraken.label! l → Pre st.data → ∀ g' m', Post g' { st.data with dmem := d } m' →
      Post g' st.data { m' with dmem := mergeIf st.data.dmem m'.dmem fun q ↦ F q ∨ g.O q ∨ g'.O q })
    (h : LibCallAt rt C0 l R W Rel Pre Post g st P) :
    LibCallAt rt C0 l R W Rel Pre Post g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧ ∀ q, F q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  obtain ⟨hpc, hok, hst, hdf, hal, hno, hpre, hpost⟩ := h
  have hF' := hF hpc
  have hagS : ∀ q, scratchRet st.data rt.budget q → st.data.dmem.get? q = d.get? q :=
    fun q hq ↦ hag q (hF' q (.inl (.inl hq)))
  refine ⟨hpc, hok, stack_tr hst hagS, hdf, hal, fun q hq ↦ hno q ?_, hPre hpc hpre, fun g' st' hr ↦ ?_⟩
  · rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl ((hR q).1 hq))
    · exact .inr (.inr ((hW q).1 hq))
  obtain ⟨hpc', hrsp', hso, ⟨hreg, hkept⟩, hhole, hdf', hP⟩ := hr
  let H : BitVec 64 → Prop := fun q ↦ F q ∨ g.O q ∨ g'.O q
  let s₁ : MachineState := ⟨{ st'.data with dmem := mergeIf st.data.dmem st'.data.dmem H }, st'.pc⟩
  have hin : ∀ q, H q → s₁.data.dmem.get? q = st'.data.dmem.get? q := fun q hq ↦ mergeIf_in hq
  have hout : ∀ q, ¬ H q → s₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ mergeIf_out hq
  -- a byte of `H` that the library owns in neither state is a byte of `F`
  have hFo : ∀ q, H q → ¬ g.O q → ¬ g'.O q → F q := fun q hq h1 h2 ↦
    hq.elim id fun h ↦ h.elim (absurd · h1) (absurd · h2)
  have hret : retOf { st.data with dmem := d } = retOf st.data :=
    ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ (hagS _ (slot_in hst hj)).symm
  refine ⟨s₁, hpost g' s₁ ⟨hpc'.trans hret, hrsp', fun q hq ↦ ?_, ⟨hreg, fun q hq hs ↦ ?_⟩, fun q hh hn ↦ ?_, hdf',
    hPost hpc hpre g' _ hP⟩, rfl, rfl, fun q hq ↦ hin q (.inl hq)⟩
  · -- outside `libWr` and the library's bytes the return is the old memory
    have h1 : ¬ g.O q := fun h ↦ hq (.inr (.inl h))
    have h2 : ¬ g'.O q := fun h ↦ hq (.inr (.inr h))
    by_cases hH : H q
    · have hFq := hFo q hH h1 h2
      rw [hin q hH]
      have hnw : ¬ (libWr rt W { st.data with dmem := d } q ∨ g.O q ∨ g'.O q) := by
        rintro (h | h | h)
        · exact hq (.inl (h.imp_right (hW q).1))
        · exact h1 h
        · exact h2 h
      exact (hso q hnw).trans (hag q hFq).symm
    · exact hout q hH
  · -- a byte of data memory outside `Rel` and the library's stays data memory
    by_cases hH : H q
    · have hFq := hFo q hH (fun h ↦ hq (.inl h)) (fun h ↦ hq (.inr (.inl h)))
      rw [hin q hH]
      exact hkept q (fun h ↦ hq (h.imp_right (Or.imp_right (hRel q).1)))
        (by show (d.get? q).isSome; rw [← hag q hFq]; exact hs)
    · rw [hout q hH]; exact hs
  · -- the hole stays unmapped: the library owns none of it
    by_cases hH : H q
    · have hFq := hFo q hH (fun h ↦ (g.ohole q h).1 hh) (fun h ↦ (g'.ohole q h).1 hh)
      rw [hin q hH]
      exact hhole q hh (by show (d.get? q).isNone; rw [← hag q hFq]; exact hn)
    · rw [hout q hH]; exact hn

/-- **A call returns** to `retWith`'s state, its memory as it was, when that state meets the contract's post. -/
theorem libCallAt_ret {g g' : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} {rax : BitVec 64}
    (h : LibCallAt rt C0 l R W Rel Pre Post g st P) (hP : Post g' st.data (retWith st.data rax st.data.dmem).data) :
    P g' (retWith st.data rax st.data.dmem) :=
  let ⟨_, _, _, hdf, _, _, _, hpost⟩ := h
  hpost g' _ ⟨rfl, retWith_rsp _ _ _, fun _ _ ↦ rfl, ⟨(retWith_saved st.data rax fun _ h ↦ h).1, fun _ _ h ↦ h⟩,
    fun _ _ h ↦ h, hdf, hP⟩

omit [Kraken.Labels] in
/-- A block handed out stays one in a memory that has the library's bytes and `Old` of the return. -/
theorem handed_tr {g g' : WLib Th} {Old F : BitVec 64 → Prop} {a0 : DataMem} {m' : MachineData} {p : BitVec 64}
    {n a : Nat} (hOld : ∀ q, Old q → F q) (h : Handed C0 WLib.B Old g g' m' p n a) :
    Handed C0 WLib.B Old g g' { m' with dmem := mergeIf a0 m'.dmem fun q ↦ F q ∨ g.O q ∨ g'.O q } p n a := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun i hi ↦ ?_, h5, h6⟩
  show ((mergeIf a0 m'.dmem fun q ↦ F q ∨ g.O q ∨ g'.O q).get? (p + BitVec.ofNat 64 i)).isSome
  rw [mergeIf_in ((h3 i hi).1.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inl (hOld _ h))]
  exact h4 i hi

end

/-! ## The entries apart -/

section
variable [Kraken.Labels] {A : AllocEntries}

set_option hygiene false in
/-- Two entries of `startHeapAddrs` are apart, `hd` being its `Nodup`. -/
local macro "apart" : tactic => `(tactic| (intro e; simp [startHeapAddrs, e] at hd))

theorem start_mem {pc : Int64} (h : StartPc pc) : pc ∈ startHeapAddrs A := by
  obtain ⟨l, hl, rfl⟩ := h
  simp only [startLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [startHeapAddrs]

theorem heap_mem {pc : Int64} (h : HeapPc A pc) : pc ∈ startHeapAddrs A := by
  rcases h with (h | h | h | h) | h <;> simp [startHeapAddrs, h]

theorem heap_not_start (hS : StartApart A) {pc : Int64} (h : HeapPc A pc) (h' : StartPc pc) : False := by
  have hd := hS.1
  obtain ⟨l, hl, rfl⟩ := h'
  simp only [startLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases h with (h | h | h | h) | h <;> rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [startHeapAddrs, h] at hd

theorem not_mem_of (hS : StartApart A) {pc : Int64} (h : pc ∈ startHeapAddrs A) : ¬ MemPc pc := fun hm ↦
  hS.2 pc h (by rcases hm with e | e | e | e <;> simp [e])

theorem errno_mem : Kraken.label! "__errno_location" ∈ startHeapAddrs A := by simp [startHeapAddrs]

theorem errno_not_start (hS : StartApart A) (h : StartPc (Kraken.label! "__errno_location")) : False := by
  have hd := hS.1
  obtain ⟨l, hl, e⟩ := h
  simp only [startLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [startHeapAddrs, e] at hd

theorem errno_not_heap (hS : StartApart A) (h : HeapPc A (Kraken.label! "__errno_location")) : False := by
  have hd := hS.1
  rcases h with (h | h | h | h) | h <;> simp [startHeapAddrs, h] at hd

/-! ## The witness's calls -/

/-- The bytes that a call of a worker's start at `st` reads or writes. -/
abbrev startF (rt : Runtime) (st : MachineState) (q : BitVec 64) : Prop :=
  libRd rt (startR st.pc) st.data q ∨ libWr rt (startW st.pc) st.data q

/-- The bytes that a call of the allocator `A` at `st`, the library's state `g`, reads or writes. -/
abbrev heapF (A : AllocEntries) (rt : Runtime) (g : WLib Th) (st : MachineState) (q : BitVec 64) : Prop :=
  libRd rt (heapR A WLib.B g st.pc) st.data q ∨ libWr rt (heapW A WLib.B g st.pc) st.data q

theorem start_mono {rt : Runtime} {g : WLib Th} {st : MachineState} {P Q : WLib Th → MachineState → Prop}
    (hPQ : ∀ g' s, P g' s → Q g' s) (h : StartCallIn rt C0 WLib.B WLib.K g st P) :
    StartCallIn rt C0 WLib.B WLib.K g st Q := by
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl (libCallAt_mono hPQ h)
  · exact .inr (.inl (libCallAt_mono hPQ h))
  · exact .inr (.inr (.inl (libCallAt_mono hPQ h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_mono hPQ h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_mono hPQ h)))))
  · exact .inr (.inr (.inr (.inr (.inr (libCallAt_mono hPQ h)))))

theorem alloc_mono {rt : Runtime} {g : WLib Th} {st : MachineState} {P Q : WLib Th → MachineState → Prop}
    (hPQ : ∀ g' s, P g' s → Q g' s) (h : AllocCallIn rt A C0 WLib.B WLib.K g st P) :
    AllocCallIn rt A C0 WLib.B WLib.K g st Q := by
  dsimp only [AllocCallIn] at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl (libCallAt_mono hPQ h)
  · exact .inr (.inl (libCallAt_mono hPQ h))
  · exact .inr (.inr (.inl (libCallAt_mono hPQ h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_mono hPQ h))))
  · exact .inr (.inr (.inr (.inr (libCallAt_mono hPQ h))))

theorem start_frame {rt : Runtime} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop}
    (h : StartCallIn rt C0 WLib.B WLib.K g st P) :
    StartCallIn rt C0 WLib.B WLib.K g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt (startW st.pc) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)
  · exact .inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h))
  · exact .inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)))))
  · exact .inr (.inr (.inr (.inr (.inr (libCallAt_frame (fun hpc q hq ↦ ⟨hpc, hq⟩) h)))))

theorem alloc_frame {rt : Runtime} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop}
    (h : AllocCallIn rt A C0 WLib.B WLib.K g st P) :
    AllocCallIn rt A C0 WLib.B WLib.K g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem
        (fun q ↦ libWr rt (heapW A WLib.B g st.pc) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [AllocCallIn] at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl (libCallAt_frame (fun hpc q hq ↦ .inl ⟨.inr hpc, hq⟩) h)
  · exact .inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h))
  · exact .inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_frame (fun hpc q hq ↦ .inl ⟨.inl hpc, hq⟩) h))))
  · exact .inr (.inr (.inr (.inr (libCallAt_frame (fun hpc q hq ↦ .inr ⟨hpc, hq⟩) h))))

theorem start_agree {rt : Runtime} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} {d : DataMem}
    (h : StartCallIn rt C0 WLib.B WLib.K g st P) (hag : ∀ q, startF rt st q → st.data.dmem.get? q = d.get? q) :
    StartCallIn rt C0 WLib.B WLib.K g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, startF rt st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  have hG : ∀ (R W : MachineData → BitVec 64 → Prop), (∀ q, R st.data q → startR st.pc st.data q) →
      (∀ q, W st.data q → startW st.pc st.data q) → ∀ q,
      libRd rt R st.data q ∨ libWr rt W st.data q → startF rt st q :=
    fun R W hR hW q hq ↦ hq.imp (Or.imp_right (hR q)) (Or.imp_right (hW q))
  have hmap : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, startF rt st (a + BitVec.ofNat 64 i)) →
      Mapped st.data.dmem a n → Mapped d a n :=
    fun hF hm ↦ mapped_tr hm fun i hi ↦ hag _ (hF i hi)
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ _ _ hp ↦ hp) h)
  · exact .inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ _ _ hp ↦ hp) h))
  · refine .inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun q hq ↦ ⟨hpc, hq⟩) fun _ h ↦ h.elim) hag (fun hpc hp ↦ ?_) (fun _ _ _ _ hp ↦ hp) h)))
    obtain ⟨hm, hnw, i, hi, hz⟩ := hp
    have hin : ∀ j < 16, startF rt st (reg st.data .rsi + BitVec.ofNat 64 j) :=
      fun j hj ↦ .inl (.inr ⟨hpc, inRange_add hj (by decide)⟩)
    exact ⟨hmap hin hm, hnw, i, hi, by rw [← hag _ (hin i hi)]; exact hz⟩
  · exact .inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ _ _ hp ↦ hp) h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ _ _ hp ↦ hp) h)))))
  · have hout : ∀ (hpc : st.pc = Kraken.label! "pthread_key_create") j, j < 4 →
        startF rt st (reg st.data .rdi + BitVec.ofNat 64 j) :=
      fun hpc j hj ↦ .inr (.inr ⟨hpc, inRange_add hj (by decide)⟩)
    refine .inr (.inr (.inr (.inr (.inr (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ ⟨hpc, hq⟩) hag (fun hpc hp ↦ ?_)
      (fun hpc _ g' m' hp ↦ ?_) h)))))
    · obtain ⟨hm, hnw, hga, hs⟩ := hp
      exact ⟨hmap (hout hpc) hm, hnw, hga, hs⟩
    · refine ⟨hp.1, fun h0 ↦ ?_⟩
      obtain ⟨n, ⟨hm, hw⟩, hk, hnk⟩ := hp.2 h0
      have he : ∀ j < 4, (mergeIf st.data.dmem m'.dmem fun q ↦ startF rt st q ∨ g.O q ∨ g'.O q).get?
          (reg st.data .rdi + BitVec.ofNat 64 j) = m'.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 j) :=
        fun j hj ↦ mergeIf_in (.inl (hout hpc j hj))
      refine ⟨n, ⟨fun j hj ↦ by rw [he j hj]; exact hm j hj, ?_⟩, hk, hnk⟩
      rw [wordOf_congr (d' := m'.dmem) fun j hj ↦ (he j hj)]
      exact hw

theorem alloc_agree {rt : Runtime} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} {d : DataMem}
    (h : AllocCallIn rt A C0 WLib.B WLib.K g st P) (hag : ∀ q, heapF A rt g st q → st.data.dmem.get? q = d.get? q) :
    AllocCallIn rt A C0 WLib.B WLib.K g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, heapF A rt g st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  have hG : ∀ (R W : MachineData → BitVec 64 → Prop), (∀ q, R st.data q → heapR A WLib.B g st.pc st.data q) →
      (∀ q, W st.data q → heapW A WLib.B g st.pc st.data q) → ∀ q,
      libRd rt R st.data q ∨ libWr rt W st.data q → heapF A rt g st q :=
    fun R W hR hW q hq ↦ hq.imp (Or.imp_right (hR q)) (Or.imp_right (hW q))
  have hmap : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, heapF A rt g st (a + BitVec.ofNat 64 i)) →
      Mapped st.data.dmem a n → Mapped d a n :=
    fun hF hm ↦ mapped_tr hm fun i hi ↦ hag _ (hF i hi)
  dsimp only [AllocCallIn] at h ⊢
  rcases h with h | h | h | h | h
  · -- `free`
    refine .inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun q hq ↦ ⟨.inr hpc, hq⟩) fun q hq ↦ .inl ⟨.inr hpc, hq⟩) hag (fun hpc hp ↦ ?_)
      (fun _ _ _ _ hp ↦ hp) h)
    rcases hp with hp | ⟨n, hB, hm, hnw, hs⟩
    · exact .inl hp
    · exact .inr ⟨n, hB, hmap (fun i hi ↦ .inl (.inr ⟨.inr hpc, n, hB,
        inRange_add hi (by unfold NoWrap at hnw; omega)⟩)) hm, hnw, hs⟩
  · -- `malloc`
    refine .inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ g' m' hp ↦ ?_) h))
    exact ⟨hp.1, fun h0 ↦ handed_tr (fun _ h ↦ h.elim) (hp.2 h0)⟩
  · -- `calloc`
    refine .inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ g' m' hp ↦ ?_) h)))
    refine ⟨hp.1, fun h0 ↦ ⟨handed_tr (fun _ h ↦ h.elim) (hp.2 h0).1, fun i hi ↦ ?_⟩⟩
    show (mergeIf st.data.dmem m'.dmem fun q ↦ heapF A rt g st q ∨ g.O q ∨ g'.O q).get? _ = _
    rw [mergeIf_in (.inr (.inl (((hp.2 h0).1.2.2.1 i hi).1.resolve_right id)))]
    exact (hp.2 h0).2 i hi
  · -- `realloc`
    refine .inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun q hq ↦ ⟨.inl hpc, hq⟩) fun q hq ↦ .inl ⟨.inl hpc, hq⟩) hag (fun hpc hp ↦ ?_)
      (fun hpc hpre g' m' hp ↦ ?_) h))))
    · obtain ⟨h0, n0, hB, hm, hnw, hs⟩ := hp
      exact ⟨h0, n0, hB, hmap (fun i hi ↦ .inl (.inr ⟨.inl hpc, n0, hB,
        inRange_add hi (by unfold NoWrap at hnw; omega)⟩)) hm, hnw, hs⟩
    · intro n0 hB
      have hn0 : n0 ≤ 2 ^ 64 := by
        obtain ⟨-, n, hB', -, hnw, -⟩ := hpre
        rw [g.uniq _ _ _ hB hB']; unfold NoWrap at hnw; omega
      have hold : ∀ q, InRange (reg st.data .rdi) n0 q → heapF A rt g st q :=
        fun q hq ↦ .inl (.inr ⟨.inl hpc, n0, hB, hq⟩)
      obtain ⟨h1, h2⟩ := hp n0 hB
      refine ⟨fun h0 ↦ ⟨(h1 h0).1, fun i hi ↦ ?_⟩, fun h0 ↦ ?_⟩
      · have hq := hold _ (inRange_add hi hn0)
        show (mergeIf st.data.dmem m'.dmem fun q ↦ heapF A rt g st q ∨ g.O q ∨ g'.O q).get? _ = _
        rw [mergeIf_in (.inl hq), (h1 h0).2 i hi]
        exact (hag _ hq).symm
      · obtain ⟨ho, hh, hby, hne, hown⟩ := h2 h0
        have heq : NativeRustcX64.bytesOf d (reg st.data .rdi) (min n0 (reg st.data .rsi).toNat) =
            NativeRustcX64.bytesOf st.data.dmem (reg st.data .rdi) (min n0 (reg st.data .rsi).toNat) :=
          bytesOf_tr fun j hj ↦ hag _ (hold _ (inRange_add (by omega) hn0))
        have hby' : BytesAt m'.dmem (reg m' .rax)
            (NativeRustcX64.bytesOf st.data.dmem (reg st.data .rdi) (min n0 (reg st.data .rsi).toNat)) := by
          rw [← heq]; exact hby
        refine ⟨ho, handed_tr hold hh, fun i hi ↦ ?_, hne, hown⟩
        have hk : i < min n0 (reg st.data .rsi).toNat := by simpa [NativeRustcX64.bytesOf] using hi
        show (mergeIf st.data.dmem m'.dmem fun q ↦ heapF A rt g st q ∨ g.O q ∨ g'.O q).get? _ = _
        rw [mergeIf_in ((hh.2.2.1 i (Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _))).1.elim (fun h ↦ .inr (.inl h))
          fun h ↦ .inl (hold _ h))]
        exact hby' i hi
  · -- `posix_memalign`
    have hout : ∀ (hpc : st.pc = Kraken.label! A.posixMemalign) j, j < 8 →
        heapF A rt g st (reg st.data .rdi + BitVec.ofNat 64 j) :=
      fun hpc j hj ↦ .inr (.inr (.inr ⟨hpc, inRange_add hj (by decide)⟩))
    refine .inr (.inr (.inr (.inr (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ .inr ⟨hpc, hq⟩) hag (fun hpc hp ↦ ?_)
      (fun hpc _ g' m' hp ↦ ?_) h))))
    · obtain ⟨hm, hnw, hs⟩ := hp
      exact ⟨hmap (hout hpc) hm, hnw, hs⟩
    · refine ⟨hp.1, fun h0 ↦ ?_⟩
      have he : ∀ j < 8, (mergeIf st.data.dmem m'.dmem fun q ↦ heapF A rt g st q ∨ g.O q ∨ g'.O q).get?
          (reg st.data .rdi + BitVec.ofNat 64 j) = m'.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 j) :=
        fun j hj ↦ mergeIf_in (.inl (hout hpc j hj))
      show Handed C0 WLib.B (fun _ ↦ False) g g' _ (BitVec.ofNat 64 (wordOf (mergeIf st.data.dmem m'.dmem
        fun q ↦ heapF A rt g st q ∨ g.O q ∨ g'.O q) (reg st.data .rdi) 8)) _ _
      rw [wordOf_congr (d' := m'.dmem) fun j hj ↦ (he j hj)]
      exact handed_tr (fun _ h ↦ h.elim) (hp.2 h0)

/-- The witness's return: RAX `1` (an error) at `pthread_key_create` and `posix_memalign`, `0` elsewhere; memory as
it was. -/
abbrev retSt (A : AllocEntries) (st : MachineState) : MachineState :=
  retWith st.data (if st.pc = Kraken.label! "pthread_key_create" ∨ st.pc = Kraken.label! A.posixMemalign then 1#64
    else 0#64) st.data.dmem

open Classical in
/-- The library's state after the witness's return: `free` frees its block. -/
noncomputable def retG (A : AllocEntries) (g : WLib Th) (st : MachineState) : WLib Th :=
  if st.pc = Kraken.label! A.free then g.free (reg st.data .rdi) else g

theorem start_ret (hS : StartApart A) {rt : Runtime} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop}
    (h : StartCallIn rt C0 WLib.B WLib.K g st P) : P (retG A g st) (retSt A st) := by
  have hd := hS.1
  have hkeep : st.pc ≠ Kraken.label! A.free → retG A g st = g := fun hne ↦ by simp only [retG, hne, ite_false]
  have hrax : st.pc ≠ Kraken.label! "pthread_key_create" → st.pc ≠ Kraken.label! A.posixMemalign →
      reg (retSt A st).data .rax = 0#64 := fun h1 h2 ↦ by simp only [retSt, retWith_rax, h1, h2, or_self, ite_false]
  have hlive : LiveKept WLib.B WLib.K (fun _ ↦ False) g g := ⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩
  dsimp only [StartCallIn] at h
  rcases h with h | h | h | h | h | h <;> have hpc := h.1
  · exact libCallAt_ret h (by rw [hkeep (by rw [hpc]; apart)]; exact hlive)
  · exact libCallAt_ret h (by rw [hkeep (by rw [hpc]; apart)]; exact hlive)
  · exact libCallAt_ret h (by rw [hkeep (by rw [hpc]; apart)]; exact hlive)
  · exact libCallAt_ret h (by rw [hkeep (by rw [hpc]; apart)]; exact hlive)
  · refine libCallAt_ret h ⟨?_, ?_⟩
    · rw [hkeep (by rw [hpc]; apart)]; exact ⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩
    · rw [hrax (by rw [hpc]; apart) (by rw [hpc]; apart)]; decide
  · refine libCallAt_ret h ⟨?_, fun h0 ↦ ?_⟩
    · rw [hkeep (by rw [hpc]; apart)]; exact hlive
    · have hr : reg (retSt A st).data .rax = 1#64 := by simp only [retSt, retWith_rax, hpc, true_or, ite_true]
      rw [hr] at h0
      exact absurd h0 (by decide)

theorem alloc_ret (hS : StartApart A) {rt : Runtime} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop}
    (h : AllocCallIn rt A C0 WLib.B WLib.K g st P) : P (retG A g st) (retSt A st) := by
  have hd := hS.1
  have hkeep : st.pc ≠ Kraken.label! A.free → retG A g st = g := fun hne ↦ by simp only [retG, hne, ite_false]
  have hrax : st.pc ≠ Kraken.label! "pthread_key_create" → st.pc ≠ Kraken.label! A.posixMemalign →
      reg (retSt A st).data .rax = 0#64 := fun h1 h2 ↦ by simp only [retSt, retWith_rax, h1, h2, or_self, ite_false]
  dsimp only [AllocCallIn] at h
  rcases h with h | h | h | h | h <;> have hpc := h.1
  · have hg : retG A g st = g.free (reg st.data .rdi) := by simp only [retG, hpc, ite_true]
    refine libCallAt_ret h ?_
    rw [hg]
    exact ⟨⟨fun p n hB hp ↦ ⟨hB, hp⟩, fun _ hk ↦ hk⟩, fun _ n hB ↦ ⟨fun _ h ↦ h.2 rfl,
      fun i hi ↦ .inr ⟨n, hB, i, hi, rfl⟩⟩⟩
  · refine libCallAt_ret h ?_
    rw [hkeep (by rw [hpc]; apart)]
    exact ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun h0 ↦ absurd (hrax (by rw [hpc]; apart) (by rw [hpc]; apart)) h0⟩
  · refine libCallAt_ret h ?_
    rw [hkeep (by rw [hpc]; apart)]
    exact ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun h0 ↦ absurd (hrax (by rw [hpc]; apart) (by rw [hpc]; apart)) h0⟩
  · refine libCallAt_ret h ?_
    rw [hkeep (by rw [hpc]; apart)]
    exact fun _ _ ↦ ⟨fun _ ↦ ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun _ _ ↦ rfl⟩,
      fun h0 ↦ absurd (hrax (by rw [hpc]; apart) (by rw [hpc]; apart)) h0⟩
  · refine libCallAt_ret h ?_
    rw [hkeep (by rw [hpc]; apart)]
    have hr : reg (retSt A st).data .rax = 1#64 := by simp only [retSt, retWith_rax, hpc, or_true, ite_true]
    exact ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun h0 ↦ absurd h0 (by rw [hr]; decide)⟩

/-! ## `__errno_location` -/

/-- The bytes that a call of `__errno_location` at `st` reads or writes: its stack. -/
abbrev errnoF (rt : Runtime) (st : MachineState) (q : BitVec 64) : Prop :=
  libRd rt (fun _ _ ↦ False) st.data q ∨ libWr rt (fun _ _ ↦ False) st.data q

theorem errno_mono {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s) (h : ErrnoCallIn rt C0 off tb g st P) :
    ErrnoCallIn rt C0 off tb g st Q := by
  dsimp only [ErrnoCallIn] at h ⊢
  exact libCallAt_mono hPQ h

theorem errno_frame {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : ErrnoCallIn rt C0 off tb g st P) :
    ErrnoCallIn rt C0 off tb g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt (fun _ _ ↦ False) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [ErrnoCallIn] at h ⊢
  exact libCallAt_frame (fun _ _ h ↦ h.elim) h

theorem errno_agree {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} {d : DataMem} (h : ErrnoCallIn rt C0 off tb g st P)
    (hag : ∀ q, errnoF rt st q → st.data.dmem.get? q = d.get? q) :
    ErrnoCallIn rt C0 off tb g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, errnoF rt st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  dsimp only [ErrnoCallIn] at h ⊢
  exact libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ _ hq ↦ hq) hag
    (fun _ hp ↦ hp) (fun _ _ _ _ hp ↦ hp) h

/-- The witness's `__errno_location` returns `tb + off`, the library's state and memory as they were. -/
theorem errno_ret {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : ErrnoCallIn rt C0 off tb g st P) :
    P g (retWith st.data (tb + off) st.data.dmem) := by
  dsimp only [ErrnoCallIn] at h
  exact libCallAt_ret h ⟨rfl, by simp only [retWith_rax]⟩

/-! ## The witness's library -/

open Classical in
/-- The library's calls: `StartCallIn` at a worker's start's entries, `AllocCallIn` at the allocator's,
`ErrnoCallIn` at `__errno_location`, else as `wCall`. -/
noncomputable def sCall (A : AllocEntries) (rt : Runtime) (off tb : BitVec 64) (g : WLib Th) (st : MachineState)
    (P : WLib Th → MachineState → Prop) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then StartCallIn rt C0 WLib.B WLib.K g st P
  else if HeapPc A st.pc ∧ ¬ MemPc st.pc then AllocCallIn rt A C0 WLib.B WLib.K g st P
  else if st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc then ErrnoCallIn rt C0 off tb g st P
  else wCall rt tb st (P g)

open Classical in
/-- Their reads. -/
noncomputable def sRd (A : AllocEntries) (rt : Runtime) (g : WLib Th) (st : MachineState) (q : BitVec 64) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then libRd rt (startR st.pc) st.data q
  else if HeapPc A st.pc ∧ ¬ MemPc st.pc then libRd rt (heapR A WLib.B g st.pc) st.data q
  else if st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc then libRd rt (fun _ _ ↦ False) st.data q
  else wRd rt st q

open Classical in
/-- Their writes. -/
noncomputable def sWr (A : AllocEntries) (rt : Runtime) (g : WLib Th) (st : MachineState) (q : BitVec 64) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then libWr rt (startW st.pc) st.data q
  else if HeapPc A st.pc ∧ ¬ MemPc st.pc then libWr rt (heapW A WLib.B g st.pc) st.data q
  else if st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc then libWr rt (fun _ _ ↦ False) st.data q
  else wWr rt st q

theorem s_mono (A : AllocEntries) (rt : Runtime) (off tb : BitVec 64) (g : WLib Th) (st : MachineState)
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s) (h : sCall A rt off tb g st P) :
    sCall A rt off tb g st Q := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, hs, and_self, not_false_eq_true, ite_true] at h ⊢
    exact start_mono hPQ h
  by_cases hh : HeapPc A st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true hh)] at h ⊢
    exact alloc_mono hPQ h
  by_cases he : st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_left_of_eq_true _ _ (eq_true he)] at h ⊢
    exact errno_mono hPQ h
  · simp only [sCall, hs, hh, he, ite_false] at h ⊢
    exact w_mono rt tb st (hPQ g) h

theorem s_frame (A : AllocEntries) (rt : Runtime) (off tb : BitVec 64) (g : WLib Th) (st : MachineState)
    (P : WLib Th → MachineState → Prop) (h : sCall A rt off tb g st P) :
    sCall A rt off tb g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ sWr A rt g st q ∨ g.O q ∨ g'.O q) := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · have hw : sWr A rt g st = libWr rt (startW st.pc) st.data :=
      funext fun q ↦ by simp only [sWr, hs, and_self, not_false_eq_true, ite_true]
    rw [hw]
    simp only [sCall, hs, and_self, not_false_eq_true, ite_true] at h ⊢
    exact start_frame h
  by_cases hh : HeapPc A st.pc ∧ ¬ MemPc st.pc
  · have hw : sWr A rt g st = libWr rt (heapW A WLib.B g st.pc) st.data :=
      funext fun q ↦ by
        simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true hh)]
    rw [hw]
    simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true hh)] at h ⊢
    exact alloc_frame h
  by_cases he : st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc
  · have hw : sWr A rt g st = libWr rt (fun _ _ ↦ False) st.data :=
      funext fun q ↦ by
        simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
          ite_eq_left_of_eq_true _ _ (eq_true he)]
    rw [hw]
    simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_left_of_eq_true _ _ (eq_true he)] at h ⊢
    exact errno_frame h
  · have hw : sWr A rt g st = wWr rt st := funext fun q ↦ by simp only [sWr, hs, hh, he, ite_false]
    rw [hw]
    simp only [sCall, hs, hh, he, ite_false] at h ⊢
    exact w_mono rt tb st (fun _ hs ↦ ⟨hs.1, fun q hq ↦ hs.2 q fun h ↦ hq (.inl h)⟩) (w_frame rt tb st _ h)

theorem s_agree (A : AllocEntries) (rt : Runtime) (off tb : BitVec 64) (g : WLib Th) (st : MachineState)
    (P : WLib Th → MachineState → Prop) (d : DataMem) (h : sCall A rt off tb g st P)
    (hag : ∀ q, sRd A rt g st q ∨ sWr A rt g st q → st.data.dmem.get? q = d.get? q) :
    sCall A rt off tb g ⟨{ st.data with dmem := d }, st.pc⟩ fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, sRd A rt g st q ∨ sWr A rt g st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, sRd, sWr, hs, and_self, not_false_eq_true, ite_true] at h hag ⊢
    exact start_agree h hag
  by_cases hh : HeapPc A st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, sRd, sWr, ite_eq_right_of_eq_false _ _ (eq_false hs),
      ite_eq_left_of_eq_true _ _ (eq_true hh)] at h hag ⊢
    exact alloc_agree h hag
  by_cases he : st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc
  · simp only [sCall, sRd, sWr, ite_eq_right_of_eq_false _ _ (eq_false hs),
      ite_eq_right_of_eq_false _ _ (eq_false hh), ite_eq_left_of_eq_true _ _ (eq_true he)] at h hag ⊢
    exact errno_agree h hag
  · simp only [sCall, sRd, sWr, hs, hh, he, ite_false] at h hag ⊢
    exact w_agree rt tb st (P g) d h hag

/-- **The library's contracts exist together**: under `LibApart` and `StartApart A`, for every distance `off` of a
thread's `errno` word from its block, one `LibCalls` is `MemCallIn` at the memory functions (`MemCalls`), `TlsCall`
at `__tls_get_addr` (`TlsCalls`), `ErrnoCallIn` at `__errno_location` (`ErrnoCalls`), `StartCallIn` at the entries
of a worker's start (`StartCalls`) and `AllocCallIn` at the allocator `A`'s (`AllocCalls`), each call whose
contract's premises hold returning, leaves no streaming store unfenced (`OthersFenced`) and owns none of `Th`
(`OwnApart`). -/
theorem libCalls_all_exist (hA : LibApart) (hS : StartApart A) (rt : Runtime) (off : BitVec 64)
    (Th : BitVec 64 → Prop) :
    ∃ C : LibCalls (WLib Th), MemCalls rt C ∧ TlsCalls C ∧ ErrnoCalls rt C off ∧ StartCalls rt C WLib.B WLib.K ∧
      AllocCalls rt A C WLib.B WLib.K ∧ (∀ lib, OthersFenced lib C) ∧ OwnApart C Th := by
  have htls : ∀ (st : MachineState), st.pc = Kraken.label! "__tls_get_addr@PLT" → ¬ MemPc st.pc :=
    fun st h hm ↦ hA.ne.2.2.2.2.2.2 _ hm h
  refine ⟨⟨sCall A rt off, fun _ ↦ sRd A rt, fun _ ↦ sWr A rt, WLib.O, fun _ ↦ True,
    fun tb g st _ h ↦ s_mono A rt off tb g st (fun _ _ hs ↦ ⟨hs, fun _ ↦ trivial⟩) h,
    fun tb g st _ _ hPQ h ↦ s_mono A rt off tb g st hPQ h, s_frame A rt off, s_agree A rt off, fun _ _ _ ↦ true⟩,
    fun tb g st hm ↦ ⟨?_, ?_, fun P ↦ ?_, rfl⟩, fun tb g st P h ↦ ?_, fun tb g st he ↦ ?_, fun tb g st hs ↦ ?_,
    ⟨fun g p n n' ↦ g.uniq p n n', fun tb g st hs ↦ ?_⟩, fun _ _ _ _ _ _ ↦ rfl,
    fun g q hq ho ↦ (g.ohole q ho).2 hq⟩
  · funext q; simp only [sRd, hm, not_true_eq_false, and_false, ite_false, wRd, ite_true]
  · funext q; simp only [sWr, hm, not_true_eq_false, and_false, ite_false, wWr, ite_true]
  · simp only [sCall, hm, not_true_eq_false, and_false, ite_false, wCall, ite_true]
  · -- `__tls_get_addr`
    have hn1 : ¬ StartPc st.pc := fun h' ↦ hS.2 _ (start_mem h') (by simp [h])
    have hn2 : ¬ HeapPc A st.pc := fun h' ↦ hS.2 _ (heap_mem h') (by simp [h])
    have hn3 : ¬ st.pc = Kraken.label! "__errno_location" := fun e ↦
      hS.2 _ errno_mem (by rw [← e, h]; simp)
    simp only [sCall, hn1, hn2, hn3, false_and, ite_false, wCall, htls st h]
  · -- `__errno_location`
    have hn1 : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h ↦ errno_not_start hS (by rw [← he]; exact h.1)
    have hn2 : ¬ (HeapPc A st.pc ∧ ¬ MemPc st.pc) := fun h ↦ errno_not_heap hS (by rw [← he]; exact h.1)
    have he' : st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc :=
      ⟨he, not_mem_of hS (by rw [he]; exact errno_mem)⟩
    have hc : ∀ P, sCall A rt off tb g st P = ErrnoCallIn rt C0 off tb g st P := fun P ↦ by
      simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_left_of_eq_true _ _ (eq_true he')]
    refine ⟨?_, ?_, fun P ↦ Iff.of_eq (hc P), fun _ ↦ ⟨g, retWith st.data (tb + off) st.data.dmem,
      fun P hP ↦ errno_ret (cast (hc P) hP)⟩⟩
    · funext q
      simp only [sRd, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_left_of_eq_true _ _ (eq_true he')]
    · funext q
      simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_left_of_eq_true _ _ (eq_true he')]
  · -- a worker's start
    have hs' : StartPc st.pc ∧ ¬ MemPc st.pc := ⟨hs, not_mem_of hS (start_mem hs)⟩
    refine ⟨?_, ?_, fun P ↦ ?_, fun _ ↦ ⟨retG A g st, retSt A st, fun P hP ↦ ?_⟩⟩
    · funext q; simp only [sRd, hs', and_self, not_false_eq_true, ite_true]
    · funext q; simp only [sWr, hs', and_self, not_false_eq_true, ite_true]
    · simp only [sCall, hs', and_self, not_false_eq_true, ite_true] <;> exact Iff.rfl
    · simp only [sCall, hs', and_self, not_false_eq_true, ite_true] at hP
      exact start_ret hS hP
  · -- the allocator
    have hn : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h ↦ heap_not_start hS hs h.1
    have hs' : HeapPc A st.pc ∧ ¬ MemPc st.pc := ⟨hs, not_mem_of hS (heap_mem hs)⟩
    refine ⟨?_, ?_, fun P ↦ ?_, fun _ ↦ ⟨retG A g st, retSt A st, fun P hP ↦ ?_⟩⟩
    · funext q; simp only [sRd, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')]
    · funext q; simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')]
    · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')] <;>
        exact Iff.rfl
    · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')] at hP
      exact alloc_ret hS hP

end

end ProverAsm.Threads.Start
