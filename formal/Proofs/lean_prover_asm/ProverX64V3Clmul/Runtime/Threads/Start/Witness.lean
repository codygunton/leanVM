import ProverX64V3Clmul.Runtime.Threads.Site.Witness
import ProverAsm.Runtime.LibcWitness.Steps

/-!
# The library's contracts are no vacuous hypotheses (threads)

`libCalls_all_exist`: under `LibApart`, `StartApart glibcAlloc` and `OtherApart`, for any distance `off` of a
thread's `errno` word from its block, one `LibCalls` exists that is at once `MemCalls`, `TlsCalls`, `ErrnoCalls`,
`StartCalls`, `AllocCalls` and `OtherCalls` (group A of `otherRows`, under `OtherApart` too), fences everywhere
(`OthersFenced`), unmaps no byte of the caller's that it does not own after a call (`MapsKept`) and owns none of any
given threads' own bytes `Th` (`OwnApart`), and so meets `LibCalls`'s own `frame` and `agree` at the entries of a
worker's start, of `__errno_location`, of the allocator and of group A too. Its library's state (`WLib Th`) is live
blocks (one size for each address), live keys and owned bytes, none of the hole or of `Th`; it is always in order.

- `libCallAt_frame`: a call by `LibCallAt` changes only `libWr` and the library's bytes;
- `libCallAt_agree`: from a memory that agrees on a set `F` that holds its footprint, every return is one from the
  old memory with the same registers, agreeing with it on `F`: the old memory with the return's bytes of `F`, of the
  library after the call and of the library before it that the return maps merged in (`mergeIf`, `mergeL`);
- `libCallAt_retW`: a call returns to the state `retWith` builds, its memory as it was, when that state meets the
  contract's post. The pthread calls and the allocations return an error, or nothing; `free` frees;
  `__errno_location` returns `tb + off`;
- `libCallAt_retM`: the same with a memory that differs from the old one only on the call's footprint `W` and maps
  the same bytes.

The witness's `malloc` exercises both of its contract's outcomes: when the library owns the `n` bytes at `mallocAt`,
mapped and in no live block (`MallocOk`), it hands them out as a live block (`WLib.alloc`, `malloc_handed`); else it
fails with `ENOMEM` in the thread's `errno` word (`setErrno`, `malloc_enomem`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Site

/-! ## The witness's library -/

/-- **The witness's state of the library**, the threads' own bytes being `Th`: live blocks `B`, one size for each
address, apart from each other, live keys `K`, and owned bytes `O`, none in a live block; no live block and no owned
byte is in the hole, in `Th` or in `[2 ^ 56, 2 ^ 64 - 2 ^ 56)` (`NoNonCanonical`). -/
structure WLib (Th : BitVec 64 → Prop) where
  B : BitVec 64 → Nat → Prop
  K : Nat → Prop
  O : BitVec 64 → Prop
  uniq : ∀ p n n', B p n → B p n' → n = n'
  bhole : ∀ p n, B p n → ∀ i < n, ¬ InHole (p + BitVec.ofNat 64 i) ∧ ¬ Th (p + BitVec.ofNat 64 i)
  ohole : ∀ q, O q → ¬ InHole q ∧ ¬ Th q
  disj : ∀ a n b m, B a n → B b m → a ≠ b → ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j
  bo : ∀ p n, B p n → ∀ i < n, ¬ O (p + BitVec.ofNat 64 i)
  bcan : ∀ p n, B p n → ∀ i < n, (p + BitVec.ofNat 64 i).toNat < 2 ^ 56 ∨
    2 ^ 64 - 2 ^ 56 ≤ (p + BitVec.ofNat 64 i).toNat
  ocan : ∀ q, O q → q.toNat < 2 ^ 56 ∨ 2 ^ 64 - 2 ^ 56 ≤ q.toNat

variable {Th : BitVec 64 → Prop}

/-- `free(p)` on it: the block at `p` is live no more, and its bytes are the library's. -/
def WLib.free (g : WLib Th) (p : BitVec 64) : WLib Th where
  B a n := g.B a n ∧ a ≠ p
  K := g.K
  O q := g.O q ∨ ∃ n, g.B p n ∧ ∃ i < n, q = p + BitVec.ofNat 64 i
  uniq a n n' h h' := g.uniq a n n' h.1 h'.1
  bhole a n h := g.bhole a n h.1
  ohole q h := h.elim (g.ohole q) fun ⟨n, hB, i, hi, e⟩ ↦ e ▸ g.bhole p n hB i hi
  disj a n b m ha hb hab := g.disj a n b m ha.1 hb.1 hab
  bo a n h i hi ho := ho.elim (g.bo a n h.1 i hi) fun ⟨n', hB, j, hj, e⟩ ↦ g.disj a n p n' h.1 hB h.2 i hi j hj e
  bcan a n h := g.bcan a n h.1
  ocan q h := h.elim (g.ocan q) fun ⟨n, hB, i, hi, e⟩ ↦ e ▸ g.bcan p n hB i hi

/-- The address at which the witness's `malloc` hands out a block: a multiple of 16. -/
def mallocAt : BitVec 64 := 0x10000#64

theorem mallocAt_aligned (n : Nat) : MallocAligned n mallocAt := fun k hk _ ↦ by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The witness's `malloc` of `n` bytes can succeed** on the library's state `g` and the memory `d`: `n > 0`, no block
at `mallocAt` is live, and the `n` bytes there do not wrap, are data memory and are the library's, fewer than `2 ^ 56`
of them and ending at or below `2 ^ 56` (`Handed`'s bounds). -/
def MallocOk (g : WLib Th) (d : DataMem) (n : Nat) : Prop :=
  0 < n ∧ (∀ n', ¬ g.B mallocAt n') ∧ NoWrap mallocAt n ∧ Mapped d mallocAt n ∧
    (∀ i < n, g.O (mallocAt + BitVec.ofNat 64 i)) ∧ n < 2 ^ 56 ∧ mallocAt.toNat + n ≤ 2 ^ 56

/-- `malloc(n)` on it, from the memory `d`: when it can succeed (`MallocOk`), the `n` bytes at `mallocAt` are a live
block and the library's no more; else nothing changes but as the propositions say. -/
def WLib.alloc (g : WLib Th) (d : DataMem) (n : Nat) : WLib Th where
  B a m := g.B a m ∨ (MallocOk g d n ∧ a = mallocAt ∧ m = n)
  K := g.K
  O q := g.O q ∧ ¬ (MallocOk g d n ∧ ∃ i < n, q = mallocAt + BitVec.ofNat 64 i)
  uniq a m m' h h' := by
    rcases h with h | ⟨hc, rfl, rfl⟩
    · rcases h' with h' | ⟨hc', he, -⟩
      · exact g.uniq _ _ _ h h'
      · exact (hc'.2.1 m (he ▸ h)).elim
    · rcases h' with h' | ⟨-, -, rfl⟩
      · exact (hc.2.1 m' h').elim
      · rfl
  bhole a m h i hi := by
    rcases h with h | ⟨hc, rfl, rfl⟩
    · exact g.bhole a m h i hi
    · exact g.ohole _ (hc.2.2.2.2.1 i hi)
  ohole q h := g.ohole q h.1
  disj a m b m' ha hb hab i hi j hj e := by
    rcases ha with ha | ⟨hc, rfl, rfl⟩
    · rcases hb with hb | ⟨hc', rfl, rfl⟩
      · exact g.disj a m b m' ha hb hab i hi j hj e
      · exact g.bo a m ha i hi (e ▸ hc'.2.2.2.2.1 j hj)
    · rcases hb with hb | ⟨-, rfl, -⟩
      · exact g.bo b m' hb j hj (e ▸ hc.2.2.2.2.1 i hi)
      · exact hab rfl
  bo a m h i hi ho := by
    rcases h with h | ⟨hc, rfl, rfl⟩
    · exact g.bo a m h i hi ho.1
    · exact ho.2 ⟨hc, i, hi, rfl⟩
  bcan a m h i hi := by
    rcases h with h | ⟨hc, rfl, rfl⟩
    · exact g.bcan a m h i hi
    · exact g.ocan _ (hc.2.2.2.2.1 i hi)
  ocan q h := g.ocan q h.1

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

/-- **The bytes that a return from a memory that agrees on `F` takes from the return's memory `d'`**
(`libCallAt_agree`): those of `F`, those the library owns after the call, and those it owned before that are data
memory in `d'`. A byte the library gave up and unmapped, outside `F`, keeps the old memory's value, so that the merged
return unmaps no byte the library does not own after it. -/
abbrev mergeL (F : BitVec 64 → Prop) (g g' : WLib Th) (d' : DataMem) (q : BitVec 64) : Prop :=
  F q ∨ g'.O q ∨ (g.O q ∧ (d'.get? q).isSome)

/-- A return from `st` to `st'` keeps every byte of data memory that the library does not own after it (`MapsKept`). -/
abbrev Maps (g' : WLib Th) (st st' : MachineState) : Prop :=
  ∀ q, ¬ g'.O q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome

/-- **A return that changes only `W` and the library's bytes maps no non-canonical byte** when `W` is data memory
(`MapsKept`): the library owns none of them. -/
theorem maps_nc {g g' : WLib Th} {W : BitVec 64 → Prop} {d d' : DataMem}
    (hso : SameOutside d d' fun q ↦ W q ∨ g.O q ∨ g'.O q) (hnc : NoNonCanonical d)
    (hw : ∀ q, W q → (d.get? q).isSome) : NoNonCanonical d' := fun q h1 h2 ↦ by
  by_cases hq : W q ∨ g.O q ∨ g'.O q
  · rcases hq with hq | hq | hq
    · have a := hnc q h1 h2
      have b := hw q hq
      rw [Option.isNone_iff_eq_none] at a
      rw [a] at b
      exact absurd b (by decide)
    · have := g.ocan q hq; omega
    · have := g'.ocan q hq; omega
  · rw [hso q hq]; exact hnc q h1 h2

/-! ## A call's frame, its agreement and its return -/

section
variable [Host] {rt : Runtime} {l : Label} {R W Rel : MachineData → BitVec 64 → Prop}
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
      Post g' st.data { m' with dmem := mergeIf st.data.dmem m'.dmem (mergeL F g g' m'.dmem) })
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
  let H : BitVec 64 → Prop := mergeL F g g' st'.data.dmem
  let s₁ : MachineState := ⟨{ st'.data with dmem := mergeIf st.data.dmem st'.data.dmem H }, st'.pc⟩
  have hin : ∀ q, H q → s₁.data.dmem.get? q = st'.data.dmem.get? q := fun q hq ↦ mergeIf_in hq
  have hout : ∀ q, ¬ H q → s₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ mergeIf_out hq
  -- a byte of `H` that the library owns in neither state is a byte of `F`
  have hFo : ∀ q, H q → ¬ g.O q → ¬ g'.O q → F q := fun q hq h1 h2 ↦
    hq.elim id fun h ↦ h.elim (absurd · h2) fun h ↦ absurd h.1 h1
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
  · -- a byte of data memory outside `Rel` that the library does not own after the call stays data memory
    by_cases hH : H q
    · rw [hin q hH]
      rcases hH with hFq | hO' | ⟨-, hm⟩
      · exact hkept q (fun h ↦ hq (h.imp_right (hRel q).1))
          (by show (d.get? q).isSome; rw [← hag q hFq]; exact hs)
      · exact (hq (.inl hO')).elim
      · exact hm
    · rw [hout q hH]; exact hs
  · -- the hole stays unmapped: the library owns none of it
    by_cases hH : H q
    · have hFq := hFo q hH (fun h ↦ (g.ohole q h).1 hh) (fun h ↦ (g'.ohole q h).1 hh)
      rw [hin q hH]
      exact hhole q hh (by show (d.get? q).isNone; rw [← hag q hFq]; exact hn)
    · rw [hout q hH]; exact hn

/-! ### A fatal end (`FatalEnd`) -/

section
variable {B : WLib Th → BitVec 64 → Nat → Prop} {K : WLib Th → Nat → Prop}

theorem fatal_mono {lib : Int64 → Prop} {g : WLib Th} {st : MachineState} {P Q : WLib Th → MachineState → Prop}
    (hPQ : ∀ g' s, P g' s → Q g' s) (h : FatalEnd rt C0 lib B K W g st P) : FatalEnd rt C0 lib B K W g st Q :=
  fun g' st' h0 hl h1 h2 h3 h4 h5 ↦ hPQ _ _ (h g' st' h0 hl h1 h2 h3 h4 h5)

/-- **A fatal end unmaps no byte that the library does not own at the end** (`MapsKept`). -/
theorem fatal_maps {lib : Int64 → Prop} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop}
    (h : FatalEnd rt C0 lib B K W g st P) : FatalEnd rt C0 lib B K W g st fun g' st' ↦ P g' st' ∧ Maps g' st st' :=
  fun g' st' h0 hl h1 h2 h3 h4 h5 ↦ ⟨h g' st' h0 hl h1 h2 h3 h4 h5, h4⟩

/-- **A call by `LibCallAt` with no byte released (`Rel`) unmaps no byte that the library does not own after it**
(`MapsKept`). -/
theorem libCallAt_maps {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop}
    (hRel : ∀ m q, ¬ Rel m q) (h : LibCallAt rt C0 l R W Rel Pre Post g st P) :
    LibCallAt rt C0 l R W Rel Pre Post g st fun g' st' ↦ P g' st' ∧ Maps g' st st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun g' st' hr ↦ ⟨h8 g' st' hr, fun q hq hs ↦
    hr.2.2.2.1.2 q (fun h ↦ h.elim hq (hRel _ q)) hs⟩⟩

/-- **A fatal end changes only `libWr` and the library's bytes**, of any `W'` that holds its `W`. -/
theorem fatal_frame {lib : Int64 → Prop} {g : WLib Th} {W' : MachineData → BitVec 64 → Prop} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (hW : ∀ q, W st.data q → W' st.data q) (h : FatalEnd rt C0 lib B K W g st P) :
    FatalEnd rt C0 lib B K W g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt W' st.data q ∨ g.O q ∨ g'.O q) :=
  fun g' st' h0 hl h1 h2 h3 h4 h5 ↦ ⟨h g' st' h0 hl h1 h2 h3 h4 h5, fun q hq ↦
    h3 q fun hw ↦ hq (hw.imp_left (Or.imp_right (hW q)))⟩

/-- **A fatal end from a memory that agrees on `F`** (`libCallAt_agree`'s): `F` holding the call's stack, every fatal
end from the view is one from the old memory with the same registers and place, that agrees with it on `F`. -/
theorem fatal_agree {lib : Int64 → Prop} {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop}
    {d : DataMem} {F : BitVec 64 → Prop} (hW : ∀ q, W { st.data with dmem := d } q ↔ W st.data q)
    (hS : ∀ q, scratchRet st.data rt.budget q → F q) (hag : ∀ q, F q → st.data.dmem.get? q = d.get? q)
    (h : FatalEnd rt C0 lib B K W g st P) :
    FatalEnd rt C0 lib B K W g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧ ∀ q, F q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  intro g' st' hown hlk hfs hrs hso hk hhole
  let H : BitVec 64 → Prop := mergeL F g g' st'.data.dmem
  let s₁ : MachineState := ⟨{ st'.data with dmem := mergeIf st.data.dmem st'.data.dmem H }, st'.pc⟩
  have hin : ∀ q, H q → s₁.data.dmem.get? q = st'.data.dmem.get? q := fun q hq ↦ mergeIf_in hq
  have hout : ∀ q, ¬ H q → s₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ mergeIf_out hq
  have hFo : ∀ q, H q → ¬ g.O q → ¬ g'.O q → F q := fun q hq h1 h2 ↦
    hq.elim id fun h ↦ h.elim (absurd · h2) fun h ↦ absurd h.1 h1
  have hret : retOf s₁.data = retOf st'.data :=
    ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ hin _ (.inl (hS _ (hrs j hj)))
  refine ⟨s₁, h g' s₁ hown hlk ⟨hfs.1, hret ▸ hfs.2⟩ hrs (fun q hq ↦ ?_) (fun q hq hs ↦ ?_) (fun q hh hn ↦ ?_), rfl,
    rfl, fun q hq ↦ hin q (.inl hq)⟩
  · -- outside `libWr` and the library's bytes the end is the old memory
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
  · -- a byte of data memory that the library does not own at the end stays data memory
    by_cases hH : H q
    · rw [hin q hH]
      rcases hH with hFq | hO' | ⟨-, hm⟩
      · exact hk q hq (by show (d.get? q).isSome; rw [← hag q hFq]; exact hs)
      · exact absurd hO' hq
      · exact hm
    · rw [hout q hH]; exact hs
  · -- the hole stays unmapped: the library owns none of it
    by_cases hH : H q
    · have hFq := hFo q hH (fun h ↦ (g.ohole q h).1 hh) (fun h ↦ (g'.ohole q h).1 hh)
      rw [hin q hH]
      exact hhole q hh (by show (d.get? q).isNone; rw [← hag q hFq]; exact hn)
    · rw [hout q hH]; exact hn

end

/-- **A call returns** to `retWith`'s state, its memory as it was, when that state meets the contract's post. -/
theorem libCallAt_retW {g g' : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} {rax : BitVec 64}
    (h : LibCallAt rt C0 l R W Rel Pre Post g st P) (hP : Post g' st.data (retWith st.data rax st.data.dmem).data) :
    P g' (retWith st.data rax st.data.dmem) :=
  let ⟨_, _, _, hdf, _, _, _, hpost⟩ := h
  hpost g' _ ⟨rfl, retWith_rsp _ _ _, fun _ _ ↦ rfl, ⟨(retWith_saved st.data rax fun _ h ↦ h).1, fun _ _ h ↦ h⟩,
    fun _ _ h ↦ h, hdf, hP⟩

/-- **A call returns** to `retWith`'s state with the memory `d`, when `d` differs from the old memory only on the
call's footprint `W`, maps the same bytes, and that state meets the contract's post. -/
theorem libCallAt_retM {g g' : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} {rax : BitVec 64}
    {d : DataMem} (h : LibCallAt rt C0 l R W Rel Pre Post g st P)
    (hW : ∀ q, ¬ W st.data q → d.get? q = st.data.dmem.get? q)
    (hS : ∀ q, (d.get? q).isSome = (st.data.dmem.get? q).isSome)
    (hP : Post g' st.data (retWith st.data rax d).data) : P g' (retWith st.data rax d) :=
  let ⟨_, _, _, hdf, _, _, _, hpost⟩ := h
  hpost g' _ ⟨rfl, retWith_rsp _ _ _, fun q hq ↦ hW q fun h ↦ hq (.inl (.inr h)),
    ⟨(retWith_saved st.data rax fun q h ↦ (hS q).trans h).1, fun q _ h ↦ (hS q).trans h⟩, fun q _ hn ↦ by
      show (d.get? q).isNone
      have := hS q
      revert hn this
      cases d.get? q <;> cases st.data.dmem.get? q <;> simp, hdf, hP⟩

omit [Host] in
/-- A block handed out stays one in a memory that has the return's bytes of `mergeL`, `Old`'s among them. -/
theorem handed_tr {g g' : WLib Th} {Old F : BitVec 64 → Prop} {a0 : DataMem} {m' : MachineData} {p : BitVec 64}
    {n : Nat} (hOld : ∀ q, Old q → F q) (h : Handed C0 WLib.B Old g g' m' p n) :
    Handed C0 WLib.B Old g g' { m' with dmem := mergeIf a0 m'.dmem (mergeL F g g' m'.dmem) } p n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, fun i hi ↦ ?_, h5, h6, h7⟩
  show ((mergeIf a0 m'.dmem (mergeL F g g' m'.dmem)).get? (p + BitVec.ofNat 64 i)).isSome
  rw [mergeIf_in ((h3 i hi).1.elim (fun h ↦ .inr (.inr ⟨h, h4 i hi⟩)) fun h ↦ .inl (hOld _ h))]
  exact h4 i hi

end

/-! ## The entries apart -/

section
variable [Host] {A : AllocEntries}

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
abbrev startF (rt : Runtime) (e : BitVec 64) (st : MachineState) (q : BitVec 64) : Prop :=
  libRd rt (startR st.pc) st.data q ∨ libWr rt (startW e st.pc) st.data q

/-- The bytes that a call of the allocator `A` at `st`, the library's state `g`, reads or writes. -/
abbrev heapF (A : AllocEntries) (rt : Runtime) (g : WLib Th) (e : BitVec 64) (st : MachineState) (q : BitVec 64) :
    Prop :=
  libRd rt (heapR A WLib.B g st.pc) st.data q ∨ libWr rt (heapW A WLib.B g e st.pc) st.data q

theorem start_mono {rt : Runtime} {lib : Int64 → Prop} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s)
    (h : StartCallIn rt C0 lib off tb WLib.B WLib.K g st P) :
    StartCallIn rt C0 lib off tb WLib.B WLib.K g st Q := by
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl ⟨libCallAt_mono hPQ h.1, fatal_mono hPQ h.2⟩
  · exact .inr (.inl (libCallAt_mono hPQ h))
  · exact .inr (.inr (.inl (libCallAt_mono hPQ h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_mono hPQ h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_mono hPQ h)))))
  · exact .inr (.inr (.inr (.inr (.inr (libCallAt_mono hPQ h)))))

theorem alloc_mono {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s)
    (h : AllocCallIn rt A C0 off tb WLib.B WLib.K g st P) :
    AllocCallIn rt A C0 off tb WLib.B WLib.K g st Q := by
  dsimp only [AllocCallIn] at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl (libCallAt_mono hPQ h)
  · exact .inr (.inl (libCallAt_mono hPQ h))
  · exact .inr (.inr (.inl (libCallAt_mono hPQ h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_mono hPQ h))))
  · exact .inr (.inr (.inr (.inr (libCallAt_mono hPQ h))))

theorem start_frame {rt : Runtime} {lib : Int64 → Prop} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : StartCallIn rt C0 lib off tb WLib.B WLib.K g st P) :
    StartCallIn rt C0 lib off tb WLib.B WLib.K g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem
        (fun q ↦ libWr rt (startW (tb + off) st.pc) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl ⟨libCallAt_frame (fun hpc q hq ↦ .inr ⟨.inl hpc, hq⟩) h.1,
      fatal_frame (fun q hq ↦ .inr ⟨.inl h.1.1, hq⟩) h.2⟩
  · exact .inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h))
  · exact .inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_frame (fun hpc q hq ↦ .inr ⟨.inr hpc, hq⟩) h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_frame (fun _ _ h ↦ h.elim) h)))))
  · exact .inr (.inr (.inr (.inr (.inr (libCallAt_frame (fun hpc q hq ↦ .inl ⟨hpc, hq⟩) h)))))

theorem alloc_frame {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : AllocCallIn rt A C0 off tb WLib.B WLib.K g st P) :
    AllocCallIn rt A C0 off tb WLib.B WLib.K g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem
        (fun q ↦ libWr rt (heapW A WLib.B g (tb + off) st.pc) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [AllocCallIn] at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl (libCallAt_frame (fun hpc q hq ↦ .inl ⟨.inr hpc, hq⟩) h)
  · exact .inr (.inl (libCallAt_frame (fun hpc q hq ↦ .inr (.inr ⟨.inl hpc, hq⟩)) h))
  · exact .inr (.inr (.inl (libCallAt_frame (fun hpc q hq ↦ .inr (.inr ⟨.inr (.inl hpc), hq⟩)) h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_frame (fun hpc q hq ↦ hq.elim (fun h ↦ .inl ⟨.inl hpc, h⟩)
      fun h ↦ .inr (.inr ⟨.inr (.inr (.inl hpc)), h⟩)) h))))
  · exact .inr (.inr (.inr (.inr (libCallAt_frame (fun hpc q hq ↦ hq.elim (fun h ↦ .inr (.inl ⟨hpc, h⟩))
      fun h ↦ .inr (.inr ⟨.inr (.inr (.inr hpc)), h⟩)) h))))

theorem start_agree {rt : Runtime} {lib : Int64 → Prop} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} {d : DataMem} (h : StartCallIn rt C0 lib off tb WLib.B WLib.K g st P)
    (hag : ∀ q, startF rt (tb + off) st q → st.data.dmem.get? q = d.get? q) :
    StartCallIn rt C0 lib off tb WLib.B WLib.K g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, startF rt (tb + off) st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  have hG : ∀ (R W : MachineData → BitVec 64 → Prop), (∀ q, R st.data q → startR st.pc st.data q) →
      (∀ q, W st.data q → startW (tb + off) st.pc st.data q) → ∀ q,
      libRd rt R st.data q ∨ libWr rt W st.data q → startF rt (tb + off) st q :=
    fun R W hR hW q hq ↦ hq.imp (Or.imp_right (hR q)) (Or.imp_right (hW q))
  have hmap : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, startF rt (tb + off) st (a + BitVec.ofNat 64 i)) →
      Mapped st.data.dmem a n → Mapped d a n :=
    fun hF hm ↦ mapped_tr hm fun i hi ↦ hag _ (hF i hi)
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl ⟨libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ .inr ⟨.inl hpc, hq⟩) hag (fun _ hp ↦ hp)
      (fun _ _ _ _ hp ↦ hp) h.1,
      fatal_agree (fun _ ↦ Iff.rfl) (fun q hq ↦ .inl (.inl hq)) hag h.2⟩
  · exact .inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ _ _ hp ↦ hp) h))
  · refine .inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun q hq ↦ ⟨hpc, hq⟩) fun _ h ↦ h.elim) hag (fun hpc hp ↦ ?_) (fun _ _ _ _ hp ↦ hp) h)))
    obtain ⟨hm, hnw, i, hi, hz⟩ := hp
    have hin : ∀ j < 16, startF rt (tb + off) st (reg st.data .rsi + BitVec.ofNat 64 j) :=
      fun j hj ↦ .inl (.inr ⟨hpc, inRange_add hj (by decide)⟩)
    exact ⟨hmap hin hm, hnw, i, hi, by rw [← hag _ (hin i hi)]; exact hz⟩
  · exact .inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ .inr ⟨.inr hpc, hq⟩) hag (fun _ hp ↦ hp)
      (fun _ _ _ _ hp ↦ hp) h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun _ ↦ hG _ _ (fun _ h ↦ h.elim) fun _ h ↦ h.elim) hag (fun _ hp ↦ hp) (fun _ _ _ _ hp ↦ hp) h)))))
  · have hout : ∀ (hpc : st.pc = Kraken.label! "pthread_key_create") j, j < 4 →
        startF rt (tb + off) st (reg st.data .rdi + BitVec.ofNat 64 j) :=
      fun hpc j hj ↦ .inr (.inr (.inl ⟨hpc, inRange_add hj (by decide)⟩))
    refine .inr (.inr (.inr (.inr (.inr (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ .inl ⟨hpc, hq⟩) hag (fun hpc hp ↦ ?_)
      (fun hpc _ g' m' hp ↦ ?_) h)))))
    · obtain ⟨hm, hnw, hga, hs⟩ := hp
      exact ⟨hmap (hout hpc) hm, hnw, hga, hs⟩
    · refine ⟨hp.1, fun h0 ↦ ?_⟩
      obtain ⟨n, ⟨hm, hw⟩, hk, hnk⟩ := hp.2 h0
      have he : ∀ j < 4, (mergeIf st.data.dmem m'.dmem (mergeL (startF rt (tb + off) st) g g' m'.dmem)).get?
          (reg st.data .rdi + BitVec.ofNat 64 j) = m'.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 j) :=
        fun j hj ↦ mergeIf_in (.inl (hout hpc j hj))
      refine ⟨n, ⟨fun j hj ↦ by rw [he j hj]; exact hm j hj, ?_⟩, hk, hnk⟩
      rw [wordOf_congr (d' := m'.dmem) fun j hj ↦ (he j hj)]
      exact hw

theorem alloc_agree {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} {d : DataMem} (h : AllocCallIn rt A C0 off tb WLib.B WLib.K g st P)
    (hag : ∀ q, heapF A rt g (tb + off) st q → st.data.dmem.get? q = d.get? q) :
    AllocCallIn rt A C0 off tb WLib.B WLib.K g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, heapF A rt g (tb + off) st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  have hG : ∀ (R W : MachineData → BitVec 64 → Prop), (∀ q, R st.data q → heapR A WLib.B g st.pc st.data q) →
      (∀ q, W st.data q → heapW A WLib.B g (tb + off) st.pc st.data q) → ∀ q,
      libRd rt R st.data q ∨ libWr rt W st.data q → heapF A rt g (tb + off) st q :=
    fun R W hR hW q hq ↦ hq.imp (Or.imp_right (hR q)) (Or.imp_right (hW q))
  have hmap : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, heapF A rt g (tb + off) st (a + BitVec.ofNat 64 i)) →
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
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ .inr (.inr ⟨.inl hpc, hq⟩)) hag (fun _ hp ↦ hp)
      (fun _ _ g' m' hp ↦ ?_) h))
    exact ⟨hp.1, fun h0 ↦ ⟨handed_tr (fun _ h ↦ h.elim) (hp.2 h0).1, (hp.2 h0).2⟩⟩
  · -- `calloc`
    refine .inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ .inr (.inr ⟨.inr (.inl hpc), hq⟩)) hag (fun _ hp ↦ hp)
      (fun _ _ g' m' hp ↦ ?_) h)))
    refine ⟨hp.1, fun h0 ↦ ⟨handed_tr (fun _ h ↦ h.elim) (hp.2 h0).1, (hp.2 h0).2.1, fun i hi ↦ ?_⟩⟩
    show (mergeIf st.data.dmem m'.dmem (mergeL (heapF A rt g (tb + off) st) g g' m'.dmem)).get? _ = _
    rw [mergeIf_in (.inr (.inr ⟨((hp.2 h0).1.2.2.1 i hi).1.resolve_right id, (hp.2 h0).1.2.2.2.1 i hi⟩))]
    exact (hp.2 h0).2.2 i hi
  · -- `realloc`
    refine .inr (.inr (.inr (.inl (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun q hq ↦ ⟨.inl hpc, hq⟩) fun q hq ↦ hq.elim (fun h ↦ .inl ⟨.inl hpc, h⟩)
        fun h ↦ .inr (.inr ⟨.inr (.inr (.inl hpc)), h⟩)) hag (fun hpc hp ↦ ?_)
      (fun hpc hpre g' m' hp ↦ ?_) h))))
    · obtain ⟨h0, n0, hB, hm, hnw, hs⟩ := hp
      exact ⟨h0, n0, hB, hmap (fun i hi ↦ .inl (.inr ⟨.inl hpc, n0, hB,
        inRange_add hi (by unfold NoWrap at hnw; omega)⟩)) hm, hnw, hs⟩
    · intro n0 hB
      have hn0 : n0 ≤ 2 ^ 64 := by
        obtain ⟨-, n, hB', -, hnw, -⟩ := hpre
        rw [g.uniq _ _ _ hB hB']; unfold NoWrap at hnw; omega
      have hold : ∀ q, InRange (reg st.data .rdi) n0 q → heapF A rt g (tb + off) st q :=
        fun q hq ↦ .inl (.inr ⟨.inl hpc, n0, hB, hq⟩)
      obtain ⟨h1, h2⟩ := hp n0 hB
      refine ⟨fun h0 ↦ ⟨(h1 h0).1, fun i hi ↦ ?_⟩, fun h0 ↦ ?_⟩
      · have hq := hold _ (inRange_add hi hn0)
        show (mergeIf st.data.dmem m'.dmem (mergeL (heapF A rt g (tb + off) st) g g' m'.dmem)).get? _ = _
        rw [mergeIf_in (.inl hq), (h1 h0).2 i hi]
        exact (hag _ hq).symm
      · obtain ⟨ho, hh, hal, hby, hne, hown⟩ := h2 h0
        have heq : NativeRustcX64.bytesOf d (reg st.data .rdi) (min n0 (reg st.data .rsi).toNat) =
            NativeRustcX64.bytesOf st.data.dmem (reg st.data .rdi) (min n0 (reg st.data .rsi).toNat) :=
          bytesOf_tr fun j hj ↦ hag _ (hold _ (inRange_add (by omega) hn0))
        have hby' : BytesAt m'.dmem (reg m' .rax)
            (NativeRustcX64.bytesOf st.data.dmem (reg st.data .rdi) (min n0 (reg st.data .rsi).toNat)) := by
          rw [← heq]; exact hby
        refine ⟨ho, handed_tr hold hh, hal, fun i hi ↦ ?_, hne, hown⟩
        have hk : i < min n0 (reg st.data .rsi).toNat := by simpa [NativeRustcX64.bytesOf] using hi
        have hi' : i < (reg st.data .rsi).toNat := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
        show (mergeIf st.data.dmem m'.dmem (mergeL (heapF A rt g (tb + off) st) g g' m'.dmem)).get? _ = _
        rw [mergeIf_in ((hh.2.2.1 i hi').1.elim (fun h ↦ .inr (.inr ⟨h, hh.2.2.2.1 i hi'⟩))
          fun h ↦ .inl (hold _ h))]
        exact hby' i hi
  · -- `posix_memalign`
    have hout : ∀ (hpc : st.pc = Kraken.label! A.posixMemalign) j, j < 8 →
        heapF A rt g (tb + off) st (reg st.data .rdi + BitVec.ofNat 64 j) :=
      fun hpc j hj ↦ .inr (.inr (.inr (.inl ⟨hpc, inRange_add hj (by decide)⟩)))
    refine .inr (.inr (.inr (.inr (libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
      (fun hpc ↦ hG _ _ (fun _ h ↦ h.elim) fun q hq ↦ hq.elim (fun h ↦ .inr (.inl ⟨hpc, h⟩))
        fun h ↦ .inr (.inr ⟨.inr (.inr (.inr hpc)), h⟩)) hag (fun hpc hp ↦ ?_)
      (fun hpc _ g' m' hp ↦ ?_) h))))
    · obtain ⟨hk, hm, hnw, hs, hga, hn⟩ := hp
      exact ⟨hk, hmap (hout hpc) hm, hnw, hs, hga, hn⟩
    · refine ⟨hp.1, fun h0 ↦ ?_⟩
      have he : ∀ j < 8, (mergeIf st.data.dmem m'.dmem (mergeL (heapF A rt g (tb + off) st) g g' m'.dmem)).get?
          (reg st.data .rdi + BitVec.ofNat 64 j) = m'.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 j) :=
        fun j hj ↦ mergeIf_in (.inl (hout hpc j hj))
      have hw : wordOf (mergeIf st.data.dmem m'.dmem (mergeL (heapF A rt g (tb + off) st) g g' m'.dmem))
          (reg st.data .rdi) 8 = wordOf m'.dmem (reg st.data .rdi) 8 := wordOf_congr fun j hj ↦ he j hj
      show Handed C0 WLib.B (fun _ ↦ False) g g' _ (BitVec.ofNat 64 (wordOf (mergeIf st.data.dmem m'.dmem
        (mergeL (heapF A rt g (tb + off) st) g g' m'.dmem)) (reg st.data .rdi) 8)) _ ∧
        (BitVec.ofNat 64 (wordOf (mergeIf st.data.dmem m'.dmem
          (mergeL (heapF A rt g (tb + off) st) g g' m'.dmem)) (reg st.data .rdi) 8)).toNat % _ = 0
      rw [hw]
      exact ⟨handed_tr (fun _ h ↦ h.elim) (hp.2 h0).1, (hp.2 h0).2⟩

theorem start_maps {rt : Runtime} {lib : Int64 → Prop} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : StartCallIn rt C0 lib off tb WLib.B WLib.K g st P) :
    StartCallIn rt C0 lib off tb WLib.B WLib.K g st fun g' st' ↦ P g' st' ∧ Maps g' st st' := by
  dsimp only [StartCallIn] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl ⟨libCallAt_maps (fun _ _ h ↦ h) h.1, fatal_maps h.2⟩
  · exact .inr (.inl (libCallAt_maps (fun _ _ h ↦ h) h))
  · exact .inr (.inr (.inl (libCallAt_maps (fun _ _ h ↦ h) h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_maps (fun _ _ h ↦ h) h))))
  · exact .inr (.inr (.inr (.inr (.inl (libCallAt_maps (fun _ _ h ↦ h) h)))))
  · exact .inr (.inr (.inr (.inr (.inr (libCallAt_maps (fun _ _ h ↦ h) h)))))

theorem alloc_maps {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : AllocCallIn rt A C0 off tb WLib.B WLib.K g st P) :
    AllocCallIn rt A C0 off tb WLib.B WLib.K g st fun g' st' ↦ P g' st' ∧ Maps g' st st' := by
  dsimp only [AllocCallIn] at h ⊢
  rcases h with h | h | h | h | h
  · exact .inl (libCallAt_maps (fun _ _ h ↦ h) h)
  · exact .inr (.inl (libCallAt_maps (fun _ _ h ↦ h) h))
  · exact .inr (.inr (.inl (libCallAt_maps (fun _ _ h ↦ h) h)))
  · exact .inr (.inr (.inr (.inl (libCallAt_maps (fun _ _ h ↦ h) h))))
  · exact .inr (.inr (.inr (.inr (libCallAt_maps (fun _ _ h ↦ h) h))))

/-- The witness's return: RAX `1` (an error) at `pthread_key_create` and `posix_memalign`, `0` elsewhere; memory as
it was. -/
abbrev retSt (A : AllocEntries) (st : MachineState) : MachineState :=
  retWith st.data (if st.pc = Kraken.label! "pthread_key_create" ∨ st.pc = Kraken.label! A.posixMemalign then 1#64
    else 0#64) st.data.dmem

/-- `d` with the byte at `q` set to `v`, if it is data memory. -/
def putIf (d : DataMem) (q : BitVec 64) (v : UInt8) : DataMem := if (d.get? q).isSome then d.insert q v else d

omit [Host] in
theorem get?_putIf_ne {d : DataMem} {q x : BitVec 64} {v : UInt8} (h : x ≠ q) : (putIf d q v).get? x = d.get? x := by
  unfold putIf
  split
  · simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm h, ite_false]
  · rfl

omit [Host] in
theorem isSome_putIf (d : DataMem) (q x : BitVec 64) (v : UInt8) :
    ((putIf d q v).get? x).isSome = (d.get? x).isSome := by
  by_cases hx : x = q
  · subst hx
    unfold putIf
    split
    · simp_all [Std.ExtHashMap.get?_eq_getElem?]
    · rfl
  · rw [get?_putIf_ne hx]

omit [Host] in
theorem get?_putIf_self {d : DataMem} {q : BitVec 64} {v : UInt8} (h : (d.get? q).isSome) :
    (putIf d q v).get? q = some v := by
  unfold putIf
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  simp [Std.ExtHashMap.get?_eq_getElem?]

/-- **A failed allocation's `errno`**: `ENOMEM` (12, little-endian) in the 4 bytes at `e`, where they are data
memory. -/
def setErrno (e : BitVec 64) (d : DataMem) : DataMem :=
  putIf (putIf (putIf (putIf d (e + BitVec.ofNat 64 0) 12) (e + BitVec.ofNat 64 1) 0) (e + BitVec.ofNat 64 2) 0)
    (e + BitVec.ofNat 64 3) 0

omit [Host] in
theorem setErrno_out {e x : BitVec 64} {d : DataMem} (h : ¬ InRange e 4 x) : (setErrno e d).get? x = d.get? x := by
  have hne : ∀ j < 4, x ≠ e + BitVec.ofNat 64 j := fun j hj hx ↦ h (hx ▸ inRange_add hj (by decide))
  unfold setErrno
  rw [get?_putIf_ne (hne 3 (by omega)), get?_putIf_ne (hne 2 (by omega)), get?_putIf_ne (hne 1 (by omega)),
    get?_putIf_ne (hne 0 (by omega))]

omit [Host] in
theorem setErrno_isSome (e x : BitVec 64) (d : DataMem) : ((setErrno e d).get? x).isSome = (d.get? x).isSome := by
  unfold setErrno
  simp only [isSome_putIf]

omit [Host] in
theorem setErrno_enomem {e : BitVec 64} {d : DataMem} (h : (d.get? e).isSome) : (setErrno e d).get? e = some 12 := by
  have h0 : e + BitVec.ofNat 64 0 = e := by simp
  unfold setErrno
  rw [get?_putIf_ne (by bv_omega), get?_putIf_ne (by bv_omega), get?_putIf_ne (by bv_omega), h0,
    get?_putIf_self h]

/-- `d` with the `n` little-endian bytes of `v` from `a` set, where they are data memory. -/
def putBytes (d : DataMem) (a : BitVec 64) (v : Nat) : Nat → DataMem
  | 0 => d
  | n + 1 => putIf (putBytes d a v n) (a + BitVec.ofNat 64 n) (UInt8.ofNat (v / 256 ^ n))

omit [Host] in
theorem isSome_putBytes (d : DataMem) (a : BitVec 64) (v : Nat) (x : BitVec 64) :
    ∀ n, ((putBytes d a v n).get? x).isSome = (d.get? x).isSome
  | 0 => rfl
  | n + 1 => (isSome_putIf _ _ _ _).trans (isSome_putBytes d a v x n)

omit [Host] in
theorem putBytes_out {d : DataMem} {a x : BitVec 64} {v : Nat} :
    ∀ {n}, (∀ j < n, x ≠ a + BitVec.ofNat 64 j) → (putBytes d a v n).get? x = d.get? x
  | 0, _ => rfl
  | n + 1, h => (get?_putIf_ne (h n (by omega))).trans (putBytes_out fun j hj ↦ h j (by omega))

omit [Host] in
theorem putBytes_in {d : DataMem} {a : BitVec 64} {v : Nat} (hm : Mapped d a 8) :
    ∀ {n}, n ≤ 8 → ∀ j < n, (putBytes d a v n).get? (a + BitVec.ofNat 64 j) = some (UInt8.ofNat (v / 256 ^ j))
  | 0, _, _, hj => absurd hj (by omega)
  | n + 1, hn, j, hj => by
    by_cases e : j = n
    · subst e
      exact get?_putIf_self (by rw [isSome_putBytes]; exact hm j (by omega))
    · show (putIf (putBytes d a v n) (a + BitVec.ofNat 64 n) (UInt8.ofNat (v / 256 ^ n))).get?
        (a + BitVec.ofNat 64 j) = _
      rw [get?_putIf_ne (fun h ↦ e (by bv_omega)), putBytes_in hm (by omega) j (by omega)]

/-- **The contract's fatal ends are not empty**: at a call whose 8 bytes below RSP are data memory (the stack budget
at least 8 bytes), the library's state `g` and a place `a` of `lib` given, the state at `abort` with
`a` pushed as its return address below RSP, memory changed only there, is a fatal end at `g` itself (`FatalEnd`'s
fence: it owns every byte `g` owns and keeps every live block and key): every guarantee `P` of the call's `FatalEnd`
holds there. `fatal_fresh` is the other end the fence is for. -/
theorem fatal_exists {rt : Runtime} {W : MachineData → BitVec 64 → Prop} {lib : Int64 → Prop} {a : Int64}
    {B : WLib Th → BitVec 64 → Nat → Prop} {K : WLib Th → Nat → Prop}
    (hl : lib a) {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} (hb : 8 ≤ rt.budget)
    (hbn : rt.budget + 8 ≤ 2 ^ 64) (hm : Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (h : FatalEnd rt C0 lib B K W g st P) :
    ∃ st', FatalStop lib st' ∧ P g st' := by
  let d := putBytes st.data.dmem (rspOf st.data - 8#64) a.toBitVec.toNat 8
  let st' : MachineState :=
    ⟨{ st.data with regs := st.data.regs.set64 .rsp (rspOf st.data - 8#64), dmem := d }, Kraken.label! "abort"⟩
  have hrsp : rspOf st'.data = rspOf st.data - 8#64 :=
    NativeRustcX64.Sym.get64_set64_self st.data.regs .rsp (rspOf st.data - 8#64)
  have hw : WordAt st'.data.dmem (rspOf st'.data) 8 a.toBitVec.toNat := by
    rw [hrsp]
    exact wordAt_of_digits (lt_of_lt_of_eq a.toBitVec.isLt (show 2 ^ 64 = 256 ^ 8 by rfl))
      (putBytes_in hm (Nat.le_refl _))
  have hret : retOf st'.data = a := (LibcWitness.retOf_word hw).trans rfl
  have hfs : FatalStop lib st' := ⟨rfl, by rw [hret]; exact hl⟩
  have hin : ∀ q, ¬ InRange (rspOf st.data - 8#64) 8 q → d.get? q = st.data.dmem.get? q :=
    fun q hq ↦ putBytes_out fun j hj e ↦ hq (e ▸ inRange_add hj (by decide))
  have hsome : ∀ q, (d.get? q).isSome = (st.data.dmem.get? q).isSome := fun q ↦ isSome_putBytes _ _ _ q 8
  refine ⟨st', hfs, h g st' (fun _ h ↦ h) ⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩ hfs (fun j hj ↦ ?_)
    (fun q hq ↦ hin q fun hr ↦ hq (.inl (.inl ?_))) (fun q _ hs ↦ (hsome q).trans hs) (fun q _ hn ↦ ?_)⟩
  · rw [hrsp]
    unfold scratchRet InRange
    bv_omega
  · unfold scratch InRange at *
    bv_omega
  · show (d.get? q).isNone
    have := hsome q
    revert hn this
    cases d.get? q <;> cases st.data.dmem.get? q <;> simp

omit [Host] in
theorem get?_insert_ne {d : DataMem} {q x : BitVec 64} {v : UInt8} (h : q ≠ x) :
    (d.insert q v).get? x = d.get? x := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq, h, ite_false]

omit [Host] in
theorem get?_insert_self {d : DataMem} {q : BitVec 64} {v : UInt8} : (d.insert q v).get? q = some v := by
  simp [Std.ExtHashMap.get?_eq_getElem?]

/-- `d` with the `n` bytes from `a` mapped, each `0`. -/
def mapBlock (d : DataMem) (a : BitVec 64) : Nat → DataMem
  | 0 => d
  | n + 1 => (mapBlock d a n).insert (a + BitVec.ofNat 64 n) 0

omit [Host] in
theorem mapBlock_out {d : DataMem} {a x : BitVec 64} :
    ∀ {n}, (∀ j < n, x ≠ a + BitVec.ofNat 64 j) → (mapBlock d a n).get? x = d.get? x
  | 0, _ => rfl
  | n + 1, h => (get?_insert_ne fun e ↦ h n (by omega) e.symm).trans (mapBlock_out fun j hj ↦ h j (by omega))

omit [Host] in
theorem isSome_mapBlock {d : DataMem} {a x : BitVec 64} (hx : (d.get? x).isSome) :
    ∀ n, ((mapBlock d a n).get? x).isSome
  | 0 => hx
  | n + 1 => by
    show (((mapBlock d a n).insert (a + BitVec.ofNat 64 n) 0).get? x).isSome
    by_cases e : a + BitVec.ofNat 64 n = x
    · rw [e, get?_insert_self]; rfl
    · rw [get?_insert_ne e]; exact isSome_mapBlock hx n

omit [Host] in
theorem mapBlock_in {d : DataMem} {a : BitVec 64} :
    ∀ {n}, ∀ j < n, ((mapBlock d a n).get? (a + BitVec.ofNat 64 j)).isSome
  | 0, _, hj => absurd hj (by omega)
  | n + 1, j, hj => by
    show (((mapBlock d a n).insert (a + BitVec.ofNat 64 n) 0).get? (a + BitVec.ofNat 64 j)).isSome
    by_cases e : a + BitVec.ofNat 64 n = a + BitVec.ofNat 64 j
    · rw [e, get?_insert_self]; rfl
    · rw [get?_insert_ne e]
      rcases Nat.lt_or_ge j n with hjn | hjn
      · exact mapBlock_in j hjn
      · exact absurd (by rw [show j = n by omega]) e

/-- **The fence allows a fresh block**: as `fatal_exists`, and the `n` bytes at `blk` unmapped at the call, in no live
block, none of the hole nor of the threads' own bytes `Th`, are mapped at the end and the library's after it (as
`__libc_message`'s message block): a fatal end at the state `g'` that owns them beside `g`'s bytes, its live blocks and
keys `g`'s. -/
theorem fatal_fresh {rt : Runtime} {W : MachineData → BitVec 64 → Prop} {lib : Int64 → Prop} {a : Int64}
    (hl : lib a) {g : WLib Th} {st : MachineState} {P : WLib Th → MachineState → Prop} (hb : 8 ≤ rt.budget)
    (hbn : rt.budget + 8 ≤ 2 ^ 64) (hm : Mapped st.data.dmem (rspOf st.data - 8#64) 8) {blk : BitVec 64} {n : Nat}
    (hfree : ∀ j < n, st.data.dmem.get? (blk + BitVec.ofNat 64 j) = none)
    (hnh : ∀ j < n, ¬ InHole (blk + BitVec.ofNat 64 j) ∧ ¬ Th (blk + BitVec.ofNat 64 j))
    (hcan : ∀ j < n, (blk + BitVec.ofNat 64 j).toNat < 2 ^ 56 ∨ 2 ^ 64 - 2 ^ 56 ≤ (blk + BitVec.ofNat 64 j).toNat)
    (hnb : ∀ p m, g.B p m → ∀ i < m, ∀ j < n, p + BitVec.ofNat 64 i ≠ blk + BitVec.ofNat 64 j)
    (h : FatalEnd rt C0 lib WLib.B WLib.K W g st P) :
    ∃ (g' : WLib Th) (st' : MachineState), FatalStop lib st' ∧ P g' st' ∧
      ∀ j < n, g'.O (blk + BitVec.ofNat 64 j) ∧ (st'.data.dmem.get? (blk + BitVec.ofNat 64 j)).isSome := by
  let g' : WLib Th := { g with
    O := fun q ↦ g.O q ∨ ∃ j < n, q = blk + BitVec.ofNat 64 j
    ohole := fun q hq ↦ hq.elim (g.ohole q) fun ⟨j, hj, e⟩ ↦ e ▸ hnh j hj
    ocan := fun q hq ↦ hq.elim (g.ocan q) fun ⟨j, hj, e⟩ ↦ e ▸ hcan j hj
    bo := fun p m hB i hi ho ↦ ho.elim (g.bo p m hB i hi) fun ⟨j, hj, e⟩ ↦ hnb p m hB i hi j hj e }
  let d1 := putBytes st.data.dmem (rspOf st.data - 8#64) a.toBitVec.toNat 8
  let d := mapBlock d1 blk n
  let st' : MachineState :=
    ⟨{ st.data with regs := st.data.regs.set64 .rsp (rspOf st.data - 8#64), dmem := d }, Kraken.label! "abort"⟩
  have hrsp : rspOf st'.data = rspOf st.data - 8#64 :=
    NativeRustcX64.Sym.get64_set64_self st.data.regs .rsp (rspOf st.data - 8#64)
  -- the return slot is data memory, so no byte of the fresh block
  have hslot : ∀ x, InRange (rspOf st.data - 8#64) 8 x → ∀ j < n, x ≠ blk + BitVec.ofNat 64 j := fun x hx j hj e ↦ by
    have he : rspOf st.data - 8#64 + BitVec.ofNat 64 (x - (rspOf st.data - 8#64)).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have hs := hm _ hx
    rw [he, e, hfree j hj] at hs
    exact absurd hs (by decide)
  have hw : WordAt st'.data.dmem (rspOf st'.data) 8 a.toBitVec.toNat := by
    rw [hrsp]
    exact wordAt_of_digits (lt_of_lt_of_eq a.toBitVec.isLt (show 2 ^ 64 = 256 ^ 8 by rfl)) fun j hj ↦
      (mapBlock_out (hslot _ (inRange_add hj (by decide)))).trans (putBytes_in hm (Nat.le_refl _) j hj)
  have hret : retOf st'.data = a := (LibcWitness.retOf_word hw).trans rfl
  have hfs : FatalStop lib st' := ⟨rfl, by rw [hret]; exact hl⟩
  have hin : ∀ q, ¬ InRange (rspOf st.data - 8#64) 8 q → d1.get? q = st.data.dmem.get? q :=
    fun q hq ↦ putBytes_out fun j hj e ↦ hq (e ▸ inRange_add hj (by decide))
  have hsome : ∀ q, (d1.get? q).isSome = (st.data.dmem.get? q).isSome := fun q ↦ isSome_putBytes _ _ _ q 8
  have hnotb : ∀ q, ¬ g'.O q → ∀ j < n, q ≠ blk + BitVec.ofNat 64 j := fun q hq j hj e ↦ hq (.inr ⟨j, hj, e⟩)
  refine ⟨g', st', hfs, h g' st' (fun _ h ↦ .inl h) ⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩ hfs (fun j hj ↦ ?_)
    (fun q hq ↦ ?_) (fun q _ hs ↦ isSome_mapBlock (by rw [hsome]; exact hs) n) (fun q hh hn ↦ ?_),
    fun j hj ↦ ⟨.inr ⟨j, hj, rfl⟩, mapBlock_in j hj⟩⟩
  · rw [hrsp]
    unfold scratchRet InRange
    bv_omega
  · -- off the slot and the fresh block the memory is the old one
    show d.get? q = _
    rw [mapBlock_out (hnotb q fun h ↦ hq (.inr (.inr h)))]
    exact hin q fun hr ↦ hq (.inl (.inl (by unfold scratch InRange at *; bv_omega)))
  · -- the hole: none of the fresh block, and the slot is data memory
    show (d.get? q).isNone
    rw [mapBlock_out fun j hj e ↦ (hnh j hj).1 (e ▸ hh)]
    have := hsome q
    revert hn this
    cases d1.get? q <;> cases st.data.dmem.get? q <;> simp

open Classical in
/-- The witness's allocator's return, the library's state `g`: as `retSt`, but `malloc` returns the block at
`mallocAt` when it can (`MallocOk`), and else fails with `ENOMEM` in the calling thread's `errno` word (at `e`). -/
noncomputable def retA (A : AllocEntries) (e : BitVec 64) (g : WLib Th) (st : MachineState) : MachineState :=
  if st.pc = Kraken.label! A.malloc then
    if MallocOk g st.data.dmem (reg st.data .rdi).toNat then retWith st.data mallocAt st.data.dmem
    else retWith st.data 0#64 (setErrno e st.data.dmem)
  else retSt A st

open Classical in
/-- The library's state after the witness's return: `free` frees its block, `malloc` allocates (`WLib.alloc`). -/
noncomputable def retG (A : AllocEntries) (g : WLib Th) (st : MachineState) : WLib Th :=
  if st.pc = Kraken.label! A.free then g.free (reg st.data .rdi)
  else if st.pc = Kraken.label! A.malloc then g.alloc st.data.dmem (reg st.data .rdi).toNat else g

theorem start_ret (hS : StartApart A) {rt : Runtime} {lib : Int64 → Prop} {off tb : BitVec 64} {g : WLib Th}
    {st : MachineState} {P : WLib Th → MachineState → Prop}
    (h : StartCallIn rt C0 lib off tb WLib.B WLib.K g st P) : P (retG A g st) (retSt A st) := by
  have hd := hS.1
  have hkeep : st.pc ≠ Kraken.label! A.free → st.pc ≠ Kraken.label! A.malloc → retG A g st = g := fun h1 h2 ↦ by
    simp only [retG, h1, h2, ite_false]
  have hrax : st.pc ≠ Kraken.label! "pthread_key_create" → st.pc ≠ Kraken.label! A.posixMemalign →
      reg (retSt A st).data .rax = 0#64 := fun h1 h2 ↦ by simp only [retSt, retWith_rax, h1, h2, or_self, ite_false]
  have hlive : LiveKept WLib.B WLib.K (fun _ ↦ False) g g ∧ ∀ q, (C0 (Th := Th)).own g q → (C0 (Th := Th)).own g q :=
    ⟨⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩, fun _ h ↦ h⟩
  dsimp only [StartCallIn] at h
  rcases h with ⟨h, -⟩ | h | h | h | h | h <;> have hpc := h.1
  · refine libCallAt_retW h ⟨?_, ?_⟩
    · rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]; exact hlive
    · rw [hrax (by rw [hpc]; apart) (by rw [hpc]; apart)]; decide
  · exact libCallAt_retW h (by rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]; exact hlive)
  · exact libCallAt_retW h (by rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]; exact hlive)
  · exact libCallAt_retW h (by rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]; exact hlive)
  · refine libCallAt_retW h ⟨?_, ?_, ?_⟩
    · rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]; exact ⟨fun _ _ h ↦ h, fun _ h _ ↦ h⟩
    · rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]; exact fun _ h ↦ h
    · rw [hrax (by rw [hpc]; apart) (by rw [hpc]; apart)]; decide
  · refine libCallAt_retW h ⟨?_, fun h0 ↦ ?_⟩
    · rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]; exact hlive
    · have hr : reg (retSt A st).data .rax = 1#64 := by simp only [retSt, retWith_rax, hpc, true_or, ite_true]
      rw [hr] at h0
      exact absurd h0 (by decide)

theorem alloc_ret (hS : StartApart A) {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop}
    (h : AllocCallIn rt A C0 off tb WLib.B WLib.K g st P) : P (retG A g st) (retA A (tb + off) g st) := by
  have hd := hS.1
  have hkeep : st.pc ≠ Kraken.label! A.free → st.pc ≠ Kraken.label! A.malloc → retG A g st = g := fun h1 h2 ↦ by
    simp only [retG, h1, h2, ite_false]
  have hrax : st.pc ≠ Kraken.label! "pthread_key_create" → st.pc ≠ Kraken.label! A.posixMemalign →
      reg (retSt A st).data .rax = 0#64 := fun h1 h2 ↦ by simp only [retSt, retWith_rax, h1, h2, or_self, ite_false]
  have hnm : st.pc ≠ Kraken.label! A.malloc → retA A (tb + off) g st = retSt A st := fun hne ↦ by
    simp only [retA, hne, ite_false]
  dsimp only [AllocCallIn] at h
  rcases h with h | h | h | h | h <;> have hpc := h.1
  · have hg : retG A g st = g.free (reg st.data .rdi) := by simp only [retG, hpc, ite_true]
    rw [hnm (by rw [hpc]; apart)]
    refine libCallAt_retW h ?_
    rw [hg]
    exact ⟨⟨fun p n hB hp ↦ ⟨hB, hp⟩, fun _ hk ↦ hk⟩, fun _ h ↦ .inl h, fun _ n hB ↦ ⟨fun _ h ↦ h.2 rfl,
      fun i hi ↦ .inr ⟨n, hB, i, hi, rfl⟩⟩⟩
  · -- `malloc`: the block at `mallocAt` when it can, else `ENOMEM` in the thread's `errno` word
    have hmf : Kraken.label! A.malloc ≠ Kraken.label! A.free := by apart
    have hg : retG A g st = g.alloc st.data.dmem (reg st.data .rdi).toNat := by
      simp only [retG, hpc, hmf, ite_true, ite_false]
    rw [hg]
    have hkp : ((∀ p n, g.B p n → ¬ False → (g.alloc st.data.dmem (reg st.data .rdi).toNat).B p n) ∧
        ∀ n, g.K n → (g.alloc st.data.dmem (reg st.data .rdi).toNat).K n) := ⟨fun _ _ h _ ↦ .inl h, fun _ h ↦ h⟩
    by_cases hok : MallocOk g st.data.dmem (reg st.data .rdi).toNat
    · have hr : retA A (tb + off) g st = retWith st.data mallocAt st.data.dmem := by
        simp only [retA, hpc, hok, ite_true]
      rw [hr]
      have ⟨_, hnl, hnw, hmap, hown, hsz, hend⟩ := hok
      refine libCallAt_retW h ⟨hkp, fun _ ↦ ?_⟩
      rw [retWith_rax]
      exact ⟨⟨.inr ⟨hok, rfl, rfl⟩, fun n' h ↦ (hnl n' h).elim,
        fun i hi ↦ ⟨.inl (hown i hi), fun ho ↦ ho.2 ⟨hok, i, hi, rfl⟩⟩, hmap, hnw, hsz, hend, by decide⟩,
        mallocAt_aligned _⟩
    · have hr : retA A (tb + off) g st = retWith st.data 0#64 (setErrno (tb + off) st.data.dmem) := by
        simp only [retA, hpc, hok, ite_true, ite_false]
      rw [hr]
      exact libCallAt_retM h (fun _ hq ↦ setErrno_out hq) (fun q ↦ setErrno_isSome _ q _)
        ⟨hkp, fun h0 ↦ absurd (retWith_rax _ _ _) h0⟩
  · rw [hnm (by rw [hpc]; apart)]
    refine libCallAt_retW h ?_
    rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]
    exact ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun h0 ↦ absurd (hrax (by rw [hpc]; apart) (by rw [hpc]; apart)) h0⟩
  · rw [hnm (by rw [hpc]; apart)]
    refine libCallAt_retW h ?_
    rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]
    exact fun _ _ ↦ ⟨fun _ ↦ ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun _ _ ↦ rfl⟩,
      fun h0 ↦ absurd (hrax (by rw [hpc]; apart) (by rw [hpc]; apart)) h0⟩
  · rw [hnm (by rw [hpc]; apart)]
    refine libCallAt_retW h ?_
    rw [hkeep (by rw [hpc]; apart) (by rw [hpc]; apart)]
    have hr : reg (retSt A st).data .rax = 1#64 := by simp only [retSt, retWith_rax, hpc, or_true, ite_true]
    exact ⟨⟨fun _ _ h _ ↦ h, fun _ h ↦ h⟩, fun h0 ↦ absurd h0 (by rw [hr]; decide)⟩

/-- **The witness's `malloc` fails with `ENOMEM`** when it cannot hand out its block: its return holds `12` in the
first byte of the calling thread's `errno` word (at `e`) when that byte is data memory. So the allocator's contract,
which lets an allocation write that word, is met by a library that does. -/
theorem malloc_enomem {e : BitVec 64} {g : WLib Th} {st : MachineState} (hpc : st.pc = Kraken.label! A.malloc)
    (hok : ¬ MallocOk g st.data.dmem (reg st.data .rdi).toNat) (h : (st.data.dmem.get? e).isSome) :
    (retA A e g st).data.dmem.get? e = some 12 := by
  simp only [retA, hpc, hok, ite_true, ite_false]
  exact setErrno_enomem h

/-- **The witness's `malloc` succeeds** when it can (`MallocOk`): it returns `mallocAt`, not null, and the block is
live in the library's new state. So the contract's success, a block handed out (`Handed`, `MallocAligned`), is met by
a library that hands one out (`alloc_ret`). -/
theorem malloc_handed (hS : StartApart A) {e : BitVec 64} {g : WLib Th} {st : MachineState}
    (hpc : st.pc = Kraken.label! A.malloc) (hok : MallocOk g st.data.dmem (reg st.data .rdi).toNat) :
    reg (retA A e g st).data .rax = mallocAt ∧ mallocAt ≠ 0 ∧
      (retG A g st).B mallocAt (reg st.data .rdi).toNat := by
  have hd := hS.1
  have hmf : Kraken.label! A.malloc ≠ Kraken.label! A.free := by apart
  refine ⟨?_, by decide, ?_⟩
  · simp only [retA, hpc, hok, ite_true, retWith_rax]
  · simp only [retG, hpc, hmf, ite_true, ite_false]
    exact .inr ⟨hok, rfl, rfl⟩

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

theorem errno_maps {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : ErrnoCallIn rt C0 off tb g st P) :
    ErrnoCallIn rt C0 off tb g st fun g' st' ↦ P g' st' ∧ Maps g' st st' := by
  dsimp only [ErrnoCallIn] at h ⊢
  exact libCallAt_maps (fun _ _ h ↦ h) h

/-- The witness's `__errno_location` returns `tb + off`, the library's state and memory as they were. -/
theorem errno_ret {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : ErrnoCallIn rt C0 off tb g st P) :
    P g (retWith st.data (tb + off) st.data.dmem) := by
  dsimp only [ErrnoCallIn] at h
  exact libCallAt_retW h ⟨rfl, by simp only [retWith_rax]⟩

/-! ## The futex -/

/-- The bytes that a futex call at `st` reads or writes, the caller's footprint being `W`. -/
abbrev futexF (rt : Runtime) (W : MachineData → BitVec 64 → Prop) (st : MachineState) (q : BitVec 64) : Prop :=
  libRd rt futexRd st.data q ∨ libWr rt W st.data q

omit [Host] in
/-- A byte among the `n` from `a` of a footprint's region, by its index. -/
theorem in_of_lt {a : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

omit [Host] in
theorem futexRd_tr {rt : Runtime} {W : MachineData → BitVec 64 → Prop} {st : MachineState} {d : DataMem}
    (hag : ∀ q, futexF rt W st q → st.data.dmem.get? q = d.get? q) :
    ∀ j < 8, st.data.dmem.get? (rspOf st.data + 8#64 + BitVec.ofNat 64 j) =
      d.get? (rspOf st.data + 8#64 + BitVec.ofNat 64 j) :=
  fun j hj ↦ hag _ (.inl (.inr (in_of_lt hj (by decide))))

omit [Host] in
theorem wakePre_tr {rt : Runtime} {W : MachineData → BitVec 64 → Prop} {st : MachineState} {d : DataMem}
    (hag : ∀ q, futexF rt W st q → st.data.dmem.get? q = d.get? q)
    (h : FutexWakeArgs st.data) : FutexWakeArgs { st.data with dmem := d } :=
  ⟨h.1, h.2.1, h.2.2.1, mapped_tr h.2.2.2 (futexRd_tr hag)⟩

omit [Host] in
theorem waitPre_tr {rt : Runtime} {W : MachineData → BitVec 64 → Prop} {st : MachineState} {d : DataMem}
    (hag : ∀ q, futexF rt W st q → st.data.dmem.get? q = d.get? q)
    (h : FutexWaitPre st.data) : FutexWaitPre { st.data with dmem := d } := by
  obtain ⟨h1, h2, h3, h4, h6, h7⟩ := h
  have e2 := futexRd_tr hag
  exact ⟨h1, h2, h3, h4, mapped_tr h6 e2, fun j hj ↦ (e2 j (by omega)).symm.trans (h7 j hj)⟩

/-- The caller's footprint of a futex call: the thread's `errno` word. -/
abbrev errW (off tb : BitVec 64) : MachineData → BitVec 64 → Prop := fun _ ↦ InRange (tb + off) 4

omit [Host] in
/-- The `errno` word's facts survive the merge of the return's footprint bytes into the old memory. -/
theorem errno_merge {rt : Runtime} {off tb : BitVec 64} {g g' : WLib Th} {st : MachineState} {d : DataMem}
    {m' : MachineData} (hag : ∀ q, futexF rt (errW off tb) st q → st.data.dmem.get? q = d.get? q) :
    let m'' : MachineData :=
      { m' with dmem := mergeIf st.data.dmem m'.dmem (mergeL (futexF rt (errW off tb) st) g g' m'.dmem) }
    (ErrnoKept (tb + off) { st.data with dmem := d } m' → ErrnoKept (tb + off) st.data m'') ∧
      (FutexFailed (tb + off) m' → FutexFailed (tb + off) m'') ∧ reg m'' .rax = reg m' .rax := by
  intro m''
  have hin : ∀ q, InRange (tb + off) 4 q → m''.dmem.get? q = m'.dmem.get? q :=
    fun q hq ↦ mergeIf_in (.inl (.inr (.inr hq)))
  refine ⟨fun he q hq ↦ ?_, fun ⟨h1, hm, hz⟩ ↦ ⟨h1, fun j hj ↦ ?_, fun hz' ↦ hz fun j hj ↦ ?_⟩, rfl⟩
  · rw [hin q hq, he q hq]
    exact (hag q (.inr (.inr hq))).symm
  · show ((mergeIf _ _ _).get? _).isSome
    rw [hin _ (in_of_lt hj (by decide))]; exact hm j hj
  · rw [← hin _ (in_of_lt hj (by decide))]; exact hz' j hj

theorem wake_mono {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s) (h : FutexWakeIn rt C0 off tb g st P) :
    FutexWakeIn rt C0 off tb g st Q := by
  dsimp only [FutexWakeIn] at h ⊢
  exact libCallAt_mono hPQ h

theorem wait_mono {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s) (h : FutexWaitIn rt C0 off tb g st P) :
    FutexWaitIn rt C0 off tb g st Q := by
  dsimp only [FutexWaitIn] at h ⊢
  exact libCallAt_mono hPQ h

theorem wake_frame {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : FutexWakeIn rt C0 off tb g st P) :
    FutexWakeIn rt C0 off tb g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt (errW off tb) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [FutexWakeIn] at h ⊢
  exact libCallAt_frame (fun _ _ h ↦ h) h

theorem wait_frame {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : FutexWaitIn rt C0 off tb g st P) :
    FutexWaitIn rt C0 off tb g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt (errW off tb) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [FutexWaitIn] at h ⊢
  exact libCallAt_frame (fun _ _ h ↦ h) h

theorem wake_agree {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} {d : DataMem} (h : FutexWakeIn rt C0 off tb g st P)
    (hag : ∀ q, futexF rt (errW off tb) st q → st.data.dmem.get? q = d.get? q) :
    FutexWakeIn rt C0 off tb g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, futexF rt (errW off tb) st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  dsimp only [FutexWakeIn] at h ⊢
  exact libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ _ hq ↦ hq) hag
    (fun _ hp ↦ wakePre_tr hag hp) (fun _ _ g' m' ⟨hg, hp⟩ ↦ ⟨hg, by
      have hm := errno_merge (g := g) (g' := g') (m' := m') hag
      exact hp.imp hm.1 hm.2.1⟩) h

theorem wait_agree {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} {d : DataMem} (h : FutexWaitIn rt C0 off tb g st P)
    (hag : ∀ q, futexF rt (errW off tb) st q → st.data.dmem.get? q = d.get? q) :
    FutexWaitIn rt C0 off tb g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, futexF rt (errW off tb) st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  dsimp only [FutexWaitIn] at h ⊢
  exact libCallAt_agree (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ _ hq ↦ hq) hag
    (fun _ hp ↦ waitPre_tr hag hp) (fun _ _ g' m' ⟨hg, hp⟩ ↦ ⟨hg, by
      have hm := errno_merge (g := g) (g' := g') (m' := m') hag
      exact hp.imp (fun ⟨h0, he⟩ ↦ ⟨hm.2.2.trans h0, hm.1 he⟩) hm.2.1⟩) h

/-- The witness's futex wake returns, the library's state and memory as they were. -/
theorem wake_ret {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : FutexWakeIn rt C0 off tb g st P) :
    P g (retWith st.data 0#64 st.data.dmem) := by
  dsimp only [FutexWakeIn] at h
  exact libCallAt_retW h ⟨rfl, .inl fun _ _ ↦ rfl⟩

/-- The witness's futex wait returns RAX `0`, the library's state and memory as they were. -/
theorem wait_ret {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : FutexWaitIn rt C0 off tb g st P) :
    P g (retWith st.data 0#64 st.data.dmem) := by
  dsimp only [FutexWaitIn] at h
  exact libCallAt_retW h ⟨rfl, .inl ⟨by simp only [retWith_rax], fun _ _ ↦ rfl⟩⟩

/-! ## The witness's futex -/

/-- At `syscall`'s entry with a futex wake's operation. -/
def WakeAt [Host] (st : MachineState) : Prop :=
  st.pc = Kraken.label! "syscall" ∧ ¬ MemPc st.pc ∧ (reg st.data .rdi).toNat = 202 ∧ (reg st.data .rdx).toNat = 129

/-- At `syscall`'s entry with a futex wait's operation. -/
def WaitAt [Host] (st : MachineState) : Prop :=
  st.pc = Kraken.label! "syscall" ∧ ¬ MemPc st.pc ∧ (reg st.data .rdi).toNat = 202 ∧ (reg st.data .rdx).toNat = 137

open Classical in
/-- The witness's futex call: a wake by `FutexWakeIn`, else a wait by `FutexWaitIn`. -/
noncomputable def fCall (rt : Runtime) (off tb : BitVec 64) (g : WLib Th) (st : MachineState)
    (P : WLib Th → MachineState → Prop) : Prop :=
  if WakeAt st then FutexWakeIn rt C0 off tb g st P else FutexWaitIn rt C0 off tb g st P

theorem f_mono {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s) (h : fCall rt off tb g st P) :
    fCall rt off tb g st Q := by
  by_cases hw : WakeAt st
  · simp only [fCall, hw, ite_true] at h ⊢; exact wake_mono hPQ h
  · simp only [fCall, hw, ite_false] at h ⊢; exact wait_mono hPQ h

theorem f_frame {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : fCall rt off tb g st P) :
    fCall rt off tb g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt (errW off tb) st.data q ∨ g.O q ∨ g'.O q) := by
  by_cases hw : WakeAt st
  · simp only [fCall, hw, ite_true] at h ⊢; exact wake_frame h
  · simp only [fCall, hw, ite_false] at h ⊢; exact wait_frame h

theorem f_agree {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} {d : DataMem} (h : fCall rt off tb g st P)
    (hag : ∀ q, futexF rt (errW off tb) st q → st.data.dmem.get? q = d.get? q) :
    fCall rt off tb g ⟨{ st.data with dmem := d }, st.pc⟩ fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, futexF rt (errW off tb) st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  have hv : WakeAt (⟨{ st.data with dmem := d }, st.pc⟩ : MachineState) ↔ WakeAt st := Iff.rfl
  by_cases hw : WakeAt st
  · simp only [fCall, hw, hv, ite_true] at h ⊢; exact wake_agree h hag
  · simp only [fCall, hw, hv, ite_false] at h ⊢; exact wait_agree h hag

theorem f_maps {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : fCall rt off tb g st P) :
    fCall rt off tb g st fun g' st' ↦ P g' st' ∧ Maps g' st st' := by
  by_cases hw : WakeAt st
  · simp only [fCall, hw, ite_true] at h ⊢
    dsimp only [FutexWakeIn] at h ⊢
    exact libCallAt_maps (fun _ _ h ↦ h) h
  · simp only [fCall, hw, ite_false] at h ⊢
    dsimp only [FutexWaitIn] at h ⊢
    exact libCallAt_maps (fun _ _ h ↦ h) h

theorem f_ret {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : fCall rt off tb g st P) : P g (retWith st.data 0#64 st.data.dmem) := by
  by_cases hw : WakeAt st
  · simp only [fCall, hw, ite_true] at h; exact wake_ret h
  · simp only [fCall, hw, ite_false] at h; exact wait_ret h

/-! ## The other functions (group A of `otherRows`) -/

omit [Host] in
/-- A function injective on a list whose image has no duplicate. -/
theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, hd, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hd.1 (e ▸ List.mem_map.mpr ⟨y, hy', rfl⟩)).elim
    · exact (hd.1 (e.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩)).elim
    · exact inj_of_nodup_map hd.2 hx' hy' e

omit [Host] in
theorem otherRows_syscall : ∀ r ∈ otherRows, r.num ≠ none → r.name = "syscall" := by
  simp +decide

omit [Host] in
theorem otherRows_num : ∀ r ∈ otherRows, ∀ n, r.num = some n → n ≠ 202 := by
  simp +decide

omit [Host] in
theorem otherRows_create : ∀ r ∈ otherRows, r.name ≠ "pthread_create" := by
  simp +decide

omit [Host] in
/-- A row is told by its name and its number. -/
theorem otherRows_key : (otherRows.map fun r ↦ (r.name, r.num)).Nodup := by
  simp +decide

omit [Host] in
/-- A row's writes read registers only. -/
theorem otherRows_wr {r : OtherRow} (hr : r ∈ otherRows) (m : MachineData) (d : DataMem) (q : BitVec 64) :
    r.wr { m with dmem := d } q ↔ r.wr m q := by
  simp only [otherRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Iff.rfl

omit [Host] in
theorem other_name {r : OtherRow} (hr : r ∈ otherRows) (hn : r.num = none) : r.name ∈ otherNames := by
  simp only [otherNames]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hn]⟩, rfl⟩)

/-- **Two rows at whose entries one state is are one** (`OtherApart`). -/
theorem other_uniq (hO : OtherApart) {r r' : OtherRow} {st : MachineState} (hr : r ∈ otherRows)
    (hr' : r' ∈ otherRows) (h : OtherAt r st) (h' : OtherAt r' st) : r = r' := by
  have hl : Kraken.label! r.name = Kraken.label! r'.name := h.1.symm.trans h'.1
  have hsys : ∀ {x : OtherRow}, x ∈ otherRows → x.num = none → Kraken.label! x.name ≠ Kraken.label! "syscall" :=
    fun hx hn e ↦ hO.2 _ (List.mem_map.mpr ⟨_, other_name hx hn, rfl⟩) (by rw [e]; simp)
  have hs : ∀ {x : OtherRow}, x ∈ otherRows → ∀ {n : Nat}, x.num = some n → x.name = "syscall" :=
    fun hx _ hn ↦ otherRows_syscall _ hx (by simp [hn])
  have hkey : (r.name, r.num) = (r'.name, r'.num) := by
    cases hn : r.num with
    | none =>
      cases hn' : r'.num with
      | none => rw [inj_of_nodup_map hO.1 (other_name hr hn) (other_name hr' hn') hl]
      | some n' => exact absurd (hl.trans (by rw [hs hr' hn'])) (hsys hr hn)
    | some n =>
      cases hn' : r'.num with
      | none => exact absurd (hl.symm.trans (by rw [hs hr hn])) (hsys hr' hn')
      | some n' => rw [hs hr hn, hs hr' hn', (h.2 n hn).symm.trans (h'.2 n' hn')]
  exact inj_of_nodup_map otherRows_key hr hr' hkey

/-- **A state at the entry of a row** is at none of the memory functions, the start's, the allocator's,
`__errno_location` and `__tls_get_addr`, and not at a futex call of `syscall` (RDI `202`). -/
theorem other_apart (hO : OtherApart) (hA : LibApart) (hS : StartApart glibcAlloc) {r : OtherRow}
    {st : MachineState} (hr : r ∈ otherRows) (h : OtherAt r st) :
    ¬ MemPc st.pc ∧ st.pc ∉ startHeapAddrs glibcAlloc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧
      ¬ (st.pc = Kraken.label! "syscall" ∧ (reg st.data .rdi).toNat = 202) := by
  have hts : Kraken.label! "__tls_get_addr" ≠ Kraken.label! "syscall" := by
    have h1 := hA.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at h1
    exact h1.2.2.2.1
  cases hn : r.num with
  | none =>
    have hm : st.pc ∈ otherNames.map Kraken.label! := by
      rw [h.1]; exact List.mem_map.mpr ⟨_, other_name hr hn, rfl⟩
    have hX := hO.2 _ hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hX
    refine ⟨fun hmp ↦ ?_, hX.2, hX.1.2.2.2.2.1, fun hs ↦ hX.1.2.2.2.2.2 hs.1⟩
    rcases hmp with e | e | e | e
    · exact hX.1.1 e
    · exact hX.1.2.1 e
    · exact hX.1.2.2.1 e
    · exact hX.1.2.2.2.1 e
  | some n =>
    have hs : st.pc = Kraken.label! "syscall" := by rw [h.1, otherRows_syscall r hr (by simp [hn])]
    exact ⟨fun hmp ↦ hA.ne.2.2.2.2.2.1 _ hmp hs, fun hm ↦ hS.2 _ hm (by simp [hs]),
      by rw [hs]; exact hts.symm, fun h2 ↦ otherRows_num r hr n hn ((h.2 n hn).symm.trans h2.2)⟩

/-- **A state at `pthread_create`'s entry** is at none of the other clauses' entries, nor at a row's. -/
theorem create_apart (hO : OtherApart) {st : MachineState} (hpc : st.pc = Kraken.label! "pthread_create") :
    ¬ MemPc st.pc ∧ st.pc ∉ startHeapAddrs glibcAlloc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧
      st.pc ≠ Kraken.label! "syscall" ∧ ¬ ∃ r ∈ otherRows, OtherAt r st := by
  have hc : "pthread_create" ∈ otherNames := by simp [otherNames]
  have hX := hO.2 _ (List.mem_map.mpr ⟨_, hc, rfl⟩)
  rw [← hpc] at hX
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hX
  refine ⟨fun hmp ↦ ?_, hX.2, hX.1.2.2.2.2.1, hX.1.2.2.2.2.2, ?_⟩
  · rcases hmp with e | e | e | e
    · exact hX.1.1 e
    · exact hX.1.2.1 e
    · exact hX.1.2.2.1 e
    · exact hX.1.2.2.2.1 e
  · rintro ⟨r, hr, h⟩
    cases hn : r.num with
    | none => exact otherRows_create r hr (inj_of_nodup_map hO.1 (other_name hr hn) hc (h.1.symm.trans hpc))
    | some n => exact hX.1.2.2.2.2.2 (h.1.trans (by rw [otherRows_syscall r hr (by simp [hn])]))

open Classical in
/-- The first row of `otherRows` at whose entry `st` is (`OtherAt`). -/
noncomputable def rowOpt (st : MachineState) : Option OtherRow := otherRows.find? fun r ↦ decide (OtherAt r st)

/-- That row, or a row of no function. -/
noncomputable def rowAt (st : MachineState) : OtherRow :=
  (rowOpt st).getD ⟨"", none, fun _ _ ↦ False, fun _ _ ↦ False, 0⟩

/-- The state `st` is at the entry of a row of group A, and not of a memory function. -/
def OtherIn (st : MachineState) : Prop := (∃ r ∈ otherRows, OtherAt r st) ∧ ¬ MemPc st.pc

theorem rowAt_spec {st : MachineState} (h : ∃ r ∈ otherRows, OtherAt r st) :
    rowAt st ∈ otherRows ∧ OtherAt (rowAt st) st := by
  obtain ⟨r, hr, hat⟩ := h
  unfold rowAt
  cases e : rowOpt st with
  | none => exact ((List.find?_eq_none.mp e r hr) (by simpa using hat)).elim
  | some r' => exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩

theorem rowAt_eq (hO : OtherApart) {r : OtherRow} {st : MachineState} (hr : r ∈ otherRows) (h : OtherAt r st) :
    rowAt st = r :=
  have hs := rowAt_spec ⟨r, hr, h⟩
  other_uniq hO hs.1 hr hs.2 h

/-- The bytes that a call of `row` at `st` reads or writes. -/
abbrev otherF (rt : Runtime) (off tb : BitVec 64) (row : OtherRow) (st : MachineState) (q : BitVec 64) : Prop :=
  libRd (otherRt rt row) row.rd st.data q ∨
    libWr (otherRt rt row) (fun m q ↦ row.wr m q ∨ InRange (tb + off) 4 q) st.data q

theorem other_mono {rt : Runtime} {off tb : BitVec 64} {row : OtherRow} {g : WLib Th} {st : MachineState}
    {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s)
    (h : OtherCallIn rt C0 off WLib.B WLib.K row tb g st P) : OtherCallIn rt C0 off WLib.B WLib.K row tb g st Q := by
  dsimp only [OtherCallIn] at h ⊢
  exact libCallAt_mono hPQ h

theorem other_frame {rt : Runtime} {off tb : BitVec 64} {row : OtherRow} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : OtherCallIn rt C0 off WLib.B WLib.K row tb g st P) :
    OtherCallIn rt C0 off WLib.B WLib.K row tb g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦
        libWr (otherRt rt row) (fun m q ↦ row.wr m q ∨ InRange (tb + off) 4 q) st.data q ∨ g.O q ∨ g'.O q) := by
  dsimp only [OtherCallIn] at h ⊢
  exact libCallAt_frame (fun _ _ h ↦ h) h

theorem other_agree {rt : Runtime} {off tb : BitVec 64} {row : OtherRow} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} {d : DataMem} (hrow : row ∈ otherRows)
    (h : OtherCallIn rt C0 off WLib.B WLib.K row tb g st P)
    (hag : ∀ q, otherF rt off tb row st q → st.data.dmem.get? q = d.get? q) :
    OtherCallIn rt C0 off WLib.B WLib.K row tb g (view st d) fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, otherF rt off tb row st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  dsimp only [OtherCallIn] at h ⊢
  refine libCallAt_agree (fun _ ↦ Iff.rfl) (fun q ↦ or_congr (otherRows_wr hrow st.data d q) Iff.rfl)
    (fun _ ↦ Iff.rfl) (fun _ q hq ↦ hq.imp (Or.imp_right False.elim) id) hag (fun _ hp q hq ↦ ?_)
    (fun _ _ _ _ hp ↦ hp) h
  have hw := (otherRows_wr hrow st.data d q).1 hq
  refine ⟨?_, (hp q hw).2⟩
  show (d.get? q).isSome
  rw [← hag q (.inr (.inr (.inl hw)))]
  exact (hp q hw).1

theorem other_maps {rt : Runtime} {off tb : BitVec 64} {row : OtherRow} {g : WLib Th} {st : MachineState}
    {P : WLib Th → MachineState → Prop} (h : OtherCallIn rt C0 off WLib.B WLib.K row tb g st P) :
    OtherCallIn rt C0 off WLib.B WLib.K row tb g st fun g' st' ↦ P g' st' ∧ Maps g' st st' := by
  dsimp only [OtherCallIn] at h ⊢
  exact libCallAt_maps (fun _ _ h ↦ h) h

/-- **The witness's default calls unmap no byte that the library does not own**: `MemCallIn` keeps every byte
(`UpToScratch`, `BcmpPost`), `__tls_get_addr` every byte but the library's (`SavedOff`). -/
theorem w_maps {rt : Runtime} {off tb : BitVec 64} {g : WLib Th} {st : MachineState} {P : MachineState → Prop}
    (h : wCall rt off g.O tb st P) : wCall rt off g.O tb st fun st' ↦ P st' ∧ Maps g st st' := by
  by_cases hm : MemPc st.pc
  · simp only [wCall, hm, ite_true] at h ⊢
    rcases h with ⟨S, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨S, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl ⟨S, h1, h2, h3, h4, h5, h6, h7, fun st' hr ↦ ⟨h8 st' hr, fun q _ hs ↦ hr.2.2.1.2 q hs⟩⟩
    · exact .inr (.inl ⟨S, h1, h2, h3, h4, h5, h6, fun st' hr ↦ ⟨h7 st' hr, fun q _ hs ↦ hr.2.2.1.2 q hs⟩⟩)
    · exact .inr (.inr (.inl ⟨S, h1, h2, h3, h4, h5, h6, h7, fun st' hr ↦
        ⟨h8 st' hr, fun q _ hs ↦ hr.2.2.1.2 q hs⟩⟩))
    · exact .inr (.inr (.inr ⟨S, h1, h2, h3, h4, h5, h6, fun st' hr ↦
        ⟨h7 st' hr, fun q _ hs ↦ hr.2.2.1.2.2.2 q hs⟩⟩))
  · simp only [wCall, hm, ite_false] at h ⊢
    exact ⟨h.1, h.2.1, fun st' hr ↦ ⟨h.2.2 st' hr, fun q hq hs ↦ hr.2.2.2.2.1.2 q hq hs⟩⟩

/-! ## The witness's library -/

open Classical in
/-- The library's calls: `StartCallIn` at a worker's start's entries, `AllocCallIn` at the allocator's,
`ErrnoCallIn` at `__errno_location`, the futex's at `syscall` with a wake's or a wait's operation, `OtherCallIn` at a
row of group A (`rowAt`), else as `wCall`. -/
noncomputable def sCall (A : AllocEntries) (rt : Runtime) (lib : Int64 → Prop) (off tb : BitVec 64) (g : WLib Th)
    (st : MachineState) (P : WLib Th → MachineState → Prop) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then StartCallIn rt C0 lib off tb WLib.B WLib.K g st P
  else if HeapPc A st.pc ∧ ¬ MemPc st.pc then AllocCallIn rt A C0 off tb WLib.B WLib.K g st P
  else if st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc then ErrnoCallIn rt C0 off tb g st P
  else if WakeAt st ∨ WaitAt st then fCall rt off tb g st P
  else if OtherIn st then OtherCallIn rt C0 off WLib.B WLib.K (rowAt st) tb g st P
  else wCall rt off g.O tb st (P g)

open Classical in
/-- Their reads. -/
noncomputable def sRd (A : AllocEntries) (rt : Runtime) (g : WLib Th) (st : MachineState) (q : BitVec 64) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then libRd rt (startR st.pc) st.data q
  else if HeapPc A st.pc ∧ ¬ MemPc st.pc then libRd rt (heapR A WLib.B g st.pc) st.data q
  else if st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc then libRd rt (fun _ _ ↦ False) st.data q
  else if WakeAt st ∨ WaitAt st then libRd rt futexRd st.data q
  else if OtherIn st then libRd (otherRt rt (rowAt st)) (rowAt st).rd st.data q
  else wRd rt st q

open Classical in
/-- Their writes. -/
noncomputable def sWr (A : AllocEntries) (rt : Runtime) (off tb : BitVec 64) (g : WLib Th) (st : MachineState)
    (q : BitVec 64) : Prop :=
  if StartPc st.pc ∧ ¬ MemPc st.pc then libWr rt (startW (tb + off) st.pc) st.data q
  else if HeapPc A st.pc ∧ ¬ MemPc st.pc then libWr rt (heapW A WLib.B g (tb + off) st.pc) st.data q
  else if st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc then libWr rt (fun _ _ ↦ False) st.data q
  else if WakeAt st ∨ WaitAt st then libWr rt (errW off tb) st.data q
  else if OtherIn st then
    libWr (otherRt rt (rowAt st)) (fun m q ↦ (rowAt st).wr m q ∨ InRange (tb + off) 4 q) st.data q
  else wWr rt off tb st q

theorem s_mono (A : AllocEntries) (rt : Runtime) (lib : Int64 → Prop) (off tb : BitVec 64) (g : WLib Th)
    (st : MachineState) {P Q : WLib Th → MachineState → Prop} (hPQ : ∀ g' s, P g' s → Q g' s)
    (h : sCall A rt lib off tb g st P) : sCall A rt lib off tb g st Q := by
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
  by_cases hf : WakeAt st ∨ WaitAt st
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_left_of_eq_true _ _ (eq_true hf)] at h ⊢
    exact f_mono hPQ h
  by_cases ho : OtherIn st
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false hf),
      ite_eq_left_of_eq_true _ _ (eq_true ho)] at h ⊢
    exact other_mono hPQ h
  · simp only [sCall, hs, hh, he, hf, ho, ite_false] at h ⊢
    exact w_mono rt off g.O tb st (hPQ g) h

/-- **The witness's calls unmap no byte that the library does not own after them** (`MapsKept`). -/
theorem s_maps (A : AllocEntries) (rt : Runtime) (lib : Int64 → Prop) (off tb : BitVec 64) (g : WLib Th)
    (st : MachineState) (P : WLib Th → MachineState → Prop) (h : sCall A rt lib off tb g st P) :
    sCall A rt lib off tb g st fun g' st' ↦ P g' st' ∧ Maps g' st st' := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, hs, and_self, not_false_eq_true, ite_true] at h ⊢
    exact start_maps h
  by_cases hh : HeapPc A st.pc ∧ ¬ MemPc st.pc
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true hh)] at h ⊢
    exact alloc_maps h
  by_cases he : st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_left_of_eq_true _ _ (eq_true he)] at h ⊢
    exact errno_maps h
  by_cases hf : WakeAt st ∨ WaitAt st
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_left_of_eq_true _ _ (eq_true hf)] at h ⊢
    exact f_maps h
  by_cases ho : OtherIn st
  · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false hf),
      ite_eq_left_of_eq_true _ _ (eq_true ho)] at h ⊢
    exact other_maps h
  · simp only [sCall, hs, hh, he, hf, ho, ite_false] at h ⊢
    exact w_maps h

theorem s_frame (A : AllocEntries) (rt : Runtime) (lib : Int64 → Prop) (off tb : BitVec 64) (g : WLib Th)
    (st : MachineState) (P : WLib Th → MachineState → Prop) (h : sCall A rt lib off tb g st P) :
    sCall A rt lib off tb g st fun g' st' ↦ P g' st' ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ sWr A rt off tb g st q ∨ g.O q ∨ g'.O q) := by
  by_cases hs : StartPc st.pc ∧ ¬ MemPc st.pc
  · have hw : sWr A rt off tb g st = libWr rt (startW (tb + off) st.pc) st.data :=
      funext fun q ↦ by simp only [sWr, hs, and_self, not_false_eq_true, ite_true]
    rw [hw]
    simp only [sCall, hs, and_self, not_false_eq_true, ite_true] at h ⊢
    exact start_frame h
  by_cases hh : HeapPc A st.pc ∧ ¬ MemPc st.pc
  · have hw : sWr A rt off tb g st = libWr rt (heapW A WLib.B g (tb + off) st.pc) st.data :=
      funext fun q ↦ by
        simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true hh)]
    rw [hw]
    simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_left_of_eq_true _ _ (eq_true hh)] at h ⊢
    exact alloc_frame h
  by_cases he : st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc
  · have hw : sWr A rt off tb g st = libWr rt (fun _ _ ↦ False) st.data :=
      funext fun q ↦ by
        simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
          ite_eq_left_of_eq_true _ _ (eq_true he)]
    rw [hw]
    simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_left_of_eq_true _ _ (eq_true he)] at h ⊢
    exact errno_frame h
  by_cases hf : WakeAt st ∨ WaitAt st
  · have hw : sWr A rt off tb g st = libWr rt (errW off tb) st.data :=
      funext fun q ↦ by
        simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
          ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_left_of_eq_true _ _ (eq_true hf)]
    rw [hw]
    simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_left_of_eq_true _ _ (eq_true hf)] at h ⊢
    exact f_frame h
  by_cases ho : OtherIn st
  · have hw : sWr A rt off tb g st =
        libWr (otherRt rt (rowAt st)) (fun m q ↦ (rowAt st).wr m q ∨ InRange (tb + off) 4 q) st.data :=
      funext fun q ↦ by
        simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
          ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false hf),
          ite_eq_left_of_eq_true _ _ (eq_true ho)]
    rw [hw]
    simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hh),
      ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false hf),
      ite_eq_left_of_eq_true _ _ (eq_true ho)] at h ⊢
    exact other_frame h
  · have hw : sWr A rt off tb g st = wWr rt off tb st := funext fun q ↦ by
      simp only [sWr, hs, hh, he, hf, ho, ite_false]
    rw [hw]
    simp only [sCall, hs, hh, he, hf, ho, ite_false] at h ⊢
    exact w_mono rt off g.O tb st (fun _ hs ↦ ⟨hs.1, fun q hq ↦ hs.2 q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inl h))⟩)
      (w_frame rt off g.O tb st _ h)

theorem s_agree (A : AllocEntries) (rt : Runtime) (lib : Int64 → Prop) (off tb : BitVec 64) (g : WLib Th)
    (st : MachineState) (P : WLib Th → MachineState → Prop) (d : DataMem) (h : sCall A rt lib off tb g st P)
    (hag : ∀ q, sRd A rt g st q ∨ sWr A rt off tb g st q → st.data.dmem.get? q = d.get? q) :
    sCall A rt lib off tb g ⟨{ st.data with dmem := d }, st.pc⟩ fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, sRd A rt g st q ∨ sWr A rt off tb g st q → s₁.data.dmem.get? q = st'.data.dmem.get? q := by
  have hv : (WakeAt (⟨{ st.data with dmem := d }, st.pc⟩ : MachineState) ∨
      WaitAt (⟨{ st.data with dmem := d }, st.pc⟩ : MachineState)) ↔ (WakeAt st ∨ WaitAt st) := Iff.rfl
  have hvo : OtherIn (⟨{ st.data with dmem := d }, st.pc⟩ : MachineState) ↔ OtherIn st := Iff.rfl
  have hvr : rowAt (⟨{ st.data with dmem := d }, st.pc⟩ : MachineState) = rowAt st := rfl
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
  by_cases hf : WakeAt st ∨ WaitAt st
  · simp only [sCall, sRd, sWr, ite_eq_right_of_eq_false _ _ (eq_false hs),
      ite_eq_right_of_eq_false _ _ (eq_false hh), ite_eq_right_of_eq_false _ _ (eq_false he),
      ite_eq_left_of_eq_true _ _ (eq_true hf)] at h hag ⊢
    split
    · exact f_agree h hag
    · exact absurd (hv.2 hf) ‹_›
  by_cases ho : OtherIn st
  · simp only [sCall, sRd, sWr, ite_eq_right_of_eq_false _ _ (eq_false hs),
      ite_eq_right_of_eq_false _ _ (eq_false hh), ite_eq_right_of_eq_false _ _ (eq_false he),
      ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_left_of_eq_true _ _ (eq_true ho)] at h hag ⊢
    split
    · exact absurd (hv.1 ‹_›) hf
    · split
      · rw [hvr]
        exact other_agree (rowAt_spec ho.1).1 h hag
      · exact absurd (hvo.2 ho) ‹_›
  · simp only [sCall, sRd, sWr, hs, hh, he, hf, ho, ite_false] at h hag ⊢
    split
    · exact absurd (hv.1 ‹_›) hf
    · split
      · exact absurd (hvo.1 ‹_›) ho
      · exact w_agree rt off g.O tb st (P g) d h hag

/-- **The library's contracts exist together**: under `LibApart`, `StartApart glibcAlloc` and `OtherApart`, for every
distance `off` of a thread's `errno` word from its block, one `LibCalls` is `MemCallIn` at the memory functions
(`MemCalls`), `TlsCall` at `__tls_get_addr` (`TlsCalls`), `ErrnoCallIn` at `__errno_location` (`ErrnoCalls`), the
futex's wake and wait at `syscall` (`FutexCalls`, a wait returning `0`), `StartCallIn` at the entries of a worker's
start (`StartCalls`), `AllocCallIn` at glibc's allocator's (`AllocCalls`, owning no byte of a live block or of the
image `Img`) and `OtherCallIn` at the rows of group A, no call at `pthread_create` (`OtherCalls`), each call whose
contract's premises hold returning (but group A's, which need not), leaves no streaming store unfenced
(`OthersFenced`), unmaps no byte it does not own after a call (`MapsKept`) and owns none of `Th` (`OwnApart`). It is
for any host and any places `lib`: it does not ask that the host places the stub `__tls_get_addr@PLT`
(`P03.stubCode`), so it says nothing of the stub; the start takes the stub's placement as its own premise, and the
library's text (`TextOk`) keeps `lib` off it (`not_lib_stub`). -/
theorem libCalls_all_exist (hA : LibApart) (hS : StartApart glibcAlloc) (hO : OtherApart) (rt : Runtime)
    (lib : Int64 → Prop) (off : BitVec 64) (Th Img : BitVec 64 → Prop) :
    ∃ C : LibCalls (WLib fun q ↦ Th q ∨ Img q), MemCalls rt.loose C ∧ TlsCalls rt C off ∧ ErrnoCalls rt C off ∧
      FutexCalls rt C off ∧ StartCalls rt C lib off WLib.B WLib.K ∧ AllocCalls rt glibcAlloc C off WLib.B WLib.K Img ∧
      (∀ lib, OthersFenced lib C) ∧ OwnApart C Th ∧ MapsKept C ∧ OtherCalls rt C off WLib.B WLib.K ∧
      (∀ g, C.ok g) ∧ ∀ g q, C.own g q ↔ g.O q := by
  have htls : ∀ (st : MachineState), st.pc = Kraken.label! "__tls_get_addr" → ¬ MemPc st.pc :=
    fun st h hm ↦ hA.ne.2.2.2.2.2.2 _ hm h
  have hts : Kraken.label! "__tls_get_addr" ≠ Kraken.label! "syscall" := by
    have h1 := hA.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at h1
    exact h1.2.2.2.1
  refine ⟨⟨sCall glibcAlloc rt lib off, fun _ ↦ sRd glibcAlloc rt, fun tb ↦ sWr glibcAlloc rt off tb, WLib.O, fun _ ↦ True,
    fun tb g st _ h ↦ s_mono glibcAlloc rt lib off tb g st (fun _ _ hs ↦ ⟨hs, fun _ ↦ trivial⟩) h,
    fun tb g st _ _ hPQ h ↦ s_mono glibcAlloc rt lib off tb g st hPQ h, s_frame glibcAlloc rt lib off, s_agree glibcAlloc rt lib off,
    fun _ _ _ ↦ true⟩,
    fun tb g st hm ↦ ⟨?_, ?_, fun P ↦ ?_, rfl⟩, fun tb g st h ↦ ?_, fun tb g st he ↦ ?_, fun tb g st hy ↦ ?_,
    fun tb g st hs ↦ ?_,
    ⟨fun g p n n' ↦ g.uniq p n n', fun g _ ↦ ⟨fun p n hB i hi ↦ g.bo p n hB i hi,
      fun q hq ho ↦ (g.ohole q ho).2 (.inr hq), fun p n hB i hi hq ↦ (g.bhole p n hB i hi).2 (.inr hq)⟩,
      fun tb g st hs ↦ ?_⟩, fun _ _ _ _ _ _ ↦ rfl,
    fun g q hq ho ↦ (g.ohole q ho).2 (.inl hq), fun tb g st P h ↦ s_mono glibcAlloc rt lib off tb g st
      (fun _ _ hs ↦ ⟨hs.1.1, hs.1.2, fun hnc hw ↦ maps_nc hs.2 hnc hw⟩)
      (s_frame glibcAlloc rt lib off tb g st _ (s_maps glibcAlloc rt lib off tb g st P h)),
    ⟨fun row hrow tb g st hat ↦ ?_, fun tb g st P hpc h ↦ ?_⟩, fun _ ↦ trivial, fun _ _ ↦ Iff.rfl⟩
  · funext q; simp only [sRd, WakeAt, WaitAt, OtherIn, hm, not_true_eq_false, and_false, false_and, or_self,
      ite_false, wRd, ite_true]
  · funext q; simp only [sWr, WakeAt, WaitAt, OtherIn, hm, not_true_eq_false, and_false, false_and, or_self,
      ite_false, wWr, ite_true]
  · simp only [sCall, WakeAt, WaitAt, OtherIn, hm, not_true_eq_false, and_false, false_and, or_self, ite_false,
      wCall, ite_true]
  · -- `__tls_get_addr`
    have hn1 : ¬ StartPc st.pc := fun h' ↦ hS.2 _ (start_mem h') (by simp [h])
    have hn2 : ¬ HeapPc glibcAlloc st.pc := fun h' ↦ hS.2 _ (heap_mem h') (by simp [h])
    have hn3 : ¬ st.pc = Kraken.label! "__errno_location" := fun e ↦
      hS.2 _ errno_mem (by rw [← e, h]; simp)
    have hn4 : ¬ (WakeAt st ∨ WaitAt st) := fun h' ↦ hts (h.symm.trans (h'.elim (·.1) (·.1)))
    have hn5 : ¬ OtherIn st := fun ⟨⟨_, hr, hat⟩, _⟩ ↦ (other_apart hO hA hS hr hat).2.2.1 h
    refine ⟨?_, ?_, fun P ↦ ?_⟩
    · funext q; simp only [sRd, hn1, hn2, hn3, hn4, hn5, false_and, ite_false, wRd, htls st h]
    · funext q; simp only [sWr, hn1, hn2, hn3, hn4, hn5, false_and, ite_false, wWr, htls st h]
    · simp only [sCall, hn1, hn2, hn3, hn4, hn5, false_and, ite_false, wCall, htls st h]
  · -- `__errno_location`
    have hn1 : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h ↦ errno_not_start hS (by rw [← he]; exact h.1)
    have hn2 : ¬ (HeapPc glibcAlloc st.pc ∧ ¬ MemPc st.pc) := fun h ↦ errno_not_heap hS (by rw [← he]; exact h.1)
    have he' : st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc :=
      ⟨he, not_mem_of hS (by rw [he]; exact errno_mem)⟩
    have hc : ∀ P, sCall glibcAlloc rt lib off tb g st P = ErrnoCallIn rt C0 off tb g st P := fun P ↦ by
      simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_left_of_eq_true _ _ (eq_true he')]
    refine ⟨?_, ?_, fun P ↦ Iff.of_eq (hc P), fun _ ↦ ⟨g, retWith st.data (tb + off) st.data.dmem,
      retWith_fs _ _ _, fun P hP ↦ errno_ret (cast (hc P) hP)⟩⟩
    · funext q
      simp only [sRd, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_left_of_eq_true _ _ (eq_true he')]
    · funext q
      simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_left_of_eq_true _ _ (eq_true he')]
  · -- the futex at `syscall`
    have hnm : ¬ MemPc st.pc := fun hm ↦ hA.ne.2.2.2.2.2.1 _ hm hy
    have hn1 : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h' ↦ hS.2 _ (start_mem h'.1) (by simp [hy])
    have hn2 : ¬ (HeapPc glibcAlloc st.pc ∧ ¬ MemPc st.pc) := fun h' ↦ hS.2 _ (heap_mem h'.1) (by simp [hy])
    have hn3 : ¬ (st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc) := fun h' ↦
      hS.2 _ errno_mem (by rw [← h'.1, hy]; simp)
    -- at a futex call the library's call, reads and writes are the futex's
    have hsc : ∀ P, (WakeAt st ∨ WaitAt st) → sCall glibcAlloc rt lib off tb g st P = fCall rt off tb g st P := fun P hf ↦ by
      simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_right_of_eq_false _ _ (eq_false hn3), ite_eq_left_of_eq_true _ _ (eq_true hf)]
    have hsr : (WakeAt st ∨ WaitAt st) → sRd glibcAlloc rt g st = libRd rt futexRd st.data := fun hf ↦ funext fun q ↦ by
      simp only [sRd, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_right_of_eq_false _ _ (eq_false hn3), ite_eq_left_of_eq_true _ _ (eq_true hf)]
    have hsw : (WakeAt st ∨ WaitAt st) → sWr glibcAlloc rt off tb g st = libWr rt (errW off tb) st.data := fun hf ↦
      funext fun q ↦ by
        simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
          ite_eq_right_of_eq_false _ _ (eq_false hn3), ite_eq_left_of_eq_true _ _ (eq_true hf)]
    have hret : ∀ P, (WakeAt st ∨ WaitAt st) → sCall glibcAlloc rt lib off tb g st P →
        P g (retWith st.data 0#64 st.data.dmem) :=
      fun P hf hP ↦ f_ret (cast (hsc P hf) hP)
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hk : WakeAt st := ⟨hy, hnm, hw.1, hw.2.1⟩
      have hf : WakeAt st ∨ WaitAt st := .inl hk
      exact ⟨hsr hf, hsw hf,
        fun P ↦ Iff.of_eq ((hsc P hf).trans (ite_eq_left hk)), fun _ ↦ ⟨g, _, retWith_fs _ _ _,
          fun P hP ↦ hret P hf hP⟩⟩
    · have hk : WaitAt st := ⟨hy, hnm, hw.1, hw.2.1⟩
      have hnk : ¬ WakeAt st := fun h' ↦ by have := h'.2.2.2; rw [hw.2.1] at this; cases this
      have hf : WakeAt st ∨ WaitAt st := .inr hk
      exact ⟨hsr hf, hsw hf,
        fun P ↦ Iff.of_eq ((hsc P hf).trans (ite_eq_right hnk)), fun _ ↦ ⟨g, _, retWith_fs _ _ _,
          fun P hP ↦ hret P hf hP⟩⟩
  · -- a worker's start
    have hs' : StartPc st.pc ∧ ¬ MemPc st.pc := ⟨hs, not_mem_of hS (start_mem hs)⟩
    refine ⟨?_, ?_, fun P ↦ ?_, fun _ ↦ ⟨retG glibcAlloc g st, retSt glibcAlloc st, retWith_fs _ _ _,
      fun P hP ↦ ?_⟩⟩
    · funext q; simp only [sRd, hs', and_self, not_false_eq_true, ite_true]
    · funext q; simp only [sWr, hs', and_self, not_false_eq_true, ite_true]
    · simp only [sCall, hs', and_self, not_false_eq_true, ite_true] <;> exact Iff.rfl
    · simp only [sCall, hs', and_self, not_false_eq_true, ite_true] at hP
      exact start_ret hS hP
  · -- the allocator
    have hn : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h ↦ heap_not_start hS hs h.1
    have hs' : HeapPc glibcAlloc st.pc ∧ ¬ MemPc st.pc := ⟨hs, not_mem_of hS (heap_mem hs)⟩
    refine ⟨?_, ?_, fun P ↦ ?_, fun _ ↦ ⟨retG glibcAlloc g st, retA glibcAlloc (tb + off) g st,
      by unfold retA; split <;> (try split) <;> exact retWith_fs _ _ _, fun P hP ↦ ?_⟩⟩
    · funext q; simp only [sRd, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')]
    · funext q; simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')]
    · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')] <;>
        exact Iff.rfl
    · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_left_of_eq_true _ _ (eq_true hs')] at hP
      exact alloc_ret hS hP
  · -- a row of group A
    obtain ⟨hnm, hnS, -, hny⟩ := other_apart hO hA hS hrow hat
    have hn1 : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h' ↦ hnS (start_mem h'.1)
    have hn2 : ¬ (HeapPc glibcAlloc st.pc ∧ ¬ MemPc st.pc) := fun h' ↦ hnS (heap_mem h'.1)
    have hn3 : ¬ (st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc) := fun h' ↦
      hnS (by rw [h'.1]; exact errno_mem)
    have hn4 : ¬ (WakeAt st ∨ WaitAt st) := fun h' ↦
      h'.elim (fun h ↦ hny ⟨h.1, h.2.2.1⟩) fun h ↦ hny ⟨h.1, h.2.2.1⟩
    have ho : OtherIn st := ⟨⟨row, hrow, hat⟩, hnm⟩
    have hr := rowAt_eq hO hrow hat
    refine ⟨?_, ?_, fun P ↦ ?_⟩
    · funext q
      simp only [sRd, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_right_of_eq_false _ _ (eq_false hn3), ite_eq_right_of_eq_false _ _ (eq_false hn4),
        ite_eq_left_of_eq_true _ _ (eq_true ho), hr]
    · funext q
      simp only [sWr, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_right_of_eq_false _ _ (eq_false hn3), ite_eq_right_of_eq_false _ _ (eq_false hn4),
        ite_eq_left_of_eq_true _ _ (eq_true ho), hr]
    · simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_right_of_eq_false _ _ (eq_false hn3), ite_eq_right_of_eq_false _ _ (eq_false hn4),
        ite_eq_left_of_eq_true _ _ (eq_true ho), hr] <;> exact Iff.rfl
  · -- no call at `pthread_create`
    obtain ⟨hnm, hnS, hnt, hny, hno⟩ := create_apart hO hpc
    have hn1 : ¬ (StartPc st.pc ∧ ¬ MemPc st.pc) := fun h' ↦ hnS (start_mem h'.1)
    have hn2 : ¬ (HeapPc glibcAlloc st.pc ∧ ¬ MemPc st.pc) := fun h' ↦ hnS (heap_mem h'.1)
    have hn3 : ¬ (st.pc = Kraken.label! "__errno_location" ∧ ¬ MemPc st.pc) := fun h' ↦
      hnS (by rw [h'.1]; exact errno_mem)
    have hn4 : ¬ (WakeAt st ∨ WaitAt st) := fun h' ↦ hny (h'.elim (·.1) (·.1))
    have hn5 : ¬ OtherIn st := fun h' ↦ hno h'.1
    have hc : sCall glibcAlloc rt lib off tb g st P = TlsCall rt True g.O off tb st (P g) := by
      simp only [sCall, ite_eq_right_of_eq_false _ _ (eq_false hn1), ite_eq_right_of_eq_false _ _ (eq_false hn2),
        ite_eq_right_of_eq_false _ _ (eq_false hn3), ite_eq_right_of_eq_false _ _ (eq_false hn4),
        ite_eq_right_of_eq_false _ _ (eq_false hn5), wCall, ite_eq_right_of_eq_false _ _ (eq_false hnm)]
    exact hnt (cast hc h).1

end

/-- **The library's contracts at the witness's live blocks and keys** (`WLib.B`, `WLib.K`), with glibc's allocator and
the Host's image, for any places `lib` of the library: `libModel_exists` with its blocks and keys named. -/
theorem libContracts_exists [Host] (hA : LibApart) (hS : StartApart glibcAlloc) (hO : OtherApart) (rt : Runtime)
    (lib : Int64 → Prop) (hT : TextOk lib) (off : BitVec 64) (Th : BitVec 64 → Prop) :
    ∃ C : LibCalls (WLib fun q ↦ Th q ∨ HostImage q), LibContracts rt C lib off WLib.B WLib.K ∧
      (∀ lib, OthersFenced lib C) ∧ OwnApart C Th ∧ (∀ g, C.ok g) ∧ ∀ g q, C.own g q ↔ g.O q := by
  obtain ⟨C, hm, ht, he, hf, hs, hal, hfe, ho, hmk, hoc, hok, hown⟩ :=
    libCalls_all_exist hA hS hO rt lib off Th HostImage
  exact ⟨C, ⟨hm, ht, he, hf, hs, hal, hA, hS, hmk, hoc, hO, hT⟩, hfe, ho, hok, hown⟩

/-- **The library's contracts exist at one `errno` offset** (`LibModel`), with glibc's allocator and the Host's image,
for any places `lib` of the library: `libCalls_all_exist` at `glibcAlloc` and `HostImage`, under `LibApart` and
`StartApart glibcAlloc`. Its `__cxa_thread_atexit_impl` has both ends: it returns (`start_ret`), and every fatal end
that `FatalEnd` allows is one of its ends (its call is `StartCallIn` itself). As `libCalls_all_exist`, for any host:
whether the host places the stub `__tls_get_addr@PLT` is not asked here. -/
theorem libModel_exists [Host] (hA : LibApart) (hS : StartApart glibcAlloc) (hO : OtherApart) (rt : Runtime)
    (lib : Int64 → Prop) (hT : TextOk lib) (off : BitVec 64) (Th : BitVec 64 → Prop) :
    ∃ C : LibCalls (WLib fun q ↦ Th q ∨ HostImage q), LibModel rt C lib off ∧ (∀ lib, OthersFenced lib C) ∧
      OwnApart C Th ∧ (∀ g, C.ok g) ∧ ∀ g q, C.own g q ↔ g.O q :=
  let ⟨C, hC, h⟩ := libContracts_exists hA hS hO rt lib hT off Th
  ⟨C, ⟨WLib.B, WLib.K, hC⟩, h⟩

end ProverAsm.Threads.Start
