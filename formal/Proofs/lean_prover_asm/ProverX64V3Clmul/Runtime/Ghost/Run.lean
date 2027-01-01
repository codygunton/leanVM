module

public import ProverX64V3Clmul.Runtime.Ghost.Step
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A segment proved on one memory runs on another with the same bytes (x86-64)

A claim's sequential proof is about a memory of its own (its caller's memory, or a ghost memory that the job rebuilds);
the machine runs the claim on the pool's shared memory, where the other claims write. `segment_on`: a segment that is
confined to `Rd` and `Wr` (`RunStepIn`) on the memory `g` runs, confined to them, on each memory with `g`'s bytes on
`Rd` whose bytes of `Wr` are data memory where `g`'s are. It ends with the same registers, flags and program counter;
it writes the same bytes; and it keeps each other byte of the memory that it runs on.

**The limit: one segment between two calls of the allocator.** `RunStepIn` has the instructions and the calls of
`memcpy`, `memmove`, `memset` and `bcmp`, and no other call. `malloc`, `calloc`, `free`, `realloc` and `Once::call`
touch the runtime's memory, which is in neither `Rd` nor `Wr`, and their contracts speak of the memory of the call. So a
claim's run is split at each of them: this lemma covers each segment between two; the call itself goes through its
contract on the REAL memory; and after it the ghost memory is rebuilt, from the call's actual effects and the blocks that
the claim owns then. No theorem here takes a run past such a call.

What the caller must show:
- the run on `g` is confined (`RunStepIn`): a walk's access facts (`of_walk`), not a sequential theorem alone. A segment
  with no call of the C library gets it from its sequential theorem and an invariant that confines each step
  (`segment_of_seq`);
- `Rd` has each byte that the segment reads, its return address and the constants included: `step1In` and `MemCallIn` ask
  it of every access, relative to RSP or not, so a read outside `Rd` is no segment here;
- a byte that the segment writes and reads back is in `Rd` too, so there the two memories agree at the start.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open NativeRustcX64.Sym (step1Acc_iff)

@[expose] public section

/-- `post`, of the state with the first run's memory in place of the second's. -/
def Back (Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop) (d₀ d₂₀ : DataMem) (post : MachineState → Prop) (st : MachineState) : Prop :=
  ∃ d₁, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ st.data.dmem ∧ post ⟨{ st.data with dmem := d₁ }, st.pc⟩

open Classical in
/-- The memory `A` on the bytes `W`, `B` off them. -/
noncomputable def splice (W : BitVec 64 → Prop) (A B : DataMem) : DataMem :=
  B.filter (fun q _ ↦ !decide (W q)) ∪ A.filter (fun q _ ↦ decide (W q))

end

public section

private theorem splice_in {W : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : W q) :
    (splice W A B).get? q = A.get? q := by
  unfold splice
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_true, Bool.not_true]
  cases A[q]? <;> cases B[q]? <;> rfl

private theorem splice_out {W : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : ¬ W q) :
    (splice W A B).get? q = B.get? q := by
  unfold splice
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_false, Bool.not_false]
  cases A[q]? <;> cases B[q]? <;> rfl

theorem inRange_at (a : BitVec 64) {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by generalize BitVec.ofNat 64 i = x; bv_omega, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

private theorem inRange_idx {a : BitVec 64} {n : Nat} {q : BitVec 64} (h : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

private theorem mapped_at {d : DataMem} {a : BitVec 64} {n : Nat} {q : BitVec 64} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_idx h
  exact hm i hi

section
variable {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ d₁ d₂ : DataMem} {m : MachineData}

/-- A call that writes `W`: the first run's memory after it. -/
private theorem MemPair.call {W : BitVec 64 → Prop} {e : DataMem} (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂)
    (hm : ∀ q, W q → (d₁.get? q).isSome) (hW : ∀ q, W q → Wr₀ q)
    (he : ∀ q, ¬ W q → e.get? q = d₂.get? q) (hk : Kept d₂ e) : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ (splice W e d₁) e := by
  have hw : ∀ q, W q → Wr q := fun q hq ↦ hf.wrIn q (hW q hq) (hf.dom q ▸ hm q hq)
  refine ⟨hf.rdIn, hf.wrIn, fun q ↦ ?_, fun q hq ↦ ?_, fun q hq hs ↦ ?_, fun q ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ hk q (hf.kept q hq)⟩
  · by_cases h : W q
    · rw [splice_in h, ← hf.dom q, hm q h, hk q (hf.wr q (hw q h) (hm q h))]
    · rw [splice_out h, hf.dom q]
  · by_cases h : W q
    · rw [splice_in h]
    · rw [splice_out h, he q h, hf.rd q hq]
  · by_cases h : W q
    · rwa [splice_in h] at hs
    · rw [splice_out h] at hs
      exact hk q (hf.wr q hq hs)
  · by_cases h : W q
    · exact .inl (splice_in h).symm
    · rw [splice_out h, he q h]
      exact hf.eff q
  · have h : ¬ W q := fun h ↦ hq (hw q h)
    rw [splice_out h, he q h]
    exact hf.out q hq

/-- Bytes that the first run may read, and that are data memory in it, the second may read. -/
private theorem rd_of (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂) {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → Rd₀ q)
    (hm : Mapped d₁ a n) : ∀ q, InRange a n q → Rd q :=
  fun q hq ↦ hf.rdIn q (h q hq) (hf.dom q ▸ mapped_at hm hq)

private theorem wr_of (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂) {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → Wr₀ q)
    (hm : Mapped d₁ a n) : ∀ q, InRange a n q → Wr q :=
  fun q hq ↦ hf.wrIn q (h q hq) (hf.dom q ▸ mapped_at hm hq)

private theorem mapped_rd (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂) {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → Rd q)
    (hm : Mapped d₁ a n) : Mapped d₂ a n := fun i hi ↦ by
  rw [hf.rd _ (h _ (inRange_at a hi))]
  exact hm i hi

private theorem mapped_wr (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂) {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → Wr q)
    (hm : Mapped d₁ a n) : Mapped d₂ a n := fun i hi ↦ hf.wr _ (h _ (inRange_at a hi)) (hm i hi)

private theorem bytesOf_rd (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ d₁ d₂) {a : BitVec 64} {n : Nat} (h : ∀ q, InRange a n q → Rd q) :
    bytesOf d₂ a n = bytesOf d₁ a n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi ↦ by rw [hf.rd _ (h _ (inRange_at a (List.mem_range.mp hi)))]

/-- The scratch stack is data memory. -/
private theorem scratch_mapped {S : Nat} (hs : StackOk m S) {q : BitVec 64} (h : scratch m S q) : (m.dmem.get? q).isSome :=
  mapped_at hs.2.2 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

private theorem stack_byte {S k i : Nat} (hk : k ≤ S) (hi : i < k + 8) :
    scratchRet m S (rspOf m - BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold scratchRet
  have e : rspOf m - BitVec.ofNat 64 k + BitVec.ofNat 64 i =
      rspOf m - BitVec.ofNat 64 (k + j) + BitVec.ofNat 64 (j + i) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 k = x, BitVec.ofNat 64 i = y, BitVec.ofNat 64 j = z, rspOf m = r
    bv_omega
  rw [e]
  exact inRange_at _ (by omega)

private theorem stackOk_pair (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) {S k : Nat} (hk : k ≤ S)
    (h : ∀ q, scratchRet m S q → Rd q) (hs : StackOk m k) : StackOk { m with dmem := d₂ } k :=
  ⟨hs.1, hs.2.1, fun i hi ↦ by
    rw [show rspOf { m with dmem := d₂ } = rspOf m from rfl, hf.rd _ (h _ (stack_byte hk hi))]
    exact hs.2.2 i hi⟩

private theorem retOf_pair (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) {S : Nat} (h : ∀ q, scratchRet m S q → Rd q) :
    retOf { m with dmem := d₂ } = retOf m := by
  unfold retOf
  rw [show rspOf { m with dmem := d₂ } = rspOf m from rfl]
  dsimp only
  rw [loadInt_on fun i hi ↦ hf.rd _ (h _ ?_)]
  have := stack_byte (m := m) (Nat.zero_le S) (i := i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 0 = rspOf m by simp] at this

/-- The posts of `memcpy`, `memmove` and `memset`: `bs` at `dst`, all else kept. -/
private def FillPost (dst : BitVec 64) (n : Nat) (bs : List UInt8) (m m' : MachineData) : Prop :=
  reg m' .rax = dst ∧ BytesAt m'.dmem dst bs ∧ SameOutside m.dmem m'.dmem (InRange dst n) ∧ Saved m m'

/-- **A return of the second run is one of the first**, in the memory with the bytes written spliced in. -/
private theorem fill_back (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ m.dmem d₂) {S n : Nat} {dst : BitVec 64} {bs : List UInt8}
    (hlen : bs.length ≤ n) (hm : ∀ q, InRange dst n q ∨ scratch m S q → (m.dmem.get? q).isSome)
    (hw₀ : ∀ q, InRange dst n q ∨ scratch m S q → Wr₀ q) {m' : MachineData}
    (h : UpToScratch S (FillPost dst n bs) { m with dmem := d₂ } m') :
    ∃ e, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ e m'.dmem ∧ UpToScratch S (FillPost dst n bs) m { m' with dmem := e } := by
  have hw : ∀ q, InRange dst n q ∨ scratch m S q → Wr q := fun q hq ↦ hf.wrIn q (hw₀ q hq) (hf.dom q ▸ hm q hq)
  obtain ⟨⟨d, ⟨hrax, hb, hs, hr, hkd⟩, ho⟩, hk⟩ := h
  have hoff : ∀ q, ¬ (InRange dst n q ∨ scratch m S q) → m'.dmem.get? q = d₂.get? q := fun q hq ↦
    (ho q fun h ↦ hq (.inr h)).trans (hs q fun h ↦ hq (.inl h))
  refine ⟨_, MemPair.call hf hm hw₀ hoff hk, ⟨splice (InRange dst n) d m.dmem, ⟨hrax, fun i hi ↦ ?_, fun q hq ↦ splice_out hq, hr,
    fun q hq ↦ ?_⟩, fun q hq ↦ ?_⟩, fun q hq ↦ ?_⟩
  · exact (splice_in (inRange_at dst (Nat.lt_of_lt_of_le hi hlen))).trans (hb i hi)
  · by_cases h : InRange dst n q
    · exact (splice_in h).symm ▸ hkd q (hf.wr q (hw q (.inl h)) hq)
    · exact (splice_out h).symm ▸ hq
  · by_cases h : InRange dst n q
    · exact (splice_in (W := fun q ↦ InRange dst n q ∨ scratch m S q) (.inl h)).trans ((ho q hq).trans (splice_in h).symm)
    · exact (splice_out (W := fun q ↦ InRange dst n q ∨ scratch m S q) (by rintro (h' | h') <;> contradiction)).trans
        (splice_out h).symm
  · by_cases h : InRange dst n q ∨ scratch m S q
    · exact (splice_in (W := fun q ↦ InRange dst n q ∨ scratch m S q) h).symm ▸ hk q (hf.wr q (hw q h) hq)
    · exact (splice_out (W := fun q ↦ InRange dst n q ∨ scratch m S q) h).symm ▸ hq

private theorem bytesOf_length (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesOf d a n).length = n := by
  simp [bytesOf]

end

section
variable [Kraken.Labels] {rt : Runtime} {exe : Executable} {Rd₀ Wr₀ Rd Wr : BitVec 64 → Prop} {d₀ d₂₀ d₂ : DataMem}
  {st : MachineState} {post : MachineState → Prop}

/-- **A call of `memcpy`, `memmove`, `memset` or `bcmp` from the other memory.** The contracts leave the scratch stack
arbitrary, so each return from `d₂` is matched with the return from the first memory that has its scratch bytes. -/
theorem MemCallIn.pair (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ st.data.dmem d₂) (h : MemCallIn rt.loose Rd₀ Wr₀ st post) :
    MemCallIn rt.loose Rd Wr ⟨{ st.data with dmem := d₂ }, st.pc⟩ (Back Rd₀ Wr₀ Rd Wr d₀ d₂₀ post) := by
  rcases h with ⟨S, hS, hpc, ⟨s0, md, ms, h1, h2, h3, h4⟩, hs, hdf, hr, hw, hp⟩ | ⟨S, hS, hpc, ⟨hs, md, ms, h1, h2, h3⟩, hdf, hr, hw, hp⟩ |
    ⟨S, hS, hpc, ⟨s0, md, h1, h2⟩, hs, hdf, hr, hw, hp⟩ | ⟨S, hS, hpc, ⟨hs, ma, mb, h1, h2⟩, hdf, hr, hw, hp⟩
  · have hms : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data S q → (st.data.dmem.get? q).isSome :=
      fun q hq ↦ hq.elim (mapped_at md) (scratch_mapped hs)
    have hr₁ := rd_of hf (fun q hq ↦ hr q (.inl hq)) ms
    have hst := rd_of hf (a := rspOf st.data - BitVec.ofNat 64 S) (n := S + 8) (fun q hq ↦ hr q (.inr hq)) hs.2.2
    have hr' := fun q hq ↦ Or.elim hq (hr₁ q) (hst q)
    have hw' := fun q hq ↦ hf.wrIn q (hw q hq) (hf.dom q ▸ hms q hq)
    refine .inl ⟨S, hS, hpc, ⟨stackOk_pair hf (Nat.zero_le S) hst s0, mapped_wr hf (fun q hq ↦ hw' q (.inl hq)) md,
      mapped_rd hf hr₁ ms, h1, h2, h3, h4⟩, stackOk_pair hf (Nat.le_refl S) hst hs, .loose hdf.call, hr', hw', ?_⟩
    rintro st' ⟨hpc', hrsp, hu, hdf'⟩
    rw [retOf_pair hf hst] at hpc'
    have hu' : UpToScratch S (FillPost (reg st.data .rdi) (reg st.data .rdx).toNat
        (bytesOf d₂ (reg st.data .rsi) (reg st.data .rdx).toNat)) { st.data with dmem := d₂ } st'.data := hu
    rw [bytesOf_rd hf hr₁] at hu'
    obtain ⟨e, he, hq⟩ := fill_back hf (Nat.le_of_eq (bytesOf_length _ _ _)) hms hw hu'
    exact ⟨e, he, hp _ ⟨hpc', hrsp, hq, hdf'⟩⟩
  · have hms : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data S q → (st.data.dmem.get? q).isSome :=
      fun q hq ↦ hq.elim (mapped_at md) (scratch_mapped hs)
    have hr₁ := rd_of hf (fun q hq ↦ hr q (.inl hq)) ms
    have hst := rd_of hf (a := rspOf st.data - BitVec.ofNat 64 S) (n := S + 8) (fun q hq ↦ hr q (.inr hq)) hs.2.2
    have hr' := fun q hq ↦ Or.elim hq (hr₁ q) (hst q)
    have hw' := fun q hq ↦ hf.wrIn q (hw q hq) (hf.dom q ▸ hms q hq)
    refine .inr (.inl ⟨S, hS, hpc, ⟨stackOk_pair hf (Nat.le_refl S) hst hs, mapped_wr hf (fun q hq ↦ hw' q (.inl hq)) md,
      mapped_rd hf hr₁ ms, h1, h2, h3⟩, .loose hdf.call, hr', hw', ?_⟩)
    rintro st' ⟨hpc', hrsp, hu, hdf'⟩
    rw [retOf_pair hf hst] at hpc'
    have hu' : UpToScratch S (FillPost (reg st.data .rdi) (reg st.data .rdx).toNat
        (bytesOf d₂ (reg st.data .rsi) (reg st.data .rdx).toNat)) { st.data with dmem := d₂ } st'.data := hu
    rw [bytesOf_rd hf hr₁] at hu'
    obtain ⟨e, he, hq⟩ := fill_back hf (Nat.le_of_eq (bytesOf_length _ _ _)) hms hw hu'
    exact ⟨e, he, hp _ ⟨hpc', hrsp, hq, hdf'⟩⟩
  · have hms : ∀ q, InRange (reg st.data .rdi) (reg st.data .rdx).toNat q ∨ scratch st.data S q → (st.data.dmem.get? q).isSome :=
      fun q hq ↦ hq.elim (mapped_at md) (scratch_mapped hs)
    have hst := rd_of hf (a := rspOf st.data - BitVec.ofNat 64 S) (n := S + 8) hr hs.2.2
    have hw' := fun q hq ↦ hf.wrIn q (hw q hq) (hf.dom q ▸ hms q hq)
    refine .inr (.inr (.inl ⟨S, hS, hpc, ⟨stackOk_pair hf (Nat.zero_le S) hst s0, mapped_wr hf (fun q hq ↦ hw' q (.inl hq)) md, h1, h2⟩,
      stackOk_pair hf (Nat.le_refl S) hst hs, .loose hdf.call, hst, hw', ?_⟩))
    rintro st' ⟨hpc', hrsp, hu, hdf'⟩
    rw [retOf_pair hf hst] at hpc'
    obtain ⟨e, he, hq⟩ := fill_back (bs := List.replicate (reg st.data .rdx).toNat (UInt8.ofNat (reg st.data .rsi).toNat)) hf
      (Nat.le_of_eq List.length_replicate) hms hw hu
    exact ⟨e, he, hp _ ⟨hpc', hrsp, hq, hdf'⟩⟩
  · have hst := rd_of hf (a := rspOf st.data - BitVec.ofNat 64 S) (n := S + 8) (fun q hq ↦ hr q (.inr (.inr hq))) hs.2.2
    have hra := rd_of hf (fun q hq ↦ hr q (.inl hq)) ma
    have hrb := rd_of hf (fun q hq ↦ hr q (.inr (.inl hq))) mb
    have hr' := fun q hq ↦ Or.elim hq (hra q) fun hq ↦ Or.elim hq (hrb q) (hst q)
    have hw' := fun q hq ↦ hf.wrIn q (hw q hq) (hf.dom q ▸ scratch_mapped hs hq)
    refine .inr (.inr (.inr ⟨S, hS, hpc, ⟨stackOk_pair hf (Nat.le_refl S) hst hs, mapped_rd hf hra ma,
      mapped_rd hf hrb mb, h1, h2⟩, hdf, hr', hw', ?_⟩))
    rintro st' ⟨hpc', hrsp, ⟨heq, ho, hregs, hk⟩, hdf'⟩
    rw [retOf_pair hf hst] at hpc'
    have heq' : (reg st'.data .rax).setWidth 32 = 0 ↔ bytesOf d₂ (reg st.data .rdi) (reg st.data .rdx).toNat =
      bytesOf d₂ (reg st.data .rsi) (reg st.data .rdx).toNat := heq
    rw [bytesOf_rd hf hra, bytesOf_rd hf hrb] at heq'
    refine ⟨_, MemPair.call hf (fun _ ↦ scratch_mapped hs) hw ho hk, hp _ ⟨hpc', hrsp, ⟨heq', fun q hq ↦ splice_out hq, hregs, fun q hq ↦ ?_⟩, hdf'⟩⟩
    by_cases h : scratch st.data S q
    · exact (splice_in h).symm ▸ hk q (hf.wr q (hw' q h) hq)
    · exact (splice_out h).symm ▸ hq

/-- **One step of a segment from the other memory.** -/
theorem RunStepIn.pair (hf : MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ st.data.dmem d₂) (h : RunStepIn exe rt.loose Rd₀ Wr₀ st post) :
    RunStepIn exe rt.loose Rd Wr ⟨{ st.data with dmem := d₂ }, st.pc⟩ (Back Rd₀ Wr₀ Rd Wr d₀ d₂₀ post) :=
  h.imp (fun h ↦ step1Acc_iff.mp (step1Acc_ghost hf (step1Acc_iff.mpr h))) (MemCallIn.pair hf)

/-- **A segment from the other memory.** -/
theorem eventually_pair (h : Eventually (RunStepIn exe rt.loose Rd₀ Wr₀) post st) :
    ∀ d₂, MemPair Rd₀ Wr₀ Rd Wr d₀ d₂₀ st.data.dmem d₂ →
      Eventually (RunStepIn exe rt.loose Rd Wr) (Back Rd₀ Wr₀ Rd Wr d₀ d₂₀ post) ⟨{ st.data with dmem := d₂ }, st.pc⟩ := by
  induction h with
  | done s hq => exact fun d₂ hf ↦ .done _ ⟨s.data.dmem, hf, hq⟩
  | step s mid hs _ ih =>
    exact fun d₂ hf ↦ .step _ _ (hs.pair hf) fun s' ⟨d₁, hf', hm⟩ ↦ ih _ hm s'.data.dmem hf'

/-- **A segment proved on the memory `g` runs on the state's own memory**, when the two agree on what it may read, and the
bytes that it may write are data memory there where they are in `g`. The segment ends in `Q`, taken of the memory `g'`
that the run on `g` ends with, and the real memory
- is `g'` on `Rd`;
- off `Wr` is as it was, as `g'` is;
- at each byte is `g'`'s, or as it was where `g'` is as `g` was: the run writes the same bytes on both. -/
theorem segment_on {Q : MachineState → Prop} {g : DataMem}
    (h : Eventually (RunStepIn exe rt.loose Rd Wr) Q ⟨{ st.data with dmem := g }, st.pc⟩)
    (hr : ∀ q, Rd q → st.data.dmem.get? q = g.get? q)
    (hw : ∀ q, Wr q → (g.get? q).isSome → (st.data.dmem.get? q).isSome) :
    Eventually (RunStepIn exe rt.loose Rd Wr) (fun st' ↦ ∃ g', Q ⟨{ st'.data with dmem := g' }, st'.pc⟩ ∧
      (∀ q, Rd q → st'.data.dmem.get? q = g'.get? q) ∧
      (∀ q, ¬ Wr q → g'.get? q = g.get? q ∧ st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ q, st'.data.dmem.get? q = g'.get? q ∨
        (g'.get? q = g.get? q ∧ st'.data.dmem.get? q = st.data.dmem.get? q)) st :=
  (eventually_pair h st.data.dmem (.init (fun _ h _ ↦ h) (fun _ h _ ↦ h) hr hw)).monoR fun _ ⟨g', hf, hq⟩ ↦
    ⟨g', hq, hf.rd, hf.out, hf.eff⟩

omit [Kraken.Labels] in
private theorem all_and {P Q : MachineState → Prop} {e : Effects} (h : e.All P) (h' : AllIn Rd Wr Q e) :
    AllIn Rd Wr (fun s ↦ P s ∧ Q s) e := by
  induction e with
  | done a => exact ⟨h, h'⟩
  | undefined _ ih => exact fun v ↦ ih v (h v) (h' v)
  | require_read_access _ _ ih => exact ⟨h'.1, ih () h h'.2⟩
  | require_write_access _ _ ih => exact ⟨h'.1, ih () h h'.2⟩
  | require_exec_access _ _ ih => exact ih () h h'
  | _ => exact h.elim

/-- **A sequential segment theorem and its access certificate give the confined segment.** The certificate is an invariant
`I` of the run: from a state of `I` that has not ended (`Q`), the step reads only `Rd`, writes only `Wr` and stays in `I`.
The sequential theorem says that the run ends, and where. A segment with a call of `memcpy` or its like is not of this
form: there the sequential theorem runs the callee's own code, and `RunStepIn` takes the call as one step. -/
theorem confine {I Q : MachineState → Prop} (h : Eventually (_root_.step1 exe) Q st) (hI : I st)
    (hacc : ∀ s, I s → ¬ Q s → step1In exe Rd Wr s I) :
    Eventually (RunStepIn exe rt Rd Wr) (fun s ↦ Q s ∧ I s) st := by
  induction h with
  | done s hq => exact .done _ ⟨hq, hI⟩
  | step s mid hs _ ih =>
    by_cases hq : Q s
    · exact .done _ ⟨hq, hI⟩
    · exact .step _ _ (.inl (all_and hs (hacc s hI hq))) fun s' h' ↦ ih s' h'.1 h'.2

/-- A walk whose accesses are within `Rd` and `Wr` (`step1Acc`, as the symbolic executor gives it) is a confined segment. -/
theorem of_walk {Q : MachineState → Prop} (h : Eventually (Sym.step1Acc Rd Wr exe) Q st) :
    Eventually (RunStepIn exe rt Rd Wr) Q st :=
  h.of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp h)

/-- **The claim's segment from its sequential theorem on `g` and the access certificate** (`confine`, then `segment_on`). -/
theorem segment_of_seq {I Q : MachineState → Prop} {g : DataMem}
    (h : Eventually (_root_.step1 exe) Q ⟨{ st.data with dmem := g }, st.pc⟩) (hI : I ⟨{ st.data with dmem := g }, st.pc⟩)
    (hacc : ∀ s, I s → ¬ Q s → step1In exe Rd Wr s I) (hr : ∀ q, Rd q → st.data.dmem.get? q = g.get? q)
    (hw : ∀ q, Wr q → (g.get? q).isSome → (st.data.dmem.get? q).isSome) :
    Eventually (RunStepIn exe rt.loose Rd Wr) (fun st' ↦ ∃ g', (Q ⟨{ st'.data with dmem := g' }, st'.pc⟩ ∧
      I ⟨{ st'.data with dmem := g' }, st'.pc⟩) ∧ (∀ q, Rd q → st'.data.dmem.get? q = g'.get? q) ∧
      (∀ q, ¬ Wr q → g'.get? q = g.get? q ∧ st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ q, st'.data.dmem.get? q = g'.get? q ∨
        (g'.get? q = g.get? q ∧ st'.data.dmem.get? q = st.data.dmem.get? q)) st :=
  segment_on (confine h hI hacc) hr hw

end

end

#guard_axioms segment_on
#guard_axioms segment_of_seq
#guard_axioms of_walk

end ProverAsm.Runtime
