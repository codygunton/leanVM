module

public import ProverAsm.Contract.Prove.ImageStages
public import ProverAsm.Contract.Prove.ExecutionFreed
public import ProverAsm.Contract.Prove.Hold
import ProverAsm.Heavy

/-!
# Where a new live block comes from: `NewLiveFrom` from the contracts' own clauses

`Source` (`Contract/Prove/ExecutionFreed.lean`) is the relation that the contracts of the executor and of
`prove_execution` use: a byte that the runtime may come to own or hand out in a call is its own, not data memory, or in
a block that the call frees.

- `newLiveFrom_of_source`: a contract whose new live blocks have `Source` bytes gives `NewLiveFrom`, if the blocks that
  it may free were live.
- `*.newLiveFrom`: the allocator's posts give it, for each runtime.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End

@[expose] public section

section
variable {G : BitVec 64 → Prop} {Fd : HeapBlock → Prop} {σ σ' : RtState} {m m' : MachineData} {S n : Nat}
  {p : BitVec 64}

/-- A byte from `Source` was the runtime's, unmapped or in a live block, if the blocks that the call may free were live.
-/
theorem srcByte_of_source (hF : ∀ b, Fd b → b ∈ σ.live) {q : BitVec 64} (h : Source σ m Fd q) : SrcByte σ m q :=
  h.imp_right (·.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, hF b hb, hin⟩)

/-- **A contract that names the source of its new live blocks gives `NewLiveFrom`.** `hF`: the blocks that the call may
free were live. -/
theorem newLiveFrom_of_source
    (h : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, Source σ m Fd (b.1 + BitVec.ofNat 64 i))
    (hF : ∀ b, Fd b → b ∈ σ.live) : NewLiveFrom σ m σ' :=
  fun b hb ↦ (h b hb).imp_right fun hn q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact srcByte_of_source hF (hn i hi)

/-- **No new live block**: each block live at the end was live. -/
theorem newLiveFrom_of_sub (h : ∀ b ∈ σ'.live, b ∈ σ.live) : NewLiveFrom σ m σ' := fun b hb ↦ .inl (h b hb)

/-- **One block handed out**: the bytes `G` that the caller gave are `SrcByte`s. -/
theorem newLiveFrom_of_handed (hh : Handed S σ σ' G m m' p n) (hG : ∀ q, G q → SrcByte σ m q)
    (hl : ∀ b ∈ σ'.live, b = (p, n) ∨ b ∈ σ.live) : NewLiveFrom σ m σ' := fun b hb ↦ by
  rcases hl b hb with rfl | hb
  · refine .inr fun q hq ↦ ?_
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (hh.2.2 i hi).1.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) (hG _)
  · exact .inl hb

end

section
variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {m m' : MachineData} {S n : Nat}
  {p : BitVec 64}

/-- **`malloc`, `calloc`, `__rust_alloc`, `__rust_alloc_zeroed`** (`Allocated`), for each runtime. -/
theorem _root_.ProverAsm.Runtime.Allocated.newLiveFrom {align : BitVec 64 → Prop}
    (h : Allocated rt S σ σ' m m' p n align Host.refuses) : NewLiveFrom σ m σ' ∧ HoleKept m m' := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨?_, h3⟩
  rcases h2 with ⟨-, hl⟩ | ⟨-, hh, -, hl⟩
  · exact newLiveFrom_of_sub fun b hb ↦ hl ▸ hb
  · exact newLiveFrom_of_handed hh (fun _ h ↦ h.elim) fun b hb ↦ List.mem_cons.mp (hl ▸ hb)

omit [Kraken.Labels] in
/-- **`realloc`'s success** (and `__rust_realloc`'s): the new block may reuse the old one, which was live. -/
theorem newLiveFrom_realloc {q : BitVec 64} {n0 : Nat} (hh : Handed S σ σ' (InRange p n0) m m' q n)
    (hb : (p, n0) ∈ σ.live) (hl : σ'.live = (q, n) :: σ.live.erase (p, n0)) : NewLiveFrom σ m σ' :=
  newLiveFrom_of_handed hh (fun _ h ↦ .inr (.inr ⟨_, hb, h⟩)) fun _ hx ↦
    (List.mem_cons.mp (hl ▸ hx)).imp_right List.mem_of_mem_erase

/-- **`posix_memalign`**, for each runtime. -/
theorem _root_.ProverAsm.Runtime.PosixMemalignPost.newLiveFrom (h : PosixMemalignPost rt S σ m m' Host.refuses) :
    ∃ σ', NewLiveFrom σ m σ' ∧ HoleKept m m' ∧ rt.Inv σ' m'.dmem := by
  obtain ⟨σ', h1 | h1, h2⟩ := h
  · obtain ⟨-, q, hrt, -, -, hh, -, hl⟩ := h1
    exact ⟨σ', newLiveFrom_of_handed hh (fun _ h ↦ h.elim) fun b hb ↦ List.mem_cons.mp (hl ▸ hb), h2, hrt.2.1⟩
  · obtain ⟨-, hrt, hl⟩ := h1
    exact ⟨σ', newLiveFrom_of_sub fun b hb ↦ hl ▸ hb, h2, hrt.2.1⟩

/-- **`free`**, for each runtime. -/
theorem _root_.ProverAsm.Runtime.FreePost.newLiveFrom (h : FreePost rt S σ n m m') :
    ∃ σ', NewLiveFrom σ m σ' ∧ HoleKept m m' ∧ rt.Inv σ' m'.dmem := by
  obtain ⟨σ', h1 | h1, h2⟩ := h
  · exact ⟨σ', newLiveFrom_of_sub fun b hb ↦ h1.2.2 ▸ hb, h2, h1.2.1.2.1⟩
  · exact ⟨σ', newLiveFrom_of_sub fun b hb ↦ List.mem_of_mem_erase (h1.2.2 ▸ hb), h2, h1.2.1.2.1⟩

end

end

#guard_axioms srcByte_of_source
#guard_axioms newLiveFrom_of_source
#guard_axioms ProverAsm.Runtime.Allocated.newLiveFrom
#guard_axioms newLiveFrom_realloc
#guard_axioms ProverAsm.Runtime.PosixMemalignPost.newLiveFrom
#guard_axioms ProverAsm.Runtime.FreePost.newLiveFrom

end ProverAsm.Contract.Prove.EntryImage
