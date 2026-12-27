module

public import ProverAsm.Commit.X64.Keep.PubExcl
import ProverAsm.Heavy

/-!
# Where the model's flags are, and `excl` for calls with their stacks off the hole

`segs_excl_of_off` gives `excl` outside the `OnceLock` if the writer's stack is off the flags' block of the model's
memory. `readPRep` allows that block at another address than the machine's block, so it does not give that premise.

`FlagsPlace` says where the model's block is: at the model's own address `a`, or it is the machine's block. The two are
not said to be equal. `readPRepAt` is `readPRep` with this fact.

- `readPRepAt_init`, `readPRepAt_reads`, `readPRepAt_final`: the fields `init`, `reads` and `final` for it.
- `pSteps_heap`, `FlagsPlace.run`: a step of the model allocates at `a` or keeps the block. So a segment's end keeps the
  fact, if the machine's block at the segment's start is still the machine's block.
- `segAt_off`: with the `G0` bytes from `a` in the hole and the call's stack off the hole, the call's stack is off the
  model's block. `segs_excl_hole` is `excl` from it.

**How this goes into `SinkCodeStepsOnce InHole`**, with `Rep := readPRepAt`:

- `start` gives both facts: its premise is that the stack is off the hole, and `Rep` holds at the entry.
- `At` at a boundary is `segAt` and these two facts. The first speaks of the entry only, so it is the same at each
  boundary. `stable` has `Rep` of the new memory and the new state as a premise, so it gives the second fact.
- `seg` has to give the second fact at its end, by `FlagsPlace.run`.

Not here: the bytes of the `OnceLock` (`segs_excl_once`), and the boundaries after `1`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## The place of the model's flags -/

/-- **The model's flags are at `a`, or they are the machine's block**: `s` is the model's state, `M` the machine's
memory. With no flags allocated in the model it says nothing. -/
def FlagsPlace (p a : BitVec 64) (M : DataMem) (s : DataMem × (Claim → MLoc)) : Prop :=
  ∀ b ∈ merkleHeap p s.1, b.1 = a ∨ b ∈ merkleHeap p M

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena Free : BitVec 64 → Prop}
  {a : BitVec 64} {M M' : DataMem} {s : DataMem × (Claim → MLoc)}

/-- Memory that agrees on the header has the same heap. -/
theorem merkleHeap_words {d d' : DataMem}
    (h : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    merkleHeap p d' = merkleHeap p d :=
  merkleHeap_hdr d d' fun q ⟨i, hi, e⟩ ↦ by rw [e]; exact h i hi

/-- The allocation puts the flags at `a`, or keeps the heap. -/
theorem pstep_heap (t : Nat) (x : DataMem × MLoc) :
    ∀ b ∈ merkleHeap p (pstep cx p Arena (fun _ ↦ a) t x).1, b.1 = a ∨ b ∈ merkleHeap p x.1 := by
  intro b hb
  unfold pstep at hb
  split at hb
  · dsimp only at hb
    unfold preClaim at hb
    split at hb
    · exact Or.inr hb
    · obtain ⟨-, e⟩ := mem_merkleHeap_iff.mp hb
      rw [e]
      exact Or.inl (initFlags_ptr x.1)
  · exact Or.inr hb

/-- A claim's step allocates the flags at `a`, or keeps the heap. -/
theorem cstep_heap (hL : Layout p base uptr N cut Arena Free) (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (c : Claim) (t : Nat) (x : DataMem × MLoc) :
    ∀ b ∈ merkleHeap p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t x).1, b.1 = a ∨ b ∈ merkleHeap p x.1 := by
  intro b hb
  unfold cstep at hb
  split at hb
  · rw [merkleHeap_words (memStep_hdr hL _ _)] at hb
    exact Or.inr hb
  · split at hb
    · exact Or.inr hb
    · rename_i hs
      have ht : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hs (.inl h)
      rw [merkleHeap_words (memStep_hdr hL _ _), claimMem_eq] at hb
      unfold preClaim at hb
      split at hb
      · rename_i ho
        have h2 : FlagsIn p Arena x.1 ∧ flagsLen p x.1 = cx.G0 :=
          Classical.byContradiction fun h ↦ hs (.inr ⟨ho, .inr h⟩)
        have hA : Arena (flagsPtr p x.1 + BitVec.ofNat 64 t) := h2.1.2 t (by rw [h2.2]; exact ht)
        rw [merkleHeap_words fun i hi ↦ setFlag_hdr hL hA hi] at hb
        exact Or.inr hb
      · have hA : Arena (flagsPtr p (initFlags cx p (fun _ ↦ a) x.1) + BitVec.ofNat 64 t) := by
          rw [initFlags_ptr]; exact hfa t ht
        rw [merkleHeap_words fun i hi ↦ setFlag_hdr hL hA hi] at hb
        obtain ⟨-, e⟩ := mem_merkleHeap_iff.mp hb
        rw [e]
        exact Or.inl (initFlags_ptr x.1)

/-- **A step of the published model allocates the flags at `a`, or keeps the heap.** -/
theorem pSteps_heap (hL : Layout p base uptr N cut Arena Free) (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    {first : Nat} {c : Claim} {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first c) (s : DataMem × (Claim → MLoc)) :
    ∀ b ∈ merkleHeap p (liftStep c f s).1, b.1 = a ∨ b ∈ merkleHeap p s.1 := by
  obtain ⟨t, -, rfl | rfl⟩ := mem_pSteps hf
  · exact pstep_heap t (s.1, s.2 c)
  · exact cstep_heap hL hfa c t (s.1, s.2 c)

/-- **The steps of a segment keep the place**, if each of the machine's blocks at the segment's start is still one. -/
theorem FlagsPlace.run (hL : Layout p base uptr N cut Arena Free) (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    {first : Nat} {c : Claim} (hM : ∀ b ∈ merkleHeap p M, b ∈ merkleHeap p M') :
    ∀ (l : List (DataMem × MLoc → DataMem × MLoc)) {s : DataMem × (Claim → MLoc)},
      (∀ f ∈ l, f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first c) → FlagsPlace p a M s →
        FlagsPlace p a M' (runSteps (l.map (liftStep c)) s)
  | [], _, _, h => fun b hb ↦ (h b hb).imp_right (hM b)
  | f :: l, s, hl, h => FlagsPlace.run hL hfa hM l (s := liftStep c f s)
      (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg)) fun b hb ↦
        (pSteps_heap hL hfa (hl f List.mem_cons_self) s b hb).elim Or.inl (h b)

end

/-! ## The representation with the place -/

section
variable [Host] {rt : Runtime} {S Ss Sc : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki w : Nat}
  {later : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → MLoc) → Prop}

/-- **`readPRep` with the place of the model's flags** (`FlagsPlace`), `a` the model's address. -/
def readPRepAt (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins)
    (a : BitVec 64) (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc)) : Prop :=
  readPRep cx σ0 T sc lanes m0 pin w M s ∧ FlagsPlace (frameAt m0 1344) a M s

/-- **`init`**: at the window's start the model's memory is the machine's. -/
theorem readPRepAt_init (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) (a : BitVec 64) (w : Nat) (d : DataMem)
    (hd : readPReady cx σ0 T sc lanes m0 msg pin a w d) :
    readPRepAt cx σ0 T sc lanes m0 pin a w d (d, MerkleInst.l0) :=
  ⟨readPRep_init h hS hps hcx a w d hd, fun _ hb ↦ Or.inr hb⟩

/-- **`reads`**: a change outside the job's bytes keeps the header, so it keeps the machine's block. -/
theorem readPRepAt_reads (w : Nat) (M M' : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRepAt cx σ0 T sc lanes m0 pin a w M s)
    (hs : ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M'.get? q = M.get? q) :
    readPRepAt cx σ0 T sc lanes m0 pin a w M' s := by
  refine ⟨readPRep_reads w M M' s h.1 hs, fun b hb ↦ (h.2 b hb).imp_right fun hM ↦ ?_⟩
  rw [merkleHeap_hdr M M' fun q hq ↦ hs q (Or.inl (readJ_hdr hq))]
  exact hM

/-- **`final`**: `readPRep_final`. -/
theorem readPRepAt_final (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRepAt cx σ0 T sc lanes m0 pin a w M s) :
    ∃ d, MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d s.1 ∧
      ∀ q, JobByte (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) M q → M.get? q = d.get? q :=
  readPRep_final w M s h.1

/-! ## `excl` -/

/-- **A call's stack is off the model's flags** at the boundaries `0` and `1`, if it is off the hole and the `G0` bytes
from `a` are in the hole. The model's block is the one at `a`, which is in the hole, or the machine's block, which is
off the stack (`HeapOffStack`). -/
theorem segAt_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (ha : ∀ q, InRange a cx.G0 q → InHole q) {c : Claim} {i : Nat} {σ : RtState} {m : MachineData} {b : Nat}
    (hb : b < 2) {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hat : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s)
    (hpl : FlagsPlace (frameAt m0 1344) a st.data.dmem s) (hstk : ∀ q, scratchRet m Ss q → ¬ InHole q) :
    ∀ q, scratchRet m Ss q → ¬ HeapAt (merkleHeap (frameAt m0 1344)) s.1 q := by
  rintro q hq ⟨x, hx, hin⟩
  have h0 := segAt_entry hb hat
  rcases hpl x hx with e | hM
  · obtain ⟨⟨-, d0, y, hR, -⟩, -⟩ := h0.rep
    obtain ⟨ho, hxe⟩ := mem_merkleHeap_iff.mp hx
    have hlen : x.2 = cx.G0 := by rw [hxe]; exact (len_of_onceP (layout_of_pin h hS hps) hR ho).2
    rw [e, hlen] at hin
    exact hstk q hq (ha q hin)
  · obtain ⟨σ₁, hc, -⟩ := h0.call
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHS⟩ := hc
    exact hHS x (readHeap_sub _ _ hM) q hin hq

/-- **`excl` outside the `OnceLock`** at the boundaries `0` and `1`, for a writer with its stack off the hole. -/
theorem segs_excl_hole (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (ha : ∀ q, InRange a cx.G0 q → InHole q) {lr lw : SegSet} {c c' : Claim} {i i' : Nat} {σ σ' : RtState}
    {m m' : MachineData} {b b' : Nat} (hb : b < 2) (hb' : b' < 2) {st : MachineState}
    {s : DataMem × (Claim → MLoc)} {q : BitVec 64}
    (hat : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s)
    (hpl : FlagsPlace (frameAt m0 1344) a st.data.dmem s) (hstk : ∀ q, scratchRet m Ss q → ¬ InHole q)
    (hw : sinkWr Ss m0 lw c i σ m b s q) (hj : JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) s.1 q)
    (ho : ¬ InRange (off (frameAt m0 1344) 288) 24 q) :
    ¬ sinkRd Ss m0 lr c' i' σ' m' b' s q ∧ ¬ sinkWr Ss m0 lw c' i' σ' m' b' s q :=
  segs_excl_of_off hb hb' hat (segAt_off h hS hps ha hb hat hpl hstk) hw hj ho

end

end

#guard_axioms pSteps_heap
#guard_axioms FlagsPlace.run
#guard_axioms readPRepAt_init
#guard_axioms readPRepAt_reads
#guard_axioms readPRepAt_final
#guard_axioms segAt_off
#guard_axioms segs_excl_hole

end ProverAsm.Commit.X64.Keep
