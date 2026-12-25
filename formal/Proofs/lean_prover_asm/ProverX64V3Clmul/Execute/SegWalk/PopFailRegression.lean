module

public import ProverX64V3Clmul.Execute.SegWalk.Streams
public import ProverAsm.Runtime.Witness
import ProverAsm.Heavy

/-!
# Regression: `PopFailPre` pins the popped entry's length word (x86-64)

A stream whose model entry at the cursor holds `1` value, popped into a destination of `2`: the
model's pop fails (`Fault::Witness`, tag `5`). `Stream::pop` does not read the model: it compares
the entry's `Vec` length word (`16(%rcx,%r8,8)`, `.Lfunc_begin539`) with `len`. With that word `2`
in memory the compare is equal and the call succeeds (tag `-1`), so a `PopFailOk` whose
precondition admits the state is false.

`mem` is that state: the stream's 40 bytes at `0x1000` (entries' slice `0x2000`, count `1`, cursor
`0`) and the entry's length word `2` at `0x2010`.

- `old_admits`: the stream part of the former precondition (`StreamAt`, the only conjunct about the
  stream's memory) holds on `mem`, the model's pop of `2` fails with the length fault, and the
  word the code compares is `2`;
- `new_rejects`: `PopFailPre` (its `EntryVecAt` of the entry at the cursor, `PopFailPre.entryLen`)
  holds on no machine whose memory is `mem`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PopFailRegression

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun (StreamAt)
open ProverAsm.Runtime.Witness (store wordAt_store_self wordAt_store_other)
open ProverAsm.Model.Execute (Stream)

@[expose] public section

/-- The stream's 40 bytes. -/
abbrev sA : BitVec 64 := 0x1000#64

/-- The entries' slice: one entry's `Vec<F192>` header. -/
abbrev eA : BitVec 64 := 0x2000#64

/-- One entry of one value, the cursor at it. -/
def st : Stream := ⟨some #[[0]], 0⟩

/-- The stream's entries' pointer, their count `1` and its cursor `0`; the entry's length word
`2`. -/
def mem : DataMem :=
  store (store (store (store ∅ (sA + 16#64) eA.toNat 8) (sA + 24#64) 1 8) (sA + 32#64) 0 8)
    (eA + 16#64) 2 8

/-- The entry's length word, where `Stream::pop` reads it: `2`. -/
theorem len_word : WordAt mem (eA + 16#64) 8 2 := by
  unfold mem; word_at

/-- The address of the entry at the cursor's length word. -/
theorem lenAddr : (eA, 1).1 + BitVec.ofNat 64 (24 * st.next) + 16#64 = eA + 16#64 := by decide

/-- **The former precondition admits the state**: the stream's 40 bytes hold `st`, the model's pop
of `2` fails (length), and the length word the code compares with `2` is `2`. -/
theorem old_admits :
    StreamAt mem sA (eA, 1) st ∧ st.pop 2 = .error (.witness .length) ∧
      WordAt mem ((eA, 1).1 + BitVec.ofNat 64 (24 * st.next) + 16#64) 8 2 := by
  refine ⟨⟨by unfold mem; word_at, by unfold mem; word_at, by decide, fun es h ↦ ?_,
    by unfold mem; word_at⟩, rfl, by rw [lenAddr]; exact len_word⟩
  rw [show st.entries = some #[[0]] from rfl] at h
  cases h
  rfl

/-- **The strengthened precondition rejects it**: no machine with memory `mem` meets
`PopFailPre` for `st` popped into `2`. -/
theorem new_rejects [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
    {rd : BitVec 64 → Prop} {m : MachineData} (hm : m.dmem = mem) :
    ¬ PopFailPre rt S σ st (eA, 1) 2 rd m := by
  intro h
  have hE := h.entryLen (ents := #[[0]]) rfl (by decide)
  rw [hm, lenAddr] at hE
  exact absurd (hE.2.symm.trans len_word.2) (by decide)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.PopFailRegression.old_admits
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.PopFailRegression.new_rejects

end ProverX64V3Clmul.Execute.SegWalk.PopFailRegression
