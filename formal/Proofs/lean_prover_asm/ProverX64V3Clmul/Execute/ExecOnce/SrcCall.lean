module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanCall
public import ProverX64V3Clmul.Execute.ExecOnce.EntriesCall
public import ProverX64V3Clmul.Execute.ExecOnce.EntryShared
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Hints
public import ProverAsm.Model.End.WitnessCols
import ProverAsm.Model.End.Repr
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The program and the witness of `execute_once`'s entry (x86-64)

From the entry's memory, the sources that the plan at 1229 asks:

- `progSrc_of`: the program's ops and sites (`ProgSrc`), from `ProgramIn`;
- `hintsAt_of`: the lists' hints at the hint map's pointers `hintPtr` (`HintsAt`), from `HintMapAt`;
- `witSrc_of`, `witOf_src`: the witness's columns in its blocks (`WitSrc`) and its array (`WitOf`), from
  `ExecuteOncePre` and `ColsLaw`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open LeanVM.Parameters (E)

public section

/-- Two offsets, one after the other. -/
private theorem off_add (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section program
variable [Kraken.Labels] {c : Call} {p : ProverAsm.Model.Shim.Program} {hs : List (Nat × List RHint)}

omit [Kraken.Labels] in
/-- **The program's ops and sites.** -/
theorem progSrc_of (h : ProgramIn (ProgIn c) c.m0.dmem c.prog p) (hnw : NoWrap c.prog 216) :
    ∃ ops, ProgSrc c c.m0.dmem (p.decoded.compiled hs) ops := by
  obtain ⟨⟨v, h1, -, h3, h4, h5⟩, -, -, -, hs, hsR, hb⟩ := h
  refine ⟨v.ptr, ?_, h1.2.1, h1.2.2.1, fun i hi ↦ h5 i hi, ⟨h3, h4⟩, hs, hsR, hb⟩
  unfold NoWrap at hnw ⊢
  rw [BitVec.toNat_add]
  have := Nat.mod_le (c.prog.toNat + (8#64 : BitVec 64).toNat) (2 ^ 64)
  have : (8#64 : BitVec 64).toNat = 8 := rfl
  omega

/-- **The lists' hints.** -/
theorem hintsAt_of {ctrl : BitVec 64} {N : Nat} (h : HintMapAt (ProgIn c) c.m0.dmem c.prog hs ctrl N) :
    HintsAt c c.m0.dmem (p.decoded.compiled hs) (PlanJob.hintPtr c ctrl N) :=
  fun _ hj ↦ (PlanJob.hint_vec h hj).2.2.2.2

end program

section witness
variable [Kraken.Labels] {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr}
  {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {seg : Bool}

/-- **The witness's array and columns**, in blocks `wb` that are live, not the shared memory's, off what the call writes
and off the lanes' buffer. -/
theorem witSrc_of (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m) (hL : ColsLaw PR) :
    ∃ wb, (∀ b ∈ wb, b ∈ (view σ H fun _ ↦ False).live ∧ ∀ i < b.2,
        ∀ o ∈ onceWr m ++ onceBuf m, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)) ∧
      WitSrc wb m.dmem program.decoded.witness (witWe (onceCall V rt S σ H program m)) ∧
      WitOf (onceCall V rt S σ H program m) program.decoded.witness (witWe (onceCall V rt S σ H program m)) := by
  obtain ⟨-, wbl, hw, hwb⟩ := h.inputs
  set d' := Repr.restrict m.dmem wbl
  have hd' : ∀ b ∈ wbl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = m.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ Repr.restrict_of_mem hb hi (by
      have := (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.1
      omega)
  -- A byte that is there is one of the blocks', and the memory's.
  have key : ∀ q, (d'.get? q).isSome → InRegions wbl q ∧ (∃ b ∈ σ.live, InRange b.1 b.2 q) ∧
      m.dmem.get? q = d'.get? q := fun q hq ↦ by
    have he := Repr.restrict_eq hq
    obtain ⟨b, hb, j, hj, rfl⟩ := Repr.restrict_mem hq
    exact ⟨⟨b, hb, inRange_add hj⟩, ⟨b, (hwb b hb).1, inRange_add hj⟩, he.symm⟩
  have w : ∀ {a : BitVec 64} {n v : Nat}, WordAt d' a n v → WordAt m.dmem a n v := fun hv ↦
    hv.of_agree fun j hj ↦ (key _ (hv.1 j hj)).2.2
  have col : ∀ i (hi : i < program.decoded.witness.length), ∃ a : BitVec 64, a ≠ 0 ∧
      witWe (onceCall V rt S σ H program m) i = (a, program.decoded.witness[i].2.length) ∧
      ∀ j (hj : j < program.decoded.witness[i].2.length), NoWrap (a + BitVec.ofNat 64 (24 * j)) 24 ∧
        VecIn (InRegions wbl) m.dmem (a + BitVec.ofNat 64 (24 * j)) 24 (LanesAt m.dmem)
          program.decoded.witness[i].2[j] := fun i hi ↦ by
    obtain ⟨a, h0, h1, h2, h3⟩ := hL (elem_at (hw d' hd') hi)
    refine ⟨a, h0, ?_, fun j hj ↦ ?_⟩
    · have e1 := (w h1).2
      have e2 := (w h2).2
      show (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdx + BitVec.ofNat 64 (48 * i) + 32#64) 8),
        wordOf m.dmem (reg m .rdx + BitVec.ofNat 64 (48 * i) + 40#64) 8) = _
      rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · obtain ⟨v, ⟨w1, w2, w3, w4⟩, hq⟩ := h3 j hj
      -- The header's 24 bytes and each value's.
      have three : ∀ {b : BitVec 64} {u0 u1 u2 : Nat}, WordAt d' b 8 u0 → WordAt d' (b + 8#64) 8 u1 →
          WordAt d' (b + 16#64) 8 u2 → ∀ t < 24, (d'.get? (b + BitVec.ofNat 64 t)).isSome := fun u v w t ht ↦ by
        rcases (by omega : t < 8 ∨ (8 ≤ t ∧ t < 16) ∨ 16 ≤ t) with h | h | h
        · exact u.1 t h
        · have := v.1 (t - 8) (by omega)
          rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_add, show 8 + (t - 8) = t by omega] at this
        · have := w.1 (t - 16) (by omega)
          rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_add,
            show 16 + (t - 16) = t by omega] at this
      have hh := three w1 w2 w3
      have hbuf : ∀ t < 24 * program.decoded.witness[i].2[j].length, (d'.get? (v.ptr + BitVec.ofNat 64 t)).isSome :=
        fun t ht ↦ by
          obtain ⟨l0, l1, l2⟩ := hq (t / 24) (by omega)
          have := three l0 l1 l2 (t % 24) (Nat.mod_lt _ (by decide))
          rwa [off_add, Nat.div_add_mod] at this
      refine ⟨noWrap_of_live h.rt.2.2.1 fun t ht ↦ (key _ (hh t ht)).2.1, v, ⟨w w1, w w2, w w3, w4⟩,
        fun t ht ↦ (key _ (hh t ht)).1, noWrap_of_live h.rt.2.2.1 fun t ht ↦ (key _ (hbuf t ht)).2.1,
        fun t ht ↦ (key _ (hbuf t ht)).1, fun q hq' ↦ ?_⟩
      obtain ⟨l0, l1, l2⟩ := hq q hq'
      exact ⟨w l0, w l1, w l2⟩
  refine ⟨wbl, fun b hb ↦ ⟨mem_view.mpr ⟨(hwb b hb).1, (hwb b hb).2.1⟩, fun i hi o ho hx ↦
    ((hwb b hb).2.2 i hi).2 ⟨o, ho, hx⟩⟩, fun i hi j hj ↦ ?_, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨a, -, e, hc⟩ := col i hi
    rw [e]
    exact hc j hj
  · obtain ⟨a, h0, e, -⟩ := col i hi
    rw [e]
    exact h0
  · obtain ⟨a, -, e, -⟩ := col i hi
    rw [e]

#guard_axioms witSrc_of

end witness

#guard_axioms progSrc_of
#guard_axioms hintsAt_of

end

end ProverX64V3Clmul.Execute.ExecOnce
