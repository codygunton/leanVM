module

public import ProverX64V3Clmul.Execute.ExecOnce.Callees

/-!
# The run's streams' names, from `Plan::new`'s parts (x86-64)

Each stream of the run holds the name of the first hint that pops it, a `&str`
(`SegWalk.StreamNameIn`: `Stream::pop`'s failing paths format it). `Plan::new` takes it from the program's hints
(`HintNameAt`): its closure writes a task's names (`PartAt`), whose bytes are the hints' names' it
read (`PartNamesIn` of `HintNames`); then `Plan::new` copies a new name's 16 bytes into its
`Stream`. `streamNameIn_of_part` is that copy.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- **A stream's name copied from a part's entry `i`**: the stream at `a` in `d'` holds the two
words of the entry's `&str` in `d`, whose bytes are among `R` (`PartNamesIn`), the name shorter than
`2 ^ 63` bytes (`RawVec`'s `isize::MAX` bound of the hint's `String`). -/
theorem streamNameIn_of_part {R R' : BitVec 64 → Prop} {d d' : DataMem} {a slot : BitVec 64}
    {h : PartHdr} {part : List (String × Nat) × List Nat × Bool} (hp : PartAt d slot h part)
    (hn : PartNamesIn R d h part.1) {i : Nat} (hi : i < part.1.length)
    (hlt : part.1[i].1.utf8ByteSize < 2 ^ 63) (hR : ∀ p, R p → R' p)
    (hw : ∀ o ∈ [0, 8], ∀ v : Nat,
      WordAt d (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) 8 v →
      WordAt d' (a + BitVec.ofNat 64 o) 8 v) : SegWalk.StreamNameIn R' d' a := by
  obtain ⟨p, hq, hl, -, hnw⟩ := (hp.2.2.1 i hi).1
  obtain ⟨p', hq', hrd⟩ := hn i hi
  have e : p' = p := BitVec.eq_of_toNat_eq (hq'.2.symm.trans hq.2)
  rw [e] at hrd
  have e' : BitVec.ofNat 64 p.toNat = p := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h0 := hw 0 (by simp) p.toNat (by rw [BitVec.add_zero]; exact hq)
  rw [BitVec.add_zero] at h0
  refine ⟨p.toNat, _, h0, hw 8 (by simp) _ hl, hlt, ?_, fun j hj ↦ ?_⟩
  · rw [e']; exact hnw
  · rw [e']; exact hR _ (hrd j hj)

end

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.streamNameIn_of_part

end ProverX64V3Clmul.Execute.ExecOnce
