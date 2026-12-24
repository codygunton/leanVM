module

public import ProverX64V3Clmul.Execute.WalkMem.Top
public import ProverX64V3Clmul.Execute.WalkMem.Leaf

/-!
# Words in memory, and the plan's bytes across a step (x86-64)

- `WordAt.split`: a little-endian word of `p + q` bytes is its low `p` bytes' word and its high
  `q` bytes' word.
- `Step.reads_kept`: a step of the loop keeps every byte the plan reads (`c.K.reads`): none is
  the runtime's, a fixed region's, a block's, `TABLE`'s or the callees' stack's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- `wordOf` of `p + q` bytes: the low `p` bytes' word plus `256^p` times the high `q` bytes'. -/
theorem wordOf_add (d : DataMem) (a : BitVec 64) (p q : Nat) :
    wordOf d a (p + q) = wordOf d a p + 256 ^ p * wordOf d (a + BitVec.ofNat 64 p) q := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc, pow_add]
  ring

/-- **A word's low and high parts**: `p + q` bytes holding `v` hold `v % 256^p` in the first `p`
and `v / 256^p` in the next `q`. -/
theorem WordAt.split {d : DataMem} {a : BitVec 64} {p q v : Nat} (h : WordAt d a (p + q) v) :
    WordAt d a p (v % 256 ^ p) ∧ WordAt d (a + BitVec.ofNat 64 p) q (v / 256 ^ p) := by
  obtain ⟨hm, hv⟩ := h
  have hm1 : Mapped d a p := fun i hi ↦ hm i (by omega)
  have hm2 : Mapped d (a + BitVec.ofNat 64 p) q := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (p + i) (by omega)
  have hlo : wordOf d a p < 256 ^ p := lt_of_wordAt ⟨hm1, rfl⟩
  rw [wordOf_add] at hv
  subst hv
  refine ⟨⟨hm1, ?_⟩, ⟨hm2, ?_⟩⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]

variable [Host] {c : Ctx} {s s' : LS} {L : Nat} {m m' : MachineData} {eb : List Region}

/-- **A step keeps the plan's bytes**: none is the runtime's, in a fixed region or a block, in
`TABLE`'s memory after, or on the callees' stack, and each is data memory. -/
theorem Step.reads_kept {L' : Nat} (hst : Step c s s' eb m m') (h : On c s L m) (h' : On c s' L' m')
    {p : BitVec 64} (hp : c.K.reads p) : m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hno, hmap, -, hstk⟩ := h.held.readsOk p hp
  have hnr := h.held.reads p
  refine hst.frame.get_eq hno (fun hw ↦ ?_) (fun hb ↦ hnr (inRegions_mono
    (fun r hr ↦ List.mem_append_right _ hr) hb) hp) hmap
  rcases hw with hf | hT | hs
  · exact hnr (inRegions_mono (fun r hr ↦ List.mem_append_left _ hr) hf) hp
  · exact (h'.held.readsOk p hp).2.2.1 hT
  · exact hstk (inRange_mono (by omega) hs)

/-- **A word the plan holds, kept by a step.** -/
theorem Step.reads_word (h : On c s L m) (h' : On c s' L m') (hst : Step c s s' eb m m')
    {a : BitVec 64} {n v : Nat} (hr : ∀ i < n, c.K.reads (a + BitVec.ofNat 64 i))
    (hw : WordAt m.dmem a n v) : WordAt m'.dmem a n v :=
  hw.of_agree fun i hi ↦ hst.reads_kept h h' (hr i hi)

#guard_axioms WordAt.split
#guard_axioms Step.reads_kept

end

end ProverX64V3Clmul.Execute.WalkMem
