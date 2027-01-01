module

public import ProverX64V3Clmul.Runtime.RealRun.State

/-!
# The bytes that the kernel writes between two stops

Each thread has an `rseq` block that glibc registers with the kernel. When the kernel moves the thread to another processor it writes the processor's number and the like into it: no code of the process
wrote them. A premise that no other byte changed since an earlier stop is about the memory that code writes. So a check of one compares `s1` with `s.keepRseq s1` in place of `s`:

- `Stop.keepRseq s s1`: the stop `s` with the bytes of the threads' `rseq` blocks as at `s1`. It is the one place where a check leaves out the kernel's writes.
- `byteAt_keepRseq`: each byte outside the blocks is the record's.

What a check shows then holds of `s.keepRseq s1`, not of the recorded `s`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64

@[expose] public section

/-- An `rseq` block is at `fs_base - 352` (glibc's `__rseq_offset` in the recorded runs). -/
def rseqBelow : Nat := 352

/-- The bytes of the block that the kernel writes (glibc's `__rseq_size`). -/
def rseqBytes : Nat := 28

/-- The bytes at `a` look like an `rseq` block outside a critical section: the processor's number twice, less than `2 ^ 16`, and a null `rseq_cs`. -/
def rseqAtB (s : Stop) (a : Nat) : Bool :=
  let b := fun i ↦ byteAt s.dataRegions (a + i)
  (List.range 4).all (fun i ↦ (b i).isSome && b i == b (4 + i)) && (List.range 8).all (fun i ↦ b (8 + i) == some 0) &&
    b 2 == some 0 && b 3 == some 0

/-- The `rseq` blocks of the threads that both stops have. -/
def rseqBlocks (s1 s : Stop) : List Nat :=
  ((s.threads.filter fun t ↦ s1.threads.any fun t1 ↦ t1.tid == t.tid && t1.fsBase == t.fsBase).map fun t ↦ t.fsBase - rseqBelow).filter
    fun a ↦ rseqAtB s1 a && rseqAtB s a

/-- The address `p` is in one of the blocks. -/
def inRseq (bs : List Nat) (p : Nat) : Bool := bs.any fun a ↦ decide (a ≤ p) && decide (p < a + rseqBytes)

/-- The region `g`, its bytes in the blocks as in `rs`. -/
def Region.keep (rs : List Region) (bs : List Nat) (g : Region) : Region :=
  if bs.any (fun a ↦ decide (g.base < a + rseqBytes) && decide (a < g.base + g.size)) then
    { base := g.base, size := g.size, perms := g.perms, name := g.name
      get := fun i ↦ if inRseq bs (g.base + i) then (byteAt rs (g.base + i)).getD (g.get i) else g.get i }
  else g

/-- **The stop `s` with the bytes of the threads' `rseq` blocks as at the earlier stop `s1`.** -/
def Stop.keepRseq (s s1 : Stop) : Stop :=
  let rs := s1.dataRegions
  let bs := rseqBlocks s1 s
  { s with regions := s.regions.map (Region.keep rs bs) }

/-- The reason of `Stop.offRseq`. -/
def maskedRseq : String := "holds of the masked state: the threads' rseq bytes as before, which the kernel has changed; the recorded state fails"

/-- The answer of `f` on the recorded stop `s`. If it is no only for the kernel's writes since `s1`, the premise is false of the recorded state and the code is not the cause: `not checked`. -/
def Stop.offRseq (s s1 : Stop) (f : Stop → Verdict × String) : Verdict × String :=
  match f s with
  | (.fails v, g) => match f (s.keepRseq s1) with
    | (.holds, g') => (.notChecked maskedRseq, g')
    | (.notChecked w, g') => if w == maskedRseq then (.notChecked w, g') else (.fails v, g)   -- `f` masks a second stop
    | (.fails v', g') => (.fails v', g')
    | _ => (.fails v, g)
  | r => r

end

public section

theorem Region.keep_same (rs : List Region) (bs : List Nat) (g : Region) :
    (g.keep rs bs).base = g.base ∧ (g.keep rs bs).size = g.size ∧ (g.keep rs bs).perms = g.perms ∧
      ∀ i, inRseq bs (g.base + i) = false → (g.keep rs bs).get i = g.get i := by
  unfold Region.keep
  split
  · exact ⟨rfl, rfl, rfl, fun i h ↦ by simp [h]⟩
  · exact ⟨rfl, rfl, rfl, fun _ _ ↦ rfl⟩

/-- **Outside the blocks** the bytes are the record's. -/
theorem byteAt_keepRseq (s s1 : Stop) {p : Nat} (hp : inRseq (rseqBlocks s1 s) p = false) :
    byteAt (s.keepRseq s1).dataRegions p = byteAt s.dataRegions p := by
  simp only [Stop.dataRegions, Stop.keepRseq]
  generalize s1.regions.filter _ = rs
  generalize rseqBlocks s1 s = bs at hp
  induction s.regions with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hb, hs, hq, hg⟩ := g.keep_same rs bs
    simp only [List.map_cons, List.filter_cons, hq]
    split
    · simp only [byteAt, Region.has, Region.byte, hb, hs, ih]
      by_cases h : g.base ≤ p
      · rw [hg _ (by rw [Nat.add_sub_cancel' h]; exact hp)]
        by_cases h' : p < g.base + g.size <;> simp [h, h']
      · simp [h]
    · exact ih

end

end ProverX64V3Clmul.Runtime.RealRun
