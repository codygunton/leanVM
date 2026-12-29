module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaTab
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldModelPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MidPart

/-!
# `merge`'s deltas in `segments::run` (x86-64): what the scan has written

After the overlay's buckets with the keys `K` (`segments.rs:393-397`), each entry of `K` off `held`
has its `delta`, memory's count less the count the segment found: `deltaD`.

- `DeltaWr.start`: nothing written yet;
- `DeltaWr.write`, `DeltaWr.skip`: one more bucket, its `delta` written or its cell in `held`;
- `remap_mid`: with every key passed, the segment is the merged one with its links (`midSeg`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (SegOut Over memCell inRange)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegWalk

@[expose] public section

/-- The overlay's entries once the buckets with the keys `K` are passed. -/
def deltaD (m : Mem GPow) (held : Nat × Nat) (K : List Nat) (c : Nat) (o : Over) : Over :=
  if c ∈ K ∧ inRange held c = false then { o with delta := (memCell m c).count - o.init } else o

end

public section

variable {m : Mem GPow} {held : Nat × Nat} {K : List Nat} {d0 d d' : DataMem} {ctrl : BitVec 64}
  {t : ProverAsm.Model.Segments.RawTable Over}

theorem deltaD_cell (c : Nat) (o : Over) : (deltaD m held K c o).cell = o.cell := by
  unfold deltaD; split <;> rfl

theorem deltaD_init (c : Nat) (o : Over) : (deltaD m held K c o).init = o.init := by
  unfold deltaD; split <;> rfl

/-- One more key changes no other cell's entry. -/
theorem deltaD_cons {k c : Nat} (h : c ≠ k) (o : Over) :
    deltaD m held (k :: K) c o = deltaD m held K c o := by
  simp only [deltaD, List.mem_cons, h, false_or]

/-- A key in `held` changes nothing. -/
theorem deltaD_held {k : Nat} (h : inRange held k = true) :
    deltaD m held (k :: K) = deltaD m held K := by
  funext c o
  by_cases hc : c = k
  · subst hc
    simp only [deltaD, h, Bool.true_eq_false, and_false, ↓reduceIte]
  · exact deltaD_cons hc o

/-- **Nothing written yet.** -/
theorem DeltaWr.start {a : BitVec 64} {mp : Nat → Option Over} (hT : OverTableAt d a ctrl t mp) :
    DeltaWr d d ctrl t (deltaD m held []) where
  kept _ h := h
  same _ _ := rfl
  word i hi hf := by
    simp only [deltaD, List.not_mem_nil, false_and, ↓reduceIte]
    exact (hT.full i hi hf).2.2.2
  cell := deltaD_cell
  init := deltaD_init

/-- **A bucket in `held`**: nothing written. -/
theorem DeltaWr.skip (h : DeltaWr d0 d ctrl t (deltaD m held K)) {k : Nat}
    (hk : inRange held k = true) : DeltaWr d0 d ctrl t (deltaD m held (k :: K)) := by
  rw [deltaD_held hk]
  exact h

/-- **A bucket's `delta` written**: the full bucket `i`, its cell off `held`, no other full bucket
with its key. -/
theorem DeltaWr.write (h : DeltaWr d0 d ctrl t (deltaD m held K))
    (hnw : NoWrap (ovBase ctrl t.mask) (ovLen t.mask)) {i : Nat} (hi : i ≤ t.mask)
    (hf : (t.ctrl i).toNat < 0x80) (hh : inRange held (t.key i) = false)
    (huniq : ∀ i' ≤ t.mask, (t.ctrl i').toNat < 0x80 → t.key i' = t.key i → i' = i)
    (hk : Kept d d') (hs : ∀ q, ¬ InRange (bucketAt ctrl i + 44#64) 4 q → d'.get? q = d.get? q)
    (hw : WordAt d' (bucketAt ctrl i + 44#64) 4
      ((memCell m (t.key i)).count - (t.val i).init)) :
    DeltaWr d0 d' ctrl t (deltaD m held (t.key i :: K)) where
  kept q hq := hk q (h.kept q hq)
  same q hq := (hs q (hq i hi hf)).trans (h.same q hq)
  word i' hi' hf' := by
    by_cases e : i' = i
    · subst e
      simp only [deltaD, List.mem_cons_self, hh, and_self, ↓reduceIte]
      exact hw
    · rw [deltaD_cons fun hc ↦ e (huniq i' hi' hf' hc)]
      refine WordAt.of_agree (h.word i' hi' hf') fun x hx ↦ hs _ fun hq ↦ ?_
      have h1 : InRange (bucketAt ctrl i' + BitVec.ofNat 64 44) 4
          (bucketAt ctrl i' + BitVec.ofNat 64 44 + BitVec.ofNat 64 x) :=
        inRange_add_ofNat _ hx (by decide)
      have h2 : InRange (bucketAt ctrl i + BitVec.ofNat 64 44) 4
          (bucketAt ctrl i' + BitVec.ofNat 64 44 + BitVec.ofNat 64 x) := hq
      rw [bucket_off hi' 44] at h1 h2
      rw [bucket_off hi 44] at h2
      exact not_both_off hnw (by unfold ovLen; omega) (by unfold ovLen; omega) (by omega) h1 h2
  cell := deltaD_cell
  init := deltaD_init

/-- **Every key passed**: the segment merged, its links still its own. -/
theorem remap_mid {g : SegOut} {last : Bool}
    (hK : ∀ c, (g.2.1.overlay c).isSome → c ∈ K) :
    remapOver g.2.1 (deltaD m (heldOf g last) K) = midSeg m g last := by
  have h : (fun c ↦ (g.2.1.overlay c).map (deltaD m (heldOf g last) K c)) =
      (midSeg m g last).overlay := by
    funext c
    show _ = (g.2.1.overlay c).map fun o ↦ if inRange (heldOf g last) c then o else
      { o with delta := (memCell m c).count - o.init }
    cases ho : g.2.1.overlay c with
    | none => rfl
    | some o =>
      have hc := hK c (by rw [ho]; rfl)
      cases hr : inRange (heldOf g last) c <;> simp [deltaD, hc, hr]
  unfold remapOver
  rw [h]
  rfl

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
