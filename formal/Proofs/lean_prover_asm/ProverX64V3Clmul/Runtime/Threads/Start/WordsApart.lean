import ProverX64V3Clmul.Runtime.Threads.Start.Statement
import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Contract.Prove.ImageLists

/-!
# The words a worker's start stores, apart (threads, a thread's start)

`StartWordsApart`'s facts that are not assumed:

- `cells_of_imageLink`, `cells_of_setup`: its `cells` clause from `ImageLink.cellsApart`, the one fact the pool's
  setup has of the image's thread-local cells (at the dispatcher's block), moved to the worker's block: `InRange` is
  translation-invariant. `startTlsCells` lies in `setupImage.locals` (`startTlsCells_sub`).
- `rec_once_apart`, `count_words_apart`: the regions within one block are apart from their offsets: the record's
  handle word and its `Once` word 8 further; the handle's count at `tp` and its words at `tp + 16`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

/-- `InRange` moved by `t`. -/
theorem inRange_shift {a q : BitVec 64} {n : Nat} (t : BitVec 64) (h : InRange a n q) : InRange (a + t) n (q + t) := by
  unfold InRange at *
  rwa [show q + t - (a + t) = q - a by bv_omega]

/-- The cells of `startTlsCells` are thread-local cells of the setups' image. -/
theorem startTlsCells_sub : ∀ c ∈ startTlsCells, c ∈ setupImage.locals := by decide +kernel

/-- **`StartWordsApart.cells` from `ImageLink.cellsApart`**: the image's cells apart at one block `tb0` are apart at
every block `tb`, for the cells of `startTlsCells` that the image lists. -/
theorem cells_of_imageLink [Kraken.Labels] {I : Image} {tb0 : BitVec 64} (h : ImageLink I tb0)
    (hsub : ∀ c ∈ startTlsCells, c ∈ I.locals) (tb : BitVec 64) :
    ∀ a ∈ startTlsCells, ∀ b ∈ startTlsCells, a ≠ b →
      ∀ q, InRange (blockOf tb (addrOf a.1)) a.2 q → ¬ InRange (blockOf tb (addrOf b.1)) b.2 q := by
  intro a ha b hb hne q hq hq'
  have e : ∀ x : BitVec 64, blockOf tb x + (tb0 - tb) = tb0 + x := fun x ↦ by unfold blockOf; bv_omega
  have h1 := inRange_shift (tb0 - tb) hq
  have h2 := inRange_shift (tb0 - tb) hq'
  rw [e] at h1 h2
  exact h.cellsApart a (hsub a ha) b (hsub b hb) hne _ h1 h2

/-- **`StartWordsApart.cells` at the pool's setup**: from the setup's `ImageLink` of an image that lists what the
setups read (`setupImage.Sub I`). -/
theorem cells_of_setup [Kraken.Labels] {I : Image} {tb0 : BitVec 64} (hI : setupImage.Sub I) (h : ImageLink I tb0)
    (tb : BitVec 64) :
    ∀ a ∈ startTlsCells, ∀ b ∈ startTlsCells, a ≠ b →
      ∀ q, InRange (blockOf tb (addrOf a.1)) a.2 q → ¬ InRange (blockOf tb (addrOf b.1)) b.2 q :=
  cells_of_imageLink h (fun c hc ↦ hI.locals (startTlsCells_sub c hc)) tb

/-- **The record's handle word and its `Once` word are apart**, from their offsets. -/
theorem rec_once_apart {wp q : BitVec 64} {num : Nat}
    (h : InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q) : ¬ InRange (onceAddr wp num) 4 q := by
  unfold onceAddr InRange workerBytes workerOnce workerThread at *
  bv_omega

/-- **The handle's count and its words at `tp + 16` are apart**, from their offsets. -/
theorem count_words_apart {tp q : BitVec 64} (h : InRange tp 8 q) : ¬ InRange (tp + 16#64) 24 q := by
  unfold InRange at *
  bv_omega

end ProverAsm.Threads.Start
