module

public import ProverAsm.Layout.X64.Build.S2End
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Model.Witness.Columns.Stages

/-!
# `split_stack`'s buffers after the pad tail (D2) (x86-64)

`padTail_bufMem`: from the buffers and the windows at D2's start (`BufMem` on `bufs0`, `PE`), the tail's words `0`,
the arrays of `Vec`s and
the windows kept, and the blocks still live and mapped, `splitStack` gives the model's buffers `b` with the same
windows, and they are in memory (`BufMem` on `b`): `PS`'s model part.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.PadTail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Columns
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords)
open LeanVM.Parameters

public section

/-! ## The model -/

/-- No slot of `bufs0` is written. -/
theorem get_bufs0 (qLen steps : Nat) (buf : Buf) (p : Nat) : (bufs0 qLen steps).get buf p = none := by
  cases buf <;> simp only [Bufs.get, bufs0, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  · split <;> rfl
  all_goals
    split
    · simp only [Option.getD_some, Array.getElem?_replicate]
      split <;> rfl
    · rfl

/-- **The tail's zeroing from unwritten buffers**: the written slots are the stack's from `placed` on, and hold `0`.
-/
theorem zeroTail_bufs0 (qLen steps placed : Nat) {buf : Buf} {p : Nat} {v : K}
    (h : (zeroTail (bufs0 qLen steps) placed).get buf p = some v) : buf = .stack ∧ placed ≤ p ∧ v = 0 := by
  have key : ∀ c : K, v = if buf = .stack ∧ placed ≤ p then 0 else c := fun c ↦
    ((zeroTail_stage (T := fun buf p ↦ if buf = .stack ∧ placed ≤ p then 0 else c) (bufs0 qLen steps) placed
      fun p h1 _ ↦ by simp [h1]).1.good fun buf p v h ↦ by rw [get_bufs0] at h; cases h) buf p v h
  by_cases hc : buf = .stack ∧ placed ≤ p
  · exact ⟨hc.1, hc.2, by simpa [hc] using key 0⟩
  · have h0 := key 0
    have h1 := key 1
    rw [ite_eq_right hc] at h0 h1
    exact absurd (h0.symm.trans h1) zero_ne_one

/-- A slot of a buffer, as the memory's relation reads it. -/
theorem getD_of_some {l : Array (Option K)} {j : Nat} {v : K} (h : l[j]? = some (some v)) : l.getD j none = some v := by
  rw [Array.getD_eq_getD_getElem?, h]; rfl

/-! ## The memory -/

section
variable [Kraken.Labels] {σ0 σ σ' : RtState} {m0 d d' : MachineData} {a : BuildArgs} {g : Nat → BitVec 64}
    {ba : BufAddrs} {wins : Array Win}
  {placed : Nat}

omit [Kraken.Labels] in
/-- A `Vec`'s words in memories that agree on them. -/
theorem vecAt_of_eq {d d' : DataMem} {x ptr : BitVec 64} {len : Nat} (h : VecAt d x ptr len)
    (he : ∀ i < 24, d'.get? (x + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) : VecAt d' x ptr len := by
  have hu : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt d (off x o) v → UsizeAt d' (off x o) v := fun ho hv ↦
    ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact he _ (by omega)
  obtain ⟨cap, h1, h2, h3, h4⟩ := h
  refine ⟨cap, ProverAsm.Bus.X64.UsizeAt.of_eq h1 fun i hi ↦ he i (by omega), hu (by decide) h2, hu (by decide) h3, h4⟩

omit [Kraken.Labels] in
/-- `vecAt_of_eq` with the capacity. -/
theorem vecX_of_eq {d d' : DataMem} {x ptr : BitVec 64} {len : Nat} (h : VecX d x ptr len)
    (he : ∀ i < 24, d'.get? (x + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) : VecX d' x ptr len :=
  ⟨vecAt_of_eq h.1 he, ProverAsm.Bus.X64.UsizeAt.of_eq h.2 fun i hi ↦ he i (by omega)⟩

/-- **The buffers after D2**, from those at its start: `n = ` ghost 183 words from ghost 182 are `0`, the arrays of
`Vec`s and the windows are kept, the blocks are live and mapped. -/
theorem padTail_bufMem (h : BufMem σ0 m0 a g ba (bufs0 (g 94).toNat (stepsOf a)) wins σ d)
    (hc : carve (g 94).toNat (placedOrder a.stackLayout.placements) (Array.replicate a.stackLayout.placements.length
    Win.empty) 0 =
      some (wins, placed))
    (hg : g 182 = g 95 + BitVec.ofNat 64 (8 * placed)) (hn : (g 183).toNat = (g 94).toNat - placed)
    (hlive : ∀ x ∈ blocksE g ba (bufs0 (g 94).toNat (stepsOf a)), 0 < x.2 → x ∈ σ'.live ∧ Mapped d'.dmem x.1 x.2)
    (hsame : ∀ x ∈ [(g 98, 864), (g 99, 648), (g 173, 16 * nCols)], ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hz : ∀ i < (g 183).toNat, WordAt d'.dmem (g 182 + BitVec.ofNat 64 (8 * i)) 8 0) :
    ∃ b, splitStack (bufs0 (g 94).toNat (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧ BufMem σ0 m0 a g ba b
        wins σ' d' := by
  let b0 := bufs0 (g 94).toNat (stepsOf a)
  have hq0 : b0.q.size = (g 94).toNat := Array.size_replicate
  have hst := (zeroTail_stage (T := fun _ _ ↦ 0) b0 placed fun _ _ _ ↦ rfl).1
  have hblk : blocksE g ba (zeroTail b0 placed) = blocksE g ba b0 := by
    have h1 : (zeroTail b0 placed).q.size = b0.q.size := hst.len .stack
    have h2 : ∀ w, ((zeroTail b0 placed).words.getD w #[]).size = (b0.words.getD w #[]).size := fun w ↦
        hst.len (.word w)
    have h3 : ∀ w, ((zeroTail b0 placed).inputs.getD w #[]).size = (b0.inputs.getD w #[]).size := fun w ↦
        hst.len (.input w)
    simp only [blocksE, BufAddrs.blocks, h1, h2, h3, hst.sizes.1, hst.sizes.2]
  refine ⟨zeroTail b0 placed, ?_, h.q, fun w hw ↦ ?_, fun v hv ↦ ?_, fun x hx h0 ↦ ?_, by rw [hblk]; exact h.apart,
      ⟨h.wins.1, fun c hcw ↦ ?_⟩,
    fun j v hj ↦ ?_, fun w j v hj ↦ ?_, fun w j v hj ↦ ?_⟩
  · unfold splitStack
    rw [show (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat from hq0, hc]
  · refine vecX_of_eq (h.words w hw) fun i hi ↦ ?_
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame (g 98, 864) (by simp) _ (by have : keccakOutputWords = 36 := by decide
                                            show 24 * w + i < 864; omega)
  · refine vecX_of_eq (h.inputs v hv) fun i hi ↦ ?_
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame (g 99, 648) (by simp) _ (by have : keccakInputWords = 27 := by decide
                                            show 24 * v + i < 648; omega)
  · rw [hblk] at hx
    obtain ⟨-, f2, -, f4, f5⟩ := h.fresh x hx h0
    exact ⟨(hlive x hx h0).1, f2, (hlive x hx h0).2, f4, f5⟩
  · have hcn : c < nCols := by rw [← h.wins.1]; exact hcw
    have hu : ∀ {o v : Nat}, o + 8 ≤ 16 → UsizeAt d.dmem (off (g 173) (16 * c + o)) v →
        UsizeAt d'.dmem (off (g 173) (16 * c + o)) v :=
      fun {o v} ho hv ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi ↦ by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hsame (g 173, 16 * nCols) (by simp) _ (by show 16 * c + o + i < 16 * nCols; omega)
    obtain ⟨w1, w2⟩ := h.wins.2 c hcw
    exact ⟨hu (by decide) w1, fun hl ↦ hu (o := 0) (by decide) (w2 hl)⟩
  · obtain ⟨-, hp, rfl⟩ := zeroTail_bufs0 _ _ _ (buf := .stack) (getD_of_some hj)
    have hjn : j < (g 94).toNat := by
      have := (Array.getElem?_eq_some_iff.1 hj).1
      have e : (zeroTail b0 placed).q.size = b0.q.size := hst.len .stack
      omega
    have hw := hz (j - placed) (by omega)
    have he : off ba.q (8 * j) = g 182 + BitVec.ofNat 64 (8 * (j - placed)) := by
      rw [h.q, hg, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * placed + 8 * (j - placed) = 8 * j by omega]
    have hx : (ba.q, 8 * b0.q.size) ∈ blocksE g ba b0 := by simp [blocksE, BufAddrs.blocks]
    have hnw := (h.fresh _ hx (by show 0 < 8 * b0.q.size; omega)).2.2.2.1
    refine ⟨?_, fun i hi ↦ ?_⟩
    · unfold NoWrap at hnw ⊢
      simp only [hq0] at hnw
      rw [off, toNat_add_ofNat _ _ (by omega)]
      simp only [List.length_singleton]
      omega
    · have hi8 : i < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
      rw [he, hw.byte hi8]
      interval_cases i <;> rfl
  · exact absurd (zeroTail_bufs0 _ _ _ (buf := .word w) (getD_of_some hj)).1 nofun
  · exact absurd (zeroTail_bufs0 _ _ _ (buf := .input w) (getD_of_some hj)).1 nofun

#guard_axioms padTail_bufMem

end

end

end ProverAsm.Layout.X64.Build.Jobs.PadTail
