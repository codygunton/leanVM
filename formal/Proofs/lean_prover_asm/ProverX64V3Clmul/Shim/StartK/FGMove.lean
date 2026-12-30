module

public import ProverX64V3Clmul.Shim.StartK.HintFrames

/-!
# A hint moved

`RHintAt.move`: a hint whose 40 bytes are copied from `e` in `d` to `e'` in `d'`, its blocks
(`rhintBlocks`) agreeing, is the same hint at `e'` (`push_mut` copies the hint `decode_hint` wrote
into the list's buffer).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Model.End.Repr ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At)

@[expose] public section

section
variable {d d' : DataMem}

/-- `n` bytes at `e'` in `d'` that are those at `e` in `d`. -/
def Moved (d d' : DataMem) (e e' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (e' + BitVec.ofNat 64 i) = d.get? (e + BitVec.ofNat 64 i)

theorem Moved.wordOf {e e' : BitVec 64} {n o w : Nat} (h : Moved d d' e e' n) (ho : o + w ≤ n) :
    ProverAsm.Runtime.wordOf d' (e' + BitVec.ofNat 64 o) w =
      ProverAsm.Runtime.wordOf d (e + BitVec.ofNat 64 o) w := by
  unfold ProverAsm.Runtime.wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [addr2, addr2, h _ (by omega)]

theorem Moved.mapped {e e' : BitVec 64} {n o m : Nat} (h : Moved d d' e e' n) (ho : o + m ≤ n)
    (hm : Mapped d (e + BitVec.ofNat 64 o) m) : Mapped d' (e' + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [addr2, h _ (by omega), ← addr2]
  exact hm i hi

theorem Moved.u32 {e e' : BitVec 64} {n o : Nat} (h : Moved d d' e e' n) (ho : o + 4 ≤ n) :
    u32At d' e' o = u32At d e o := h.wordOf ho

theorem Moved.u64 {e e' : BitVec 64} {n o : Nat} (h : Moved d d' e e' n) (ho : o + 8 ≤ n) :
    u64At d' e' o = u64At d e o := h.wordOf ho

theorem Moved.field {e e' : BitVec 64} {n k : Nat} (h : Moved d d' e e' n) (hk : 8 * k + 8 ≤ n) :
    fieldOf d' e' k = fieldOf d e k := h.wordOf hk

/-- **A `Vec` at `e + o` moved** to `e' + o`, its buffer agreeing. -/
theorem VecIn.move {α : Type} {e e' : BitVec 64} {n o size align : Nat}
    {elem elem' : BitVec 64 → α → Prop} {xs : List α} (h : VecIn d e o size align elem xs)
    (hh : Moved d d' e e' n) (hon : o + 24 ≤ n)
    (hag : u64At d e o ≠ 0 →
      AgreeAt d d' (BitVec.ofNat 64 (u64At d e (o + 8))) (size * u64At d e o))
    (helem : ∀ j (hj : j < xs.length), AgreeAt d d' (elemAddr (u64At d e (o + 8)) size j) size →
      elem (elemAddr (u64At d e (o + 8)) size j) xs[j] →
      elem' (elemAddr (u64At d e (o + 8)) size j) xs[j]) :
    VecIn d' e' o size align elem' xs := by
  obtain ⟨hm, hl, hb⟩ := h
  refine ⟨hh.mapped hon hm, by rw [hh.u64 (by omega)]; exact hl, ?_⟩
  rw [hh.u64 (by omega), hh.u64 (by omega)]
  exact VecBody.frame hb hag helem

theorem DestAt.move {e e' : BitVec 64} {n o : Nat} {x : LeanVM.Prover.Exec.BitsDest}
    (h : Moved d d' e e' n) (ho : o + 8 ≤ n) (hx : DestAt d e o x) : DestAt d' e' o x := by
  cases x <;> simp only [DestAt] at hx ⊢ <;> rw [h.u32 (by omega), h.u32 (by omega)] <;> exact hx

theorem OptAt.move {e e' : BitVec 64} {n o : Nat} {x : Option Nat} (h : Moved d d' e e' n)
    (ho : o + 8 ≤ n) (hx : OptAt d e o x) : OptAt d' e' o x := by
  cases x <;> simp only [OptAt] at hx ⊢
  · rw [h.u32 (by omega)]; exact hx
  · rw [h.u32 (by omega), h.u32 (by omega)]; exact hx

/-- **A hint's blocks, moved**: read from the same fields. -/
theorem rhintBlocks_move {e e' : BitVec 64} (h : Moved d d' e e' 40) :
    ProverAsm.Model.End.rhintBlocks d' e' = ProverAsm.Model.End.rhintBlocks d e := by
  rw [Drop.Hints.rhintBlocks_eq, Drop.Hints.rhintBlocks_eq]
  have e4 := h.wordOf (o := 0) (w := 4) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at e4
  rw [e4, h.field (k := 1) (by decide), h.field (k := 2) (by decide), h.field (k := 3) (by decide)]

/-- **An `isa::RHint` moved**: its 40 bytes copied from `e` in `d` to `e'` in `d'`, its blocks
agreeing. -/
theorem RHintAt.move {e e' : BitVec 64} {h : RHint} (hmv : Moved d d' e e' 40)
    (hbl : ∀ b ∈ ProverAsm.Model.End.rhintBlocks d e, AgreeAt d d' b.1 b.2)
    (hr : RHintAt d e h) : RHintAt d' e' h := by
  have e4 : ∀ o, o + 4 ≤ 40 → u32At d' e' o = u32At d e o := fun o ho ↦ hmv.u32 ho
  have e8 : ∀ o, o + 8 ≤ 40 → u64At d' e' o = u64At d e o := fun o ho ↦ hmv.u64 ho
  have hvec : ∀ {α : Type} {size : Nat} {elem elem' : BitVec 64 → α → Prop} {xs : List α},
      ProverAsm.Model.End.rhintBlocks d e = vecBlock size (fieldOf d e 2) (fieldOf d e 3) →
      (∀ j (hj : j < xs.length), AgreeAt d d' (elemAddr (u64At d e 24) size j) size →
        elem (elemAddr (u64At d e 24) size j) xs[j] →
        elem' (elemAddr (u64At d e 24) size j) xs[j]) →
      VecIn d e 16 size size elem xs → VecIn d' e' 16 size size elem' xs := by
    intro α size elem elem' xs hblk helem hv
    refine VecIn.move hv hmv (by omega) (fun h0 ↦ ?_) helem
    exact hbl (BitVec.ofNat 64 (fieldOf d e 3), size * fieldOf d e 2) (by
      rw [hblk]; simp [vecBlock, show fieldOf d e 2 ≠ 0 from h0])
  cases h with
  | allocArm ptr sel sizes =>
    obtain ⟨h0, h1, h2, hv⟩ := hr
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      hvec (rhintBlocks_alloc h0) (fun j _ hae hs ↦ (hae.u32 (by omega)).trans hs) hv⟩
  | witnessStack name base len =>
    obtain ⟨h0, h1, h2, hv⟩ := hr
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      hvec (rhintBlocks_name (.inl h0)) (fun j _ hae hs ↦ by rw [show elemAddr (u64At d e 24) 1 j =
        elemAddr (u64At d e 24) 1 j + BitVec.ofNat 64 0 by simp, hae 0 (by omega)]; simpa using hs) hv⟩
  | witnessHeap name ptr lo len =>
    obtain ⟨h0, h1, h2, h3, hv⟩ := hr
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3,
      hvec (rhintBlocks_name (.inr h0)) (fun j _ hae hs ↦ by rw [show elemAddr (u64At d e 24) 1 j =
        elemAddr (u64At d e 24) 1 j + BitVec.ofNat 64 0 by simp, hae 0 (by omega)]; simpa using hs) hv⟩
  | print cell =>
    obtain ⟨h0, h1, hm8, hle, hlt, hnz, hm⟩ := hr
    have htag : ProverAsm.Model.End.rhintBlocks d e = vecBlock 1 (fieldOf d e 1) (fieldOf d e 2) :=
      rhintBlocks_print h0
    refine ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, hmv.mapped (by omega) hm8,
      by rw [e8 24 (by omega), e8 8 (by omega)]; exact hle, by rw [e8 8 (by omega)]; exact hlt,
      by rw [e8 16 (by omega)]; exact hnz, ?_⟩
    rw [e8 16 (by omega), e8 24 (by omega)]
    by_cases hc : u64At d e 8 = 0
    · have : u64At d e 24 = 0 := by omega
      rw [this]; intro i hi; omega
    · have hb := hbl (BitVec.ofNat 64 (fieldOf d e 2), 1 * fieldOf d e 1) (by
        rw [htag]; simp [vecBlock, show fieldOf d e 1 ≠ 0 from hc])
      exact (hb.mono (show u64At d e 24 ≤ 1 * fieldOf d e 1 by
        rw [Nat.one_mul]; exact hle)).mapped hm
  | log2Ceil bits dst nbits floor =>
    obtain ⟨h0, h1, h2, h3, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, DestAt.move hmv (by omega) hd⟩
  | bitDecompose value bits nbits =>
    obtain ⟨h0, h1, h2, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      DestAt.move hmv (by omega) hd⟩
  | bitDecomposeExp value bits nbits =>
    obtain ⟨h0, h1, h2, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      DestAt.move hmv (by omega) hd⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    obtain ⟨h0, h1, h2, h3, h4, h5, hd, ho⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e4 20 (by omega)).trans h5,
      DestAt.move hmv (by omega) hd, OptAt.move hmv (by omega) ho⟩
  | windowsExp value dest pos start width count =>
    obtain ⟨h0, h1, h2, h3, h4, h5, hd⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e4 20 (by omega)).trans h5,
      DestAt.move hmv (by omega) hd⟩
  | allocFrames ptr size stop si tail =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
    exact ⟨(e4 0 (by omega)).trans h0, (e4 4 (by omega)).trans h1, (e4 8 (by omega)).trans h2,
      (e4 12 (by omega)).trans h3, (e4 16 (by omega)).trans h4, (e8 24 (by omega)).trans h5⟩
  | _ =>
    simp (disch := omega) only [RHintAt, e4] at hr ⊢
    exact hr

end

end

end ProverX64V3Clmul.Shim.StartK
