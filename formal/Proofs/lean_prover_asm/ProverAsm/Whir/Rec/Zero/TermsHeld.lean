module

public import ProverAsm.Whir.Rec.Zero.States
import ProverAsm.Whir.Rec.Rounds.Back
import ProverAsm.Heavy

/-!
# The terms of the weight in held blocks

`VecH`: a `Vec` whose buffer the word after its capacity names and a held block holds. `TermsH`: what the jobs of the lift and the rings' tables read of the `Terms`. It holds at the entry, for the blocks that `termsBlocks`
lists (`termsH_entry`), and it follows the value's 136 bytes to another place while the blocks keep their bytes (`TermsH.move`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.StackOpen (Terms Pattern Ring)

@[expose] public section

/-- The address in the second word of the `Vec` at `a`. -/
def pw (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d (off a 8) 8)

/-- **A `Vec` whose buffer a held block holds.** -/
def VecH {α : Type} (own : List (BitVec 64 × Nat)) (d : DataMem) (a : BitVec 64) (size align : Nat) (elem : BitVec 64 → α → Prop) (xs : List α) : Prop :=
  VecOfAt d a (pw d a) size align elem xs ∧ Held own (pw d a) (size * xs.length)

/-- What is read of a `Pattern` at `q`: its claims and its table in planes. -/
def PatH (own : List (BitVec 64 × Nat)) (d : DataMem) (q : BitVec 64) (p : Pattern) : Prop :=
  VecH own d (off q 24) 8 8 (UsizeAt d) p.claims ∧ VecH own d (off q 48) 192 64 (fun _ _ ↦ True) (List.replicate (p.low.size / 8) ()) ∧ BytesAt d (pw d (off q 48)) (planar8 p.low)

/-- What is read of a `Ring` at `q`: its point, its window's start, its first term. -/
def RingH (own : List (BitVec 64 × Nat)) (d : DataMem) (q : BitVec 64) (r : Ring) : Prop :=
  VecH own d (off q 80) 24 8 (EAt d) r.point ∧ UsizeAt d (off q 104) r.xOffset ∧ UsizeAt d (off q 112) r.first

/-- **What is read of the `Terms` at `a`.** -/
structure TermsH (own : List (BitVec 64 × Nat)) (d : DataMem) (a : BitVec 64) (T : Terms) : Prop where
  gamma : VecH own d a 24 8 (EAt d) T.gamma.toList
  pats : VecH own d (off a 48) 120 8 (PatH own d) T.patterns
  rings : VecH own d (off a 72) 120 8 (RingH own d) T.rings
  lane : UsizeAt d (off a 120) T.laneVars
  low : UsizeAt d (off a 128) T.lowVars

end

public section

section
variable {α : Type} {own own' : List (BitVec 64 × Nat)} {d d' : DataMem} {a a' p : BitVec 64} {size align n : Nat} {elem elem' : BitVec 64 → α → Prop} {xs : List α}

theorem off_off (x : BitVec 64) (i j : Nat) : off (off x i) j = off x (i + j) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem vecOf_ptr (h : VecOfAt d a p size align elem xs) : p = pw d a := by
  rw [pw, usize_word h.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The buffer of a `Vec` is the block that its words name. -/
theorem vecOf_held (h : VecOfAt d a p size align elem xs) : Held (blkAt d a size) p (size * xs.length) := by
  obtain ⟨⟨cap, h1, h2, -⟩, -⟩ := id h
  by_cases h0 : cap = 0
  · left
    rw [show xs.length = 0 by omega, Nat.mul_zero]
  · refine .inr ⟨(p, size * cap), ?_, rfl, ?_⟩
    · unfold blkAt
      rw [usize_word h1, ite_eq_right h0, vecOf_ptr h]
      exact List.mem_singleton_self _
    · exact Nat.mul_le_mul_left _ h2

theorem vecH_of (h : ∃ p, VecOfAt d a p size align elem xs) (hb : ∀ b ∈ blkAt d a size, b ∈ own) (he : ∀ i (hi : i < xs.length), elem (off (pw d a) (size * i)) xs[i] → elem' (off (pw d a) (size * i)) xs[i]) :
    VecH own d a size align elem' xs := by
  obtain ⟨p, h⟩ := h
  obtain rfl := vecOf_ptr h
  have hh := vecOf_held h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, fun i hi ↦ he i hi (h7 i hi)⟩, hh.mono fun b hx _ _ ↦ hb b hx⟩

/-- **A `Vec` moves with its three words** while its buffer keeps its bytes. -/
theorem VecH.move (h : VecH own d a size align elem xs) (hs : OwnSame own d d') (hm : Moves d d' a a' 24) (he : ∀ i (_ : i < xs.length), Eqs d d' (off (pw d a) (size * i)) size → elem (off (pw d a) (size * i)) xs[i] → elem' (off (pw d a) (size * i)) xs[i]) :
    VecH own d' a' size align elem' xs ∧ pw d' a' = pw d a := by
  obtain ⟨⟨⟨cap, h1, h1', h1''⟩, h2, h3, h4, h5, h6, h7⟩, hh⟩ := h
  have e : pw d' a' = pw d a := by unfold pw; rw [(hm.sub (o := 8) (k := 8) (by decide)).word]
  refine ⟨⟨⟨⟨cap, (hm.mono (by decide)).usize h1, h1', h1''⟩, ?_, hm.usizeOff (by decide) h3, by rw [e]; exact h4, by rw [e]; exact h5, by rw [e]; exact h6, fun i hi ↦ ?_⟩, by rw [e]; exact hh⟩, e⟩
  · rw [e]; exact hm.usizeOff (by decide) h2
  · rw [e]
    refine he i hi ?_ (h7 i hi)
    have h8 : size * (i + 1) ≤ size * xs.length := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at h8
    exact (Eqs.ofOwn hs hh).sub h8

theorem VecH.mono (h : VecH own d a size align elem xs) (hs : ∀ b ∈ own, b ∈ own') : VecH own' d a size align elem xs := ⟨h.1, h.2.mono fun b hb _ _ ↦ hs b hb⟩

/-- A list of numbers in a held block. -/
theorem VecH.move_usizes {xs : List Nat} (h : VecH own d a 8 align (UsizeAt d) xs) (hs : OwnSame own d d') (hm : Moves d d' a a' 24) : VecH own d' a' 8 align (UsizeAt d') xs := (h.move hs hm fun _ _ he hx ↦ he.usize hx).1

theorem VecH.move_es {xs : List E} (h : VecH own d a 24 align (EAt d) xs) (hs : OwnSame own d d') (hm : Moves d d' a a' 24) : VecH own d' a' 24 align (EAt d') xs :=
  (h.move hs hm fun _ _ he hx ↦ he.bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) hx).1

theorem eqs_moves (h : Eqs d d' p n) : Moves d d' p p n := h

theorem PatH.keep {q : BitVec 64} {x : Pattern} (h : PatH own d q x) (hs : OwnSame own d d') (he : Eqs d d' q 120) : PatH own d' q x := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm := eqs_moves he
  obtain ⟨g2, e2⟩ := h2.move (elem' := fun _ _ ↦ True) hs (hm.sub (o := 48) (k := 24) (by decide)) fun _ _ _ _ ↦ trivial
  refine ⟨h1.move_usizes hs (hm.sub (o := 24) (k := 24) (by decide)), g2, ?_⟩
  rw [e2]
  refine (Eqs.ofOwn hs h2.2).bytes ?_ h3
  rw [List.length_replicate]
  exact Nat.le_of_eq (length_planar8 _)
where
  length_planar8 (t : Array E) : (planar8 t).length = 192 * (t.size / 8) := by
    have hK : ∀ y : K, y.toBytes.length = 8 := K_length
    unfold planar8
    have h4 : ∀ (g h k : Nat), ((List.range 4).flatMap fun i ↦ (limbOf (t.getD (8 * g + 4 * h + i) 0) k).toBytes).length = 32 := fun g h k ↦ by
      rw [length_flatMap (n := 8) fun i ↦ hK _, List.length_range]
    have h3 : ∀ g h : Nat, ((List.range 3).flatMap fun k ↦ (List.range 4).flatMap fun i ↦ (limbOf (t.getD (8 * g + 4 * h + i) 0) k).toBytes).length = 96 := fun g h ↦ by
      rw [length_flatMap (n := 32) fun k ↦ h4 g h k, List.length_range]
    rw [length_flatMap (n := 192) fun g ↦ by rw [length_flatMap (n := 96) fun h ↦ h3 g h, List.length_range], List.length_range]

theorem RingH.keep {q : BitVec 64} {x : Ring} (h : RingH own d q x) (hs : OwnSame own d d') (he : Eqs d d' q 120) : RingH own d' q x :=
  ⟨h.1.move_es hs ((eqs_moves he).sub (o := 80) (k := 24) (by decide)), (eqs_moves he).usizeOff (by decide) h.2.1, (eqs_moves he).usizeOff (by decide) h.2.2⟩

/-- **The terms follow their 136 bytes**, while the held blocks keep their bytes. -/
theorem TermsH.move {T : Terms} (h : TermsH own d a T) (hs : OwnSame own d d') (hm : Moves d d' a a' 136) : TermsH own d' a' T where
  gamma := h.gamma.move_es hs (hm.mono (by decide))
  pats := (h.pats.move hs (hm.sub (o := 48) (k := 24) (by decide)) fun _ _ he hx ↦ hx.keep hs he).1
  rings := (h.rings.move hs (hm.sub (o := 72) (k := 24) (by decide)) fun _ _ he hx ↦ hx.keep hs he).1
  lane := hm.usizeOff (by decide) h.lane
  low := hm.usizeOff (by decide) h.low

theorem TermsH.mono {T : Terms} (h : TermsH own d a T) (hs : ∀ b ∈ own, b ∈ own') : TermsH own' d a T where
  gamma := h.gamma.mono hs
  pats := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hh⟩ := h.pats
    exact ⟨⟨h1, h2, h3, h4, h5, h6, fun i hi ↦ ⟨(h7 i hi).1.mono hs, (h7 i hi).2.1.mono hs, (h7 i hi).2.2⟩⟩, hh.mono fun b hb _ _ ↦ hs b hb⟩
  rings := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hh⟩ := h.rings
    exact ⟨⟨h1, h2, h3, h4, h5, h6, fun i hi ↦ ⟨(h7 i hi).1.mono hs, (h7 i hi).2⟩⟩, hh.mono fun b hb _ _ ↦ hs b hb⟩
  lane := h.lane
  low := h.low

theorem mem_each {f : BitVec 64 → List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} {i m : Nat} (hl : wordOf d (off a 16) 8 = m) (hi : i < m) (h : b ∈ f (off (pw d a) (size * i))) : b ∈ eachBlocks d a size f :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by rw [hl]; exact hi), h⟩

theorem mem_terms {b : BitVec 64 × Nat} (h : b ∈ blkAt d a 24 ∨ b ∈ eachBlocks d (off a 48) 120 (patternBlocks d) ∨ b ∈ blkAt d (off a 48) 120 ∨ b ∈ eachBlocks d (off a 72) 120 (ringBlocks d) ∨ b ∈ blkAt d (off a 72) 120) :
    b ∈ termsBlocks d a := by
  simp only [termsBlocks, List.mem_append]
  rcases h with h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)

theorem patH_entry {q : BitVec 64} {x : Pattern} (h : PatternAt d q x) (hm : ∀ b ∈ patternBlocks d q, b ∈ own) : PatH own d q x := by
  obtain ⟨-, c2, ⟨p, c3, c3'⟩, -⟩ := h
  have e := vecOf_ptr c3
  rw [e] at c3'
  refine ⟨vecH_of c2 (fun b hb ↦ hm b ?_) fun _ _ h ↦ h, vecH_of ⟨p, c3⟩ (fun b hb ↦ hm b ?_) fun _ _ h ↦ h, c3'⟩
  · simp only [patternBlocks, List.mem_append]
    exact .inl (.inl (.inl (.inr hb)))
  · simp only [patternBlocks, List.mem_append]
    exact .inl (.inl (.inr hb))

theorem ringH_entry {q : BitVec 64} {x : Ring} (h : RingAt d q x) (hm : ∀ b ∈ ringBlocks d q, b ∈ own) : RingH own d q x := by
  obtain ⟨-, -, c3, c4, c5⟩ := h
  exact ⟨vecH_of c3 (fun b hb ↦ hm b (List.mem_append_right _ hb)) fun _ _ h ↦ h, c4, c5⟩

/-- **At the entry**: the blocks are those of `termsBlocks`. -/
theorem termsH_entry {T : Terms} (h : TermsAt d a T) : TermsH (termsBlocks d a) d a T := by
  obtain ⟨h1, -, ⟨p3, h3⟩, ⟨p4, h4⟩, -, h6, h7⟩ := h
  have l3 : wordOf d (off (off a 48) 16) 8 = T.patterns.length := usize_word h3.2.2.1
  have l4 : wordOf d (off (off a 72) 16) 8 = T.rings.length := usize_word h4.2.2.1
  exact ⟨vecH_of h1 (fun b hb ↦ mem_terms (.inl hb)) fun _ _ h ↦ h,
    vecH_of ⟨p3, h3⟩ (fun b hb ↦ mem_terms (.inr (.inr (.inl hb)))) fun i hi hx ↦ patH_entry hx fun b hb ↦ mem_terms (.inr (.inl (mem_each l3 hi hb))),
    vecH_of ⟨p4, h4⟩ (fun b hb ↦ mem_terms (.inr (.inr (.inr (.inr hb))))) fun i hi hx ↦ ringH_entry hx fun b hb ↦ mem_terms (.inr (.inr (.inr (.inl (mem_each l4 hi hb))))), h6, h7⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {X : List (BitVec 64 × Nat)} {ps : ProverAsm.Model.Transcript.ProverState}

/-- **The terms at a cut of level `0`**, at their place `tp`. -/
theorem terms_now (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (h : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp X ps m) {tp : BitVec 64} (hm : Moves m0.dmem m.dmem (off a.basis 24) tp 136) :
    TermsH (stayBlocks a m0.dmem) m.dmem tp a.B.terms := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := hE.pre
  have hs := h.same
  have hsub : ∀ b ∈ termsBlocks m0.dmem (off a.basis 24), b ∈ stayBlocks a m0.dmem := fun b hb ↦ List.mem_append_right _ hb
  exact ((termsH_entry hb.2).move (hs.sub hsub) hm).mono hsub

end

#guard_axioms termsH_entry
#guard_axioms terms_now

end

end ProverAsm.Whir.Rec.Zero
