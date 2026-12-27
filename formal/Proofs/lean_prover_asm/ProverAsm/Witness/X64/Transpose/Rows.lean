module

public import ProverAsm.Witness.X64.Transpose.Stage

/-!
# A stage's map, checked in blocks of words

`MapOk ok f bs` tests the 4096 bits of 64 words. One kernel check of it keeps the kernel's caches
for all 4096 bits until its end: about 6 to 7 GB for a stage of the slice's transpose. One check of
a block of eight words (`MapBlock`) needs about 1 GB, and `mapOk_of_blocks` joins the eight blocks.
-/

namespace ProverAsm.Witness.X64.Transpose

@[expose] public section

/-- `MapOk`'s test on the words `zs` only. -/
def MapRows (ok : Nat → Nat → Bool) (f : Nat → Nat → Nat × Nat) (bs zs : List Nat) : Bool :=
  zs.all fun z ↦ (List.range 64).all fun c ↦ ok z c && f z c == permW bs z c

/-- `MapOk`'s test on the block `k` of eight words, `8 * k` to `8 * k + 7`. -/
def MapBlock (ok : Nat → Nat → Bool) (f : Nat → Nat → Nat × Nat) (bs : List Nat) (k : Nat) :
    Bool :=
  MapRows ok f bs (.range' (8 * k) 8)

end

public section

theorem mapRows_append {ok : Nat → Nat → Bool} {f : Nat → Nat → Nat × Nat} {bs : List Nat}
    (xs ys : List Nat) : MapRows ok f bs (xs ++ ys) = (MapRows ok f bs xs && MapRows ok f bs ys) :=
  List.all_append

/-- **`MapOk` from its eight blocks of eight words.** -/
theorem mapOk_of_blocks {ok : Nat → Nat → Bool} {f : Nat → Nat → Nat × Nat} {bs : List Nat}
    (h0 : MapBlock ok f bs 0 = true) (h1 : MapBlock ok f bs 1 = true)
    (h2 : MapBlock ok f bs 2 = true) (h3 : MapBlock ok f bs 3 = true)
    (h4 : MapBlock ok f bs 4 = true) (h5 : MapBlock ok f bs 5 = true)
    (h6 : MapBlock ok f bs 6 = true) (h7 : MapBlock ok f bs 7 = true) :
    MapOk ok f bs = true := by
  have e : List.range 64 = List.range' 0 8 ++ List.range' 8 8 ++ List.range' 16 8 ++
      List.range' 24 8 ++ List.range' 32 8 ++ List.range' 40 8 ++ List.range' 48 8 ++
      List.range' 56 8 := by decide
  show MapRows ok f bs (List.range 64) = true
  rw [e]
  simp only [mapRows_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

end

end ProverAsm.Witness.X64.Transpose
