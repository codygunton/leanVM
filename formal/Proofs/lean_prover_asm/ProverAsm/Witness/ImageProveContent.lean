module

public import ProverAsm.Witness.ImageProveFits
public import ProverAsm.Witness.ImageSplit
import ProverAsm.Heavy
public meta import ProverAsm.Contract.Prove.ImageListsAll
public meta import ProverAsm.Witness.ImageContent
public meta import ProverAsm.Witness.ImageProveFits
public meta import ProverAsm.Witness.ImageSplit

/-!
# The combined witness, part 2: Prove's lists agree

`prove_consistent`: all bytes, relocated words, jump tables and `Once` words that `proveImageAll` lists agree where they
name the same object. So a memory with all of them exists, and `prove_fileAt` gives `FileAt proveImageAll` in it.

`FROBENIUS` is taken out of the kernel's check: each table of its label is `frobeniusTables`' own, so its pieces are the
same piece. Of the others, the check compares only pieces whose label comes twice (`splitAll`). So it evaluates no byte
of a table that one list names, and no table is compared with itself. The names of functions that the words hold are
compared as literals (`prove_words`).

`prove_covered`: the lists that `image-gen.py` writes from the assembly (`runAllObjects`, `proveAllObjects`) name each
object
that the other lists name, but for `FROBENIUS` and two jump tables. So, with `prove_consistent`, the bytes, words and
jump targets of the other lists are those of the assembly.
-/

namespace ProverAsm.Witness.ImageWindows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open NativeRustc.ElfWitness (labelKey labelKey_inj)
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The number of `FROBENIUS`'s label. -/
def frobKey : Nat := labelKey Commit.X64.frobeniusLabel

/-- Each table of `ts` is `FROBENIUS`'s own or has another label. -/
def FrobOnly (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, t ∈ Commit.X64.frobeniusTables ∨ labelKey t.1 ≠ frobKey

theorem FrobOnly.append {ts ts' : List (Label × List UInt8)} (h : FrobOnly ts) (h' : FrobOnly ts') :
    FrobOnly (ts ++ ts') := fun t ht => (List.mem_append.mp ht).elim (h t) (h' t)

theorem FrobOnly.of_keys {ts : List (Label × List UInt8)} (h : ∀ t ∈ ts, labelKey t.1 ≠ frobKey) : FrobOnly ts :=
  fun t ht => .inr (h t ht)

theorem frob_self : FrobOnly Commit.X64.frobeniusTables := fun _ ht => .inl ht

theorem frob_start : FrobOnly startImage.tables := .of_keys (by decide +kernel)

theorem frob_run : FrobOnly runImageAll.tables := by
  refine ((frob_self.append ?_).append ?_).append ?_ <;> exact .of_keys (by decide +kernel)

theorem frob_fill : FrobOnly Build.X64.tableFillTables := by
  refine FrobOnly.append (FrobOnly.append ?_ frob_self) ?_ <;> exact .of_keys (by decide +kernel)

theorem frob_standard : FrobOnly Commit.X64.standardTables :=
  FrobOnly.append (.of_keys (by decide +kernel)) frob_self

theorem frob_table : FrobOnly Bus.tableRodata := FrobOnly.append (.of_keys (by decide +kernel)) frob_self

theorem frob_callee : FrobOnly Whir.X64.calleeTables := FrobOnly.append (.of_keys (by decide +kernel)) frob_self

theorem frob_only : FrobOnly proveOnlyAll.tables := by
  unfold proveOnlyAll
  iterate 23 refine FrobOnly.append ?_ ?_
  all_goals first
    | exact frob_fill
    | exact frob_standard
    | exact frob_table
    | exact frob_callee
    | exact .of_keys (by decide +kernel)

theorem frob_prove : FrobOnly proveImageAll.tables :=
  ((frob_start.append fun _ h => absurd h List.not_mem_nil).append frob_run).append frob_only

/-- The other pieces are of other labels. -/
theorem frob_others : ∀ p ∈ proveImageAll.parts.map (·.1) ++ (proveImageAll.slots.map (·.1) ++
    (proveImageAll.jumps.map (·.1) ++
    proveImageAll.onces.map (·.1))), labelKey p ≠ frobKey := by heavy_decide

/-- `FROBENIUS`'s piece. -/
def frobPiece : Piece := ⟨Commit.X64.frobeniusLabel, 0, .bytes Commit.X64.frobeniusBytes⟩

/-- A piece of Prove's image is `FROBENIUS`'s, or of another label. -/
theorem frob_piece {p : Piece} (hp : p ∈ pieces proveImageAll) : p = frobPiece ∨ labelKey p.label ≠ frobKey := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    rcases frob_prove t ht with h | h
    · obtain rfl := List.mem_singleton.mp h
      exact .inl rfl
    · exact .inr h
  · refine .inr ?_
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact frob_others _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact frob_others _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact frob_others _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact frob_others _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))

/-- The pieces that the kernel compares. -/
def otherPieces : List Piece := (pieces proveImageAll).filter fun p ↦ labelKey p.label != frobKey

/-- Each word is the first one at its place. -/
theorem prove_words : proveImageAll.slots.map (repWord proveImageAll.slots) = proveImageAll.slots := by kernel_rfl

/-- **The kernel's check**: two pieces of one label have the same bytes where they overlap, or are words at one place. -/
theorem others_split : splitAll 8 otherPieces = true := by decide +kernel

/-- **All that Prove's image lists agrees.** -/
theorem prove_consistent [Kraken.Labels] : Consistent (pieces proveImageAll) := by
  intro p hp q hq
  have ho : ∀ {r : Piece}, r ∈ pieces proveImageAll → labelKey r.label ≠ frobKey → r ∈ otherPieces := fun hr h =>
    List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr h⟩
  rcases frob_piece hp with rfl | h1
  · rcases frob_piece hq with rfl | h2
    · exact Agrees.refl _
    · exact agrees_of_key fun h => h2 h.symm
  · rcases frob_piece hq with rfl | h2
    · exact agrees_of_key h1
    · exact consistent_of_split ((words_one prove_words).filter _) others_split p (ho hp h1) q (ho hq h2)

/-- **`FileAt` for Prove's whole image**, in a memory with its pieces, under labels at `idxAddr proveLabels` and jump
targets below `2 ^ 31`. -/
theorem prove_fileAt [Kraken.Labels] {d : DataMem} (hd : Holds proveLabels (pieces proveImageAll) d)
    (haddr : ∀ l ∈ proveLabels, addrOf l = BitVec.ofNat 64 (idxAddr proveLabels l))
    (hnear : ∀ j ∈ proveImageAll.jumps, ∀ l ∈ j.2, (addrOf l).toNat < 2 ^ 31) : FileAt proveImageAll d :=
  fileAt hd prove_consistent prove_fits (fun _ h => h) (by decide +kernel) haddr hnear

/-- Each `Once` word that Prove's image lists is `3` in that memory. -/
theorem prove_onceAt [Kraken.Labels] {d : DataMem} (hd : Holds proveLabels (pieces proveImageAll) d)
    (haddr : ∀ l ∈ proveLabels, addrOf l = BitVec.ofNat 64 (idxAddr proveLabels l)) :
    ∀ o ∈ proveImageAll.onces, ProverAsm.Runtime.WordAt d (addrOf o.1 + BitVec.ofNat 64 o.2) 4 3 := by
  have hin : ∀ o ∈ proveImageAll.onces, o.1 ∈ proveImageAll.statics.map (·.1) ∧ o.2 + 4 ≤ 0x4000 := by decide +kernel
  exact onceAt hd prove_consistent (fun o ho => ⟨List.mem_append_left _ (List.mem_append_right _ (hin o ho).1),
    (hin o ho).2⟩) haddr

/-- The numbers of the labels that `image-gen.py` writes, with those of the three objects that it leaves out, and of the
tables of functions that `ImageObjects.lean` lists (`runSlots`, `proveSlots`). `image-gen.py` leaves out 30 words of
these, since only panics name their objects. -/
def writtenKeys : List Nat :=
  ([Commit.X64.frobeniusLabel, ".LJTI1108_0", ".LJTI977_0"] ++
  (runAllObjects.tables ++ proveAllObjects.tables).map (·.1) ++
    (runAllObjects.slots ++ proveAllObjects.slots ++ (runSlots ++ proveSlots)).map (·.1) ++
    (runAllObjects.jumps ++ proveAllObjects.jumps).map (·.1)).map labelKey

/-- Whether each piece's label has its number in `writtenKeys`. The numbers are computed once. -/
def coveredBy (P : List Piece) (ks : List Nat) : Bool := P.all fun p ↦ ks.any (Nat.beq (labelKey p.label))

/-- The kernel's check of `prove_covered`, on numbers only. -/
theorem covered_split : coverSplit 8 (((pieces proveImageAll).map fun p ↦ labelKey p.label).filter fun k ↦
    !(proveImageAll.onces.map fun o ↦ labelKey o.1).any (Nat.beq k)) writtenKeys = true := by heavy_decide

/-- **The lists written from the assembly name each read-only object of the image**, but for the three. -/
theorem prove_covered : coveredBy ((pieces proveImageAll).filter fun p ↦
    !(proveImageAll.onces.map (·.1)).contains p.label) writtenKeys = true := by
  refine List.all_eq_true.mpr fun p hp ↦ ?_
  obtain ⟨hp, ho⟩ := List.mem_filter.mp hp
  refine List.any_eq_true.mpr ⟨_, coverSplit_sound covered_split (labelKey p.label) (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩), Nat.beq_refl _⟩
  cases hc : (proveImageAll.onces.map fun o ↦ labelKey o.1).any (Nat.beq (labelKey p.label)) with
  | false => rfl
  | true =>
    obtain ⟨k, hk, e⟩ := List.any_eq_true.mp hc
    obtain ⟨o, h1, rfl⟩ := List.mem_map.mp hk
    have hm : p.label ∈ proveImageAll.onces.map (·.1) := labelKey_inj (Nat.eq_of_beq_eq_true e) ▸ List.mem_map.mpr ⟨o, h1, rfl⟩
    rw [List.contains_iff_mem.mpr hm] at ho
    cases ho

end

#guard_axioms prove_consistent
#guard_axioms prove_covered
#guard_axioms prove_fileAt
#guard_axioms prove_onceAt

end ProverAsm.Witness.ImageWindows
