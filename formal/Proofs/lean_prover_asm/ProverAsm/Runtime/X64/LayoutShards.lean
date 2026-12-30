module

public import ProverAsm.Runtime.X64.StructFast
public import ProverAsm.Runtime.X64.LinkedFast
import ProverAsm.Heavy

/-!
# A layout's checks from parts

A certificate of a layout is a list of parts, each one evaluation of `shardOk` on some sections, with the numbers where it
starts and ends. `Part.append` joins two. `structural_of_parts` and `linked_of_parts` give `structuralOkExt` and
`linkedOk`, and `proverLayoutOk_of_parts` the end statement's check on the layout. `layOf` and `specOf` make the layout and
the specification from one list of functions and one of tables, so that no `zip` stays.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-- A function: its label and code, its address, and the sizes of its instructions. -/
abbrev FnAt := (String × Program) × Nat × List Nat

/-- A table and its address. -/
abbrev TabAt := (Label × List UInt8) × Nat

def fnSec (f : FnAt) : FlatSec Instr ConstExpr := x64CodeFlatSec f.2.1 f.1.2 f.2.2

def tabSec (t : TabAt) : FlatSec Instr ConstExpr := x64RodataFlatSec t.1.1 t.1.2 t.2

def specOf (fs : List FnAt) (ts : List TabAt) : X64ElfSpec := ⟨fs.map (·.1), ts.map (·.1), [], [], fun _ ↦ false⟩

def layOf (fs : List FnAt) (ts : List TabAt) : X64ElfLayout := ⟨fs.map (·.2.1), fs.map (·.2.2), ts.map (·.2), []⟩

/-- `passOk`, with the index `n` after the last entry. -/
def passTo (T : KTree) (n : Nat) : Nat → List (Nat × Nat) → Bool
  | i, [] => Nat.beq i n
  | i, e :: es =>
    (match T.get e.1 with
      | some (j, b) => Nat.beq j i && Nat.beq b e.2
      | none => false) && passTo T n (i + 1) es

/-- **One part**: the sections `secs` have the indices from `i` to `i'` in the tree `S`, their labels those from `j` to
`j'` in the tree `A`, and they have `n` directives with fillers. -/
def shardOk (S A : KTree) (secs : List (FlatSec Instr ConstExpr)) (i i' j j' n : Nat) : Bool :=
  secs.all ownOk && passTo S i' i (secKeys i secs) && passTo A j' j (codeTab secs) && Nat.beq (dirCount secs) n

/-- What a part gives. -/
structure Part (S A : KTree) (secs : List (FlatSec Instr ConstExpr)) (i i' j j' n : Nat) : Prop where
  own : ∀ s ∈ secs, ownOk s = true
  keys : passOk S i (secKeys i secs) = true
  index : i' = i + secs.length
  labels : passOk A j (codeTab secs) = true
  label : j' = j + (codeTab secs).length
  dirs : dirCount secs = n

/-- The last tests: the trees have no more entries, the sections are a chain, and the size tree is large enough. -/
def lastOk (S A : KTree) (i j n : Nat) : Bool :=
  Nat.beq S.count i && Nat.beq A.count j && Nat.ble n shift && (S.chain shift 0 0).isSome

end

public section

private theorem passTo_ok {T : KTree} {n : Nat} : ∀ {es : List (Nat × Nat)} {i : Nat}, passTo T n i es = true →
    passOk T i es = true ∧ n = i + es.length
  | [], _, h => ⟨rfl, (Nat.eq_of_beq_eq_true h).symm⟩
  | e :: es, i, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h3, h4⟩ := passTo_ok h2
    exact ⟨Bool.and_eq_true_iff.mpr ⟨h1, h3⟩, by rw [h4, List.length_cons]; omega⟩

private theorem length_secKeys : ∀ (ss : List (FlatSec Instr ConstExpr)) (i : Nat), (secKeys i ss).length = ss.length
  | [], _ => rfl
  | _ :: ss, i => congrArg (· + 1) (length_secKeys ss (i + 1))

private theorem secKeys_append : ∀ (a b : List (FlatSec Instr ConstExpr)) (i : Nat),
    secKeys i (a ++ b) = secKeys i a ++ secKeys (i + a.length) b
  | [], _, _ => rfl
  | s :: a, b, i => by
    rw [List.cons_append, secKeys, secKeys, List.cons_append, secKeys_append a b (i + 1), List.length_cons,
      show i + 1 + a.length = i + (a.length + 1) by omega]

private theorem codeTab_append (a b : List (FlatSec Instr ConstExpr)) : codeTab (a ++ b) = codeTab a ++ codeTab b :=
  List.flatMap_append

private theorem dirCount_append : ∀ a b : List (FlatSec Instr ConstExpr), dirCount (a ++ b) = dirCount a + dirCount b
  | [], _ => (Nat.zero_add _).symm
  | s :: a, b => by rw [List.cons_append, dirCount, dirCount, dirCount_append a b]; omega

variable {S A : KTree} {a b : List (FlatSec Instr ConstExpr)} {i i' i'' j j' j'' n n' : Nat}

theorem part_of_ok (h : shardOk S A a i i' j j' n = true) : Part S A a i i' j j' n := by
  simp only [shardOk, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨h2, h5⟩ := passTo_ok h2
  obtain ⟨h3, h6⟩ := passTo_ok h3
  exact ⟨List.all_eq_true.mp h1, h2, h5.trans (congrArg _ (length_secKeys _ _)), h3, h6, h4⟩

/-- **Two parts, one after the other.** -/
theorem Part.append (h : Part S A a i i' j j' n) (h' : Part S A b i' i'' j' j'' n') :
    Part S A (a ++ b) i i'' j j'' (n + n') where
  own s hs := (List.mem_append.mp hs).elim (h.own s) (h'.own s)
  keys := by
    rw [secKeys_append]
    refine passOk_append h.keys ?_
    rw [length_secKeys, ← h.index]
    exact h'.keys
  index := by rw [h'.index, h.index, List.length_append, Nat.add_assoc]
  labels := by
    rw [codeTab_append]
    refine passOk_append h.labels ?_
    rw [← h.label]
    exact h'.labels
  label := by rw [h'.label, h.label, codeTab_append, List.length_append, Nat.add_assoc]
  dirs := by rw [dirCount_append, h.dirs, h'.dirs]

private theorem struct_of_part (h : Part S A a 0 i 0 j n) (hl : lastOk S A i j n = true) : structFast S A a = true := by
  simp only [lastOk, Bool.and_eq_true, Nat.beq_eq] at hl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hl
  have hi := h.index
  have hj := h.label
  rw [Nat.zero_add] at hi hj
  simp only [structFast, isTab, Bool.and_eq_true, Nat.beq_eq]
  exact ⟨⟨⟨⟨List.all_eq_true.mpr h.own, h.dirs ▸ h3⟩, h.keys, h1.trans (hi.trans (length_secKeys _ _).symm)⟩, h4⟩, h.labels,
    h2.trans hj⟩

variable {fs : List FnAt} {ts : List TabAt} {X : List (FlatSec Instr ConstExpr)}

private theorem raw_eq : (layOf fs ts).rawSectionsExt (specOf fs ts) X = fs.map fnSec ++ (ts.map tabSec ++ X) := by
  have h1 : ∀ l : List FnAt, ((l.map (·.1)).zip (l.map (·.2.1))).zip (l.map (·.2.2)) = l.map fun f ↦ ((f.1, f.2.1), f.2.2) :=
    fun l ↦ by induction l <;> simp_all
  have h2 : ∀ l : List TabAt, (l.map (·.1)).zip (l.map (·.2)) = l.map fun t ↦ (t.1, t.2) := fun l ↦ by
    induction l <;> simp_all
  unfold X64ElfLayout.rawSectionsExt X64ElfLayout.rawSections specOf layOf
  dsimp only
  rw [h1, h2, List.map_map, List.map_map, List.map_nil, List.append_nil, List.append_assoc]
  rfl

/-- **`structuralOkExt` from the parts.** -/
theorem structural_of_parts (h : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n)
    (hl : lastOk S A i j n = true) : (layOf fs ts).structuralOkExt (specOf fs ts) X = true :=
  structuralOkExt_of_fast (S := S) (A := A) (by simp [layOf, specOf]) (by simp [layOf, specOf]) (by simp [layOf, specOf])
    (by rw [raw_eq]; exact struct_of_part h hl)

private theorem dataSecs_eq : dataSecs (specOf fs ts) (layOf fs ts) X = ts.map tabSec ++ X := by
  unfold dataSecs
  rw [raw_eq]
  exact List.drop_left' (by simp [specOf])

/-- **`linkedOk` from the parts**: the rows (`rows_append`), the trees, the objects and the small tests. -/
theorem linked_of_parts {T H O U F : KTree} {rows : List Row} {I J : Image} (hr : (ts.map tabSec ++ X).map rowOf = rows)
    (ht : treesOk T H O U F rows I = true) (hI : (roRg I).all (coverT T F) = true)
    (hJ : (roRg J).all (coverT T F) = true) (hg : I.groups.all (groupA T.addr) = true)
    (hs : smallFast T H U rows I J = true) : linkedOk (dataSecs (specOf fs ts) (layOf fs ts) X) I J = true :=
  linkedOk_of_fast (by rw [dataSecs_eq]; exact hr) ht hI hJ hg hs

/-- **`proverLayoutOk` from the parts**, for a layout with all functions of the two lists. -/
theorem proverLayoutOk_of_parts (hf : fs.map (·.1) = ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMore)
    (h : linkedOk (dataSecs (specOf fs ts) (layOf fs ts) X) proveImageAll execOnly = true) :
    proverLayoutOk (specOf fs ts) (layOf fs ts) X = true :=
  Bool.and_eq_true_iff.mpr ⟨proverCodeOk_of_mem
    (by change _ ⊆ fs.map (·.1); rw [hf]; exact List.subset_append_left _ _)
    fun f hm ↦ .inl (by change f ∈ fs.map (·.1); rw [hf]; exact List.mem_append_right _ hm), h⟩

end

#guard_axioms structural_of_parts
#guard_axioms linked_of_parts
#guard_axioms proverLayoutOk_of_parts

end ProverAsm.Runtime.X64
