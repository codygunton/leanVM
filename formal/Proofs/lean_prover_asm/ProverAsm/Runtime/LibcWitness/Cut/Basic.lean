module

public import ProverAsm.Runtime.LibcWitness.Memmove
import ProverAsm.Heavy

/-!
# The model library in pieces

HELD, a pilot. `LibAt N κ`: block `i` of the library is at the place `κ i`, and the blocks of one piece follow each other. The library as one block is a special case
(`placed_libAt`). `pieces_libAt`: the library in three pieces, the copy loop with the name `memcpy` before it, `malloc`'s own blocks, and the rest.
-/

namespace ProverAsm.Runtime.LibcWitness.Cut

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- After these blocks a piece may end: each ends with a return or a jump. -/
abbrev cuts : List Nat := [8, 72, 78]

/-- **Block `i` is at the place `κ i` of the program.** -/
structure LibAt [Host] (N : Names) (κ : Nat → Nat) : Prop where
  blk : ∀ {i b}, (blocksOf N)[i]? = some b → b ≠ [] → b.IsInfixAt Host.prog (κ i)
  lbl : ∀ {i} {l : Label} {b}, (blocksOf N)[i]? = some (.label l :: b) → Kraken.label! l = Host.addrOf (κ i)
  nxt : ∀ {i b}, (blocksOf N)[i]? = some b → i ∉ cuts → κ i + b.length = κ (i + 1)

/-- The copy loop, with both names. -/
def copyCode : List Directive := .label "memcpy" :: (blocks.take 9).flatten
/-- `malloc`'s own blocks. -/
def mallocCode : List Directive := ((blocks.drop 73).take 6).flatten
/-- All other blocks. -/
def restCode : List Directive := ((blocks.drop 9).take 64 ++ blocks.drop 79).flatten

/-- The places, for the three pieces at `kc`, `kr` and `km`. -/
def places (kc kr km i : Nat) : Nat :=
  if i < 9 then kc + (1 + off i) else if i < 73 then kr + (off i - off 9)
  else if i < 79 then km + (off i - off 73) else kr + (off 73 - off 9 + (off i - off 79))

end

public section

section
variable [Host] {κ : Nat → Nat} {N : Names}

theorem blk (hp : LibAt N κ) {i : Nat} {b : List Directive} (h : (blocksOf N)[i]? = some b) (hne : b ≠ []) : b.IsInfixAt Host.prog (κ i) :=
  hp.blk h hne

theorem lbl (hp : LibAt N κ) {i : Nat} {l : Label} {b : List Directive} (h : (blocksOf N)[i]? = some (.label l :: b)) :
    Kraken.label! l = Host.addrOf (κ i) := hp.lbl h

theorem nxt (hp : LibAt N κ) {i : Nat} {b : List Directive} (h : (blocksOf N)[i]? = some b) (hc : i ∉ cuts := by decide) :
    Host.addrOf (κ i + b.length) = Host.addrOf (κ (i + 1)) := by
  rw [hp.nxt h hc]

/-- A block of the library without memory accesses, run from `init []`. -/
theorem run0 (hp : LibAt N κ) {i : Nat} {b : List Directive} (hb : (blocksOf N)[i]? = some b)
    (hne : b ≠ []) {S' : SState} {x : Exit} (hx : exec b (init []) = some (S', x))
    (hxc : ∀ l, x ≠ .call l) {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Host.addrOf (κ i))
    (cont : ∀ st', Match (Env.ofMachine st.data []) S' st'.data →
      PcOk (Env.ofMachine st.data []) x (Host.addrOf (κ (i + 1))) st' →
      Eventually (step1 Host.exe) R st') (hc : i ∉ cuts := by decide) :
    Eventually (step1 Host.exe) R st :=
  exec_at (blk hp hb hne) hx (Env.wf_nil _) (fun l h => absurd h (hxc l)) hpc (match_nil _)
    fun st' hm hpc' => cont st' hm (by rwa [nxt hp hb hc] at hpc')

/-- The library as one block. -/
theorem placed_libAt {k : Nat} (hp : NativeRustcX64.Placed (libcOf N) k) : LibAt N fun i ↦ k + off i where
  blk h hne := LibcWitness.blk hp h hne
  lbl h := LibcWitness.lbl hp h
  nxt h _ := by rw [off_succ h, Nat.add_assoc]

end

/-! ## Three pieces -/

private theorem off_add (a j : Nat) : off (a + j) = off a + (((blocks.drop a).take j).map List.length).sum := by
  rw [← off_eq pinned, ← off_eq pinned, List.take_add, List.map_append, List.sum_append]

private theorem off_le {a b : Nat} (h : a ≤ b) : off a ≤ off b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [off_add]
  exact Nat.le_add_right _ _

private theorem blocks_length : blocks.length = 84 := rfl

private theorem middle_length : ((blocks.drop 9).take 64).length = 64 := by
  rw [List.length_take, List.length_drop, blocks_length]
  rfl

private theorem in_copy {i : Nat} {b : List Directive} (h : blocks[i]? = some b) (hi : i < 9) : b.IsInfixAt copyCode (1 + off i) := by
  have h1 : ([Kraken.Directive.label "memcpy"] :: blocks.take 9)[i + 1]? = some b := by
    rw [List.getElem?_cons_succ, List.getElem?_take_of_lt hi, h]
  have h2 := List.isInfixAt_flatten h1
  have e : (([Kraken.Directive.label "memcpy"] :: blocks.take 9 : List (List Directive)).take (i + 1)).map List.length = 1 :: (blocks.take i).map List.length := by
    rw [List.take_succ_cons, List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    rfl
  rw [e, List.sum_cons] at h2
  exact h2

private theorem in_malloc {i : Nat} {b : List Directive} (h : blocks[i]? = some b) (h1 : 73 ≤ i) (h2 : i < 79) :
    b.IsInfixAt mallocCode (off i - off 73) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hj : j < 6 := by omega
  have h3 : ((blocks.drop 73).take 6)[j]? = some b := by
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, h]
  have h4 := List.isInfixAt_flatten h3
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)] at h4
  rwa [off_add, Nat.add_sub_cancel_left]

private theorem in_rest {i : Nat} {b : List Directive} (h : blocks[i]? = some b) (h1 : 9 ≤ i) (h2 : i < 73) :
    b.IsInfixAt restCode (off i - off 9) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hj : j < 64 := by omega
  have hl := middle_length
  have h3 : ((blocks.drop 9).take 64 ++ blocks.drop 79)[j]? = some b := by
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj, List.getElem?_drop, h]
  have h4 := List.isInfixAt_flatten h3
  rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (Nat.le_of_lt hj)] at h4
  rwa [off_add, Nat.add_sub_cancel_left]

private theorem in_tail {i : Nat} {b : List Directive} (h : blocks[i]? = some b) (h1 : 79 ≤ i) :
    b.IsInfixAt restCode (off 73 - off 9 + (off i - off 79)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hl := middle_length
  have h3 : ((blocks.drop 9).take 64 ++ blocks.drop 79)[64 + j]? = some b := by
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left, List.getElem?_drop, h]
  have h4 := List.isInfixAt_flatten h3
  have e := off_add 9 64
  have ht : ((blocks.drop 9).take 64).take (64 + j) = (blocks.drop 9).take 64 := List.take_of_length_le (by omega)
  rw [List.take_append, hl, Nat.add_sub_cancel_left, ht, List.map_append, List.sum_append] at h4
  rw [show 9 + 64 = 73 from rfl] at e
  rwa [e, Nat.add_sub_cancel_left, off_add 79 j, Nat.add_sub_cancel_left]

/-- **The library in three pieces**, each at a place of its own. -/
theorem pieces_libAt [Host] {kc kr km : Nat} (h1 : NativeRustcX64.Placed copyCode kc) (h2 : NativeRustcX64.Placed restCode kr)
    (h3 : NativeRustcX64.Placed mallocCode km) : LibAt pinned (places kc kr km) := by
  have key : ∀ {i b}, blocks[i]? = some b → ∃ F k o, NativeRustcX64.Placed F k ∧ b.IsInfixAt F o ∧ places kc kr km i = k + o := fun {i b} h ↦ by
    unfold places
    by_cases a1 : i < 9
    · exact ⟨_, _, _, h1, in_copy h a1, ite_eq_left a1⟩
    by_cases a2 : i < 73
    · exact ⟨_, _, _, h2, in_rest h (by omega) a2, by rw [ite_eq_right a1, ite_eq_left a2]⟩
    by_cases a3 : i < 79
    · exact ⟨_, _, _, h3, in_malloc h (by omega) a3, by rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left a3]⟩
    · exact ⟨_, _, _, h2, in_tail h (by omega), by rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3]⟩
  exact {
    blk := fun h hne ↦ by
      obtain ⟨F, k, o, hp, hi, e⟩ := key h
      rw [e]
      exact hi.trans hp.1 hne
    lbl := fun h ↦ by
      obtain ⟨F, k, o, hp, hi, e⟩ := key h
      rw [e]
      exact hp.label hi.cons.1
    nxt := fun {i b} h hc ↦ by
      have e := off_succ (N := pinned) h
      simp only [cuts, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
      have m1 := fun h : 9 ≤ i ↦ off_le h
      have m2 := fun h : 73 ≤ i ↦ off_le h
      have m3 := fun h : 79 ≤ i ↦ off_le h
      unfold places
      split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega }

end

#guard_axioms placed_libAt
#guard_axioms pieces_libAt

end ProverAsm.Runtime.LibcWitness.Cut
