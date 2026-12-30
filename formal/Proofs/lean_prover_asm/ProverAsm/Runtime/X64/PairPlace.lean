module

public import ProverAsm.Runtime.X64.CodeMainUse
import ProverAsm.Runtime.X64.KeyName
import ProverAsm.Heavy

/-!
# HELD: each instruction that names a `tls_index` is the first half of a pair

`SecCode.pair_at`. So in code that the clause accepts, the file can differ from the program at a pair only: all other bytes are accepted by main's matcher
(`CodeAt.main`). A call of `__tls_get_addr` alone is not refused: the matcher then compares it as a call, so the file has this call too.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

public section

variable {f : File} {adr : Label → Option Nat} {bs : ByteArray} {va : Nat}

/-- A name with another last letter does not end so. -/
private theorem no_end {l : String} (h : l.toList.getLast? ≠ some 'D') : l.endsWith "@TLSLD" = false := by
  rw [Bool.eq_false_iff]
  intro e
  obtain ⟨r, rfl⟩ := endsWith_iff.mp e
  exact h (by rw [String.toList_append, show "@TLSLD".toList = ['@', 'T', 'L', 'S', 'L', 'D'] from rfl, List.getLast?_append]; rfl)

private theorem call_plain : "__tls_get_addr@PLT".endsWith "@TLSLD" = false := no_end (by decide)

/-- An instruction that names a `tls_index` in code that is accepted. -/
theorem CodeAt.pair_at {i : Instr} (hi : (instrLabels i).any (·.endsWith "@TLSLD") = true) {off : Nat} {ds : Program} {ns : List Nat}
    (h : CodeAt bs va adr off ds ns) : ∀ {j : Nat}, ds[j]? = some (.instr i) →
      ∃ l : Label, l.endsWith "@TLSLD" = true ∧ ds[j]? = (accessPair l)[0]? ∧ ds[j + 1]? = (accessPair l)[1]? := by
  induction h with
  | main h _ =>
    intro j hj
    have h1 : (!(instrLabels i).any (·.endsWith "@TLSLD")) = true := List.all_eq_true.mp h _ (List.mem_of_getElem? hj)
    rw [hi] at h1
    cases h1
  | @pair off ds es ns ms l h1 hl _ _ ih1 ih2 =>
    intro j hj
    rw [List.append_assoc] at hj ⊢
    by_cases hc : j < ds.length
    · rw [List.getElem?_append_left hc] at hj ⊢
      obtain ⟨l', q1, q2, q3⟩ := ih1 hj
      have hc' : j + 1 < ds.length := (List.getElem?_eq_some_iff.mp q3).1
      exact ⟨l', q1, q2, by rwa [List.getElem?_append_left hc']⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
      have e : ∀ m, (ds ++ (accessPair l ++ es))[ds.length + m]? = (accessPair l ++ es)[m]? := fun m ↦ by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [Nat.add_assoc, e, e]
      rw [e] at hj
      match k, hj with
      | 0, _ => exact ⟨l, hl, rfl, rfl⟩
      | 1, hj =>
        cases hj
        have h2 : (["__tls_get_addr@PLT"] : List Label).any (·.endsWith "@TLSLD") = true := hi
        rw [List.any_cons, call_plain] at h2
        cases h2
      | k + 2, hj => exact ih2 hj

/-- **An instruction that names a `tls_index` is `leaq l(%rip), %rdi`, and the call of `__tls_get_addr` comes next.** The file has the linker's 12 bytes there
(`SecCode.bytes_index`), and the sizes are 7 and 5 (`SecCode.size_index`). -/
theorem SecCode.pair_at {s : FlatSec Instr ConstExpr} (h : SecCode f adr s) {j : Nat} {i : Instr} (hj : s.prog[j]? = some (.instr i))
    (hi : (instrLabels i).any (·.endsWith "@TLSLD") = true) :
    ∃ l : Label, l.endsWith "@TLSLD" = true ∧ s.prog[j]? = (accessPair l)[0]? ∧ s.prog[j + 1]? = (accessPair l)[1]? := by
  obtain ⟨-, -, _, _, -, h1, -, -⟩ := h
  exact h1.pair_at hi hj

end

#guard_axioms SecCode.pair_at

end ProverAsm.Runtime.X64
