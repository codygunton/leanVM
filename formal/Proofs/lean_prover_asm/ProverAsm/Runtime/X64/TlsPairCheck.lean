module

public import Bridge.Elf.X64.Basic

/-!
# The thread-local pairs of a program are whole

`pairsWhole p` decides that the two directives `leaq S@TLSLD(%rip), %rdi` and `callq __tls_get_addr@PLT` occur in `p`
only one directly after the other. So no label is between them (`pairsWhole_sound`, `pairsWhole_no_label`).
-/

namespace ProverAsm.Runtime.TlsPair

open NativeRustcX64

@[expose] public section

/-- `leaq S@TLSLD(%rip), %rdi`. -/
def isTlsLea : Directive → Bool
  | .instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some .rip, none, .sub (.label l) .after_current_instruction, none⟩)) =>
    l.endsWith "@TLSLD"
  | _ => false

/-- `callq __tls_get_addr@PLT`. -/
def isTlsCall : Directive → Bool
  | .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) => l == "__tls_get_addr@PLT"
  | _ => false

/-- In `p`, each directive is a pair's `lea` exactly if the next one is a pair's `call`. -/
def pairsFrom : List Directive → Bool
  | [] => true
  | d :: ds => (isTlsLea d == ds.head?.any isTlsCall) && pairsFrom ds

/-- Each half of a pair in `p` has the other half beside it. -/
def pairsWhole (p : List Directive) : Bool := !p.head?.any isTlsCall && pairsFrom p

end

public section

private theorem pairsFrom_sound : ∀ {p : List Directive}, pairsFrom p = true → ∀ j < p.length,
    p[j]?.any isTlsLea = p[j + 1]?.any isTlsCall
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d :: ds, h, j, hj => by
    simp only [pairsFrom, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa [List.head?_eq_getElem?] using h.1
    | succ j => simpa using pairsFrom_sound h.2 j (Nat.lt_of_succ_lt_succ hj)

/-- **The call is at `j + 1` exactly if the `lea` is at `j`**, and no call is at `0`. -/
theorem pairsWhole_sound {p : List Directive} (h : pairsWhole p = true) :
    p[0]?.any isTlsCall = false ∧ ∀ j, p[j]?.any isTlsLea = p[j + 1]?.any isTlsCall := by
  simp only [pairsWhole, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨by simpa [List.head?_eq_getElem?] using h.1, fun j ↦ ?_⟩
  by_cases hj : j < p.length
  · exact pairsFrom_sound h.2 j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

/-- **The directive after a pair's `lea` is no label.** -/
theorem pairsWhole_no_label {p : List Directive} (h : pairsWhole p = true) {j : Nat} (hj : p[j]?.any isTlsLea = true)
    (l : _root_.Label) : p[j + 1]? ≠ some (.label l) := fun hl ↦ by
  have := (pairsWhole_sound h).2 j
  rw [hj, hl] at this
  cases this

end

end ProverAsm.Runtime.TlsPair
