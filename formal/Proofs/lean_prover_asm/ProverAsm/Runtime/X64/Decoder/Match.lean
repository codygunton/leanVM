module

public import Bridge.Elf.X64.BinaryBridge
import ProverAsm.Heavy

/-!
# The bridge's `matchX64Program`, piece by piece

- `Match bs va adr ext ds ns a e`: `matchX64Program` goes over the directives `ds`, with the sizes `ns`, from `a` to `e`; `Match.append` joins two pieces;
- **`Match.program`**: the piece from 0 to the end is `matchX64Program … = .ok ns`.

`Match` is a tool for proofs. A statement uses `matchX64Program`.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.X64 NativeRustcX64

@[expose] public section

variable {bs : ByteArray} {va : Nat} {adr : Label → Option Nat} {ext : Label → Bool}

/-- **`matchX64Program` goes over `ds`, with the sizes `ns`, from `a` to `e`.** A label has no size. -/
def Match (bs : ByteArray) (va : Nat) (adr : Label → Option Nat) (ext : Label → Bool) (ds : Program) (ns : List Nat) (a e : Nat) : Prop :=
  ∀ idx rev ds', ∃ idx', matchX64Program.go bs va adr ext a idx rev (ds ++ ds') = matchX64Program.go bs va adr ext e idx' (ns.reverse ++ rev) ds'

namespace Match

theorem nil (a : Nat) : Match bs va adr ext [] [] a a := fun idx _ _ ↦ ⟨idx, rfl⟩

theorem append {ds es : Program} {ns ms : List Nat} {a b c : Nat} (h1 : Match bs va adr ext ds ns a b) (h2 : Match bs va adr ext es ms b c) :
    Match bs va adr ext (ds ++ es) (ns ++ ms) a c := fun idx rev ds' ↦ by
  obtain ⟨i, h1⟩ := h1 idx rev (es ++ ds')
  obtain ⟨j, h2⟩ := h2 i (ns.reverse ++ rev) ds'
  exact ⟨j, by rw [List.append_assoc, h1, h2, List.reverse_append, List.append_assoc]⟩

theorem label {ds : Program} {ns : List Nat} {a e : Nat} (l : Label) (h : Match bs va adr ext ds ns a e) : Match bs va adr ext (.label l :: ds) ns a e :=
  fun idx rev ds' ↦ h (idx + 1) rev ds'

private theorem ne_zero {n : Nat} (h : 1 ≤ n) : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)

theorem instr {ds : Program} {ns : List Nat} {a e n : Nat} {i d : Instr} (hd : decodeX64Instr bs a (va + a) = .ok (d, n)) (hn : 1 ≤ n)
    (hm : x64InstrMatches i d (va + a) (va + a + n) adr ext = true) (h : Match bs va adr ext ds ns (a + n) e) :
    Match bs va adr ext (.instr i :: ds) (n :: ns) a e := fun idx rev ds' ↦ by
  obtain ⟨j, h⟩ := h (idx + 1) (n :: rev) ds'
  refine ⟨j, ?_⟩
  rw [List.cons_append, List.reverse_cons, List.append_assoc]
  refine Eq.trans ?_ h
  rw [matchX64Program.go]
  simp only [hd, hm, ne_zero hn, bind, Except.bind, Bool.not_true, Bool.false_eq_true, ite_false]

theorem align {ds : Program} {ns : List Nat} {a e n c : Nat} (hc : c ≠ 0) (hn : 1 ≤ n) (h1 : (c - (va + a) % c) % c = n)
    (h2 : checkNopPadding bs a n = true) (h : Match bs va adr ext ds ns (a + n) e) :
    Match bs va adr ext (.align c (some 0x90) :: ds) (n :: ns) a e := fun idx rev ds' ↦ by
  obtain ⟨j, h⟩ := h (idx + 1) (n :: rev) ds'
  refine ⟨j, ?_⟩
  rw [List.cons_append, List.reverse_cons, List.append_assoc]
  refine Eq.trans ?_ h
  rw [matchX64Program.go]
  simp only [h1, h2, ne_zero hn, beq_eq_false_iff_ne.mpr hc, bind, Except.bind, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]

/-- **The whole function**, from the piece of all its directives. -/
theorem program {ds : Program} {ns : List Nat} (h : Match bs va adr ext ds ns 0 bs.size) : matchX64Program bs va ds adr ext = .ok ns := by
  obtain ⟨j, h⟩ := h 0 [] []
  rw [List.append_nil, List.append_nil] at h
  unfold matchX64Program
  rw [h, matchX64Program.go, beq_self_eq_true, ite_eq_left rfl, List.reverse_reverse]
  rfl

end Match

end

#guard_axioms Match.program

end ProverAsm.Runtime.X64
