module

public import ProverX64V3Clmul.Runtime.FirstArrival
public import ProverX64V3Clmul.Runtime.BodyOff
public import ProverAsm.Runtime.X64.PlacedBut
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# The host with data at a cut inside a function (x86-64)

- **`cutHost H n`**: the host with data at the address of directive `n`. The first arrival there is the end of a run at this host (`firstAt_iff`);
- **`placedBut_mask`**: a placed function is placed but for its directive `c` at the host with data at the address of `c`; `placedBut_label`: the same where `c` is a label before an instruction;
- `placed_cut`: another function, with no label in common, is placed there as before.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The host with data at the address of directive `n`.** -/
noncomputable abbrev cutHost (H : Host) (n : Nat) : Host := H.mask (AtBad (· = Host.addrOf n))

end

public section

section
variable [H : Host] {F : List Directive} {k c : Nat}

/-- **A placed function is placed but for its instruction `c` at the host with data at `M`**, if of its instructions only `c` is in `M`. -/
theorem placedBut_masked {M : Nat → Prop} [DecidablePred M] (hp : Placed F k) {i : Instr} (hi : F[c]? = some (.instr i)) (hM : M (k + c)) (hM' : ∀ j < F.length, j ≠ c → 0 < Host.layout.size (k + j) → ¬ M (k + j)) : @PlacedBut (H.mask M) c F k := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  have get : ∀ j < F.length, Host.prog[k + j]? = F[j]? := fun j hj ↦ by rw [List.isInfixAt_iff_getElem?.1 hp.1 j hj, List.getElem?_eq_getElem hj]
  have hz : 0 < Host.layout.size (k + c) := instr_size_pos ((get c hc).trans hi)
  have hn : ∀ l, F[c]? ≠ some (.label l) := fun l h ↦ by rw [hi] at h; cases h
  refine .inr ⟨hn, dataOf (Host.layout.size (k + c)), nofun, List.isInfixAt_iff_getElem?.2 fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [List.length_set] at hj
    rw [show (H.mask M).prog[k + j]? = _ from maskProg_getElem? (k + j), get j hj, ← List.getElem?_eq_getElem, List.getElem?_eq_getElem hj, Option.map_some]
    unfold maskAt
    by_cases e : c = j
    · subst e
      rw [List.getElem?_set_self hj, ite_eq_left ⟨hM, hz⟩]
    · rw [List.getElem?_set_ne e, List.getElem?_eq_getElem hj, ite_eq_right fun h ↦ hM' j hj (Ne.symm e) h.2 h.1]
  · rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · exact trivial
    · cases hd : F[j] with
      | label l =>
        have h1 : Placed [Kraken.Directive.label l] (k + j) := by
          have h0 : Host.prog[k + j]? = some (.label l) := by rw [get j hj, List.getElem?_eq_getElem hj, hd]
          refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
          · exact h0
          · have h2 := hp.2 j hj
            rw [hd] at h2
            exact h2
        have h3 : Host.layout.size (k + j) = 0 := by simp [Kraken.Layout.size, (get j hj).trans ((List.getElem?_eq_getElem hj).trans (congrArg some hd))]
        exact (h1.mask (M := M) fun i hi hz ↦ by
          obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
          exact absurd hz (by rw [Nat.add_zero, h3]; exact Nat.lt_irrefl 0)).2 0 Nat.one_pos
      | _ => exact trivial

/-- **It is so at the host with data at the address of `c`.** -/
theorem placedBut_mask (hp : Placed F k) {i : Instr} (hi : F[c]? = some (.instr i)) {a : Int64} (ha : a = Host.addrOf (k + c)) : @PlacedBut (H.mask (AtBad (· = a))) c F k := by
  subst ha
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  have hz : 0 < Host.layout.size (k + c) := instr_size_pos (((List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans (List.getElem?_eq_getElem hc).symm).trans hi)
  exact placedBut_masked hp hi rfl fun j _ hj hz' h ↦ hj (Nat.add_left_cancel (addr_unique hz' hz h))

/-- The same for the address of a label: the instruction after it is data. -/
theorem placedBut_label (hp : Placed F k) {l : Label} (hl : F[c]? = some (.label l)) {i : Instr} (hi : F[c + 1]? = some (.instr i)) : @PlacedBut (H.mask (AtBad (· = Host.addrOf (k + c)))) (c + 1) F k := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hl).1
  have hk : Host.prog[k + c]? = some (.label l) := (List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans ((List.getElem?_eq_getElem hc).symm.trans hl)
  refine placedBut_mask hp hi ?_
  rw [← Nat.add_assoc, Host.addrOf_succ hk]
  simp [Kraken.Layout.size, hk]

/-- **No instruction of a placed function is an entry of the library.** -/
theorem instr_noLib (hp : Placed F k) {i : Instr} (hi : F[c]? = some (.instr i)) : ¬ Host.library.entry (Host.addrOf (k + c)) := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hi).1
  exact instr_off (((List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans (List.getElem?_eq_getElem hc).symm).trans hi)

/-- The same for a label before an instruction. -/
theorem label_noLib (hp : Placed F k) {l : Label} (hl : F[c]? = some (.label l)) {i : Instr} (hi : F[c + 1]? = some (.instr i)) : ¬ Host.library.entry (Host.addrOf (k + c)) := by
  have hc : c < F.length := (List.getElem?_eq_some_iff.1 hl).1
  have hk : Host.prog[k + c]? = some (.label l) := (List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans ((List.getElem?_eq_getElem hc).symm.trans hl)
  have h := instr_noLib hp hi
  rw [← Nat.add_assoc, Host.addrOf_succ hk] at h
  simpa [Kraken.Layout.size, hk] using h

end

/-- A function with no label of `G` is placed at the host with data at a cut of `G` too. -/
theorem placed_cut [H : Host] {F G : List Directive} {j k n : Nat} (hc : Placed G k) (hs : siteOk G n = true) (ha : apart F G = true) (hp : Placed F j) : @Placed (cutHost H (k + n)) F j :=
  hp.mask fun q hq hz he ↦ off_site (offOk_mk ha hs (Nat.le_refl _)) hp hc ⟨q, hq, hz, Eq.symm he⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.placedBut_mask
#guard_axioms ProverX64V3Clmul.DispKit.placedBut_label
#guard_axioms ProverX64V3Clmul.DispKit.placed_cut
