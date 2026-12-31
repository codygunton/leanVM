module

public import LeanVM.Guest.Bytecode
public import LeanVM.Guest.Logic
import LeanVM.Guest.OffsetWord
import LeanVM.Guest.Pow
import LeanVM.Semantics.Lemmas
import all LeanVM.Guest.Data.Functions

/-!
# The guest's last steps

`main` ends with one call, of `statement_digest`, and that call is on every path to the halting slot.

- **`main_tail`**: a halting run from `(g^12027, 1)`, where `main` loads the callee's entry, takes 209 steps. Its pcs are the last 21 of `main` (from 12027) and the 188 of `statement_digest` (from 46572).

The compiler puts the callee's frame at pc 12028 (`Hint.alloc 131 271`) and no hint that pops a witness stream at one of these pcs. So such a run reserves cells after its last pop.

**Premise**: cell 46 of `main`'s frame holds `1`, which `main` sets before. **Not said**: that a halting run reaches pc 12027; and the hint table is not read here (`TailHints` reads it).

This file reads the code only: it takes no contract of the guest, so it does not import the guest's checked windows.
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics

/-- The cells known to be zero after an instruction, `z` before it. -/
private def zeros (z : List ℕ) : OffsetInstruction → List ℕ
  | .set o k0 k1 k2 => if k0 = 0 ∧ k1 = 0 ∧ k2 = 0 then o :: z else z
  | _ => z

/-- The instruction falls through: it is no `JUMP`, or one on a cell of `z`. -/
private def passes (z : List ℕ) : OffsetInstruction → Bool
  | .jump oc _ _ => z.contains oc
  | _ => true

/-- The `n` instructions from `i` on fall through, the cells of `z` zero before them. -/
private def straight (code : ℕ → OffsetInstruction) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, i, z => passes z (code i) && straight code n (i + 1) (zeros z (code i))

section

variable {f : CompiledFunction} {κ : ℕ} {L : MemoryImage κ} {fp : K}

private theorem step_straight (hf : f ∈ Data.functions) {i k : ℕ} {z : List ℕ} (hi : i < f.instructionCount) (hz : ∀ o ∈ z, L.read (fp * addressOfIndex o) = some 0)
    (hp : passes z (f.instructionAt i) = true) (h : Safe guestProgram L k ⟨addressOfIndex (f.entryPc + i), fp⟩) :
    ∃ k', k = k' + 1 ∧ step guestProgram L ⟨addressOfIndex (f.entryPc + i), fp⟩ = some ⟨addressOfIndex (f.entryPc + i + 1), fp⟩ ∧
      Safe guestProgram L k' ⟨addressOfIndex (f.entryPc + i + 1), fp⟩ ∧ ((f.instructionAt i).isJump = false → Holds L (f.entryPc + i) fp (f.instructionAt i)) ∧
      ∀ o ∈ zeros z (f.instructionAt i), L.read (fp * addressOfIndex o) = some 0 := by
  obtain ⟨k', r, rfl, hr, hs⟩ := h.step (guest_fetch hf hi) (guest_pc_lt hf hi)
  have hstep := (step_of_fetch_eq_some (r := ⟨addressOfIndex (f.entryPc + i), fp⟩) (L := L) (guest_fetch hf hi)).trans hr
  by_cases hj : (f.instructionAt i).isJump = false
  · obtain ⟨hh, rfl⟩ := (execute_iff_holds hj).mp hr
    refine ⟨k', rfl, hstep, hs, fun _ ↦ hh, fun o ho ↦ ?_⟩
    cases hins : f.instructionAt i with
    | set a k0 k1 k2 =>
      rw [hins] at hh ho
      unfold zeros at ho
      dsimp only at ho
      split at ho
      · rename_i hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        rcases List.mem_cons.1 ho with rfl | ho
        · have h0 : L.read (fp * addressOfIndex o) = some (OffsetInstruction.immediateWord 0 0 0) := hh
          rw [h0, imm_zero]
        · exact hz o ho
      · exact hz o ho
    | _ => rw [hins] at ho; exact hz o ho
  · cases hins : f.instructionAt i with
    | jump oc od of =>
      rw [hins] at hr hp
      obtain ⟨c, d, f', hc, -, -, -, -, -, rfl⟩ := execute_jump_iff.mp hr
      obtain rfl : c = 0 := Option.some.inj (hc.symm.trans (hz oc (by simpa [passes] using hp)))
      rw [ite_eq_left rfl] at hstep hs
      exact ⟨k', rfl, hstep, hs, fun h ↦ (by cases h), fun o ho ↦ hz o ho⟩
    | _ => exact absurd (by rw [hins]; rfl) hj

/-- A halting run goes through code that falls through, one pc a step. -/
private theorem walk_straight (hf : f ∈ Data.functions) : ∀ (n i k : ℕ) (z : List ℕ), straight f.instructionAt n i z = true → i + n ≤ f.instructionCount →
    (∀ o ∈ z, L.read (fp * addressOfIndex o) = some 0) → Safe guestProgram L k ⟨addressOfIndex (f.entryPc + i), fp⟩ →
    ∃ k', k = k' + n ∧ Safe guestProgram L k' ⟨addressOfIndex (f.entryPc + (i + n)), fp⟩ ∧
      (∀ j ≤ n, run guestProgram L j ⟨addressOfIndex (f.entryPc + i), fp⟩ = some ⟨addressOfIndex (f.entryPc + (i + j)), fp⟩) ∧
      ∀ j < n, (f.instructionAt (i + j)).isJump = false → Holds L (f.entryPc + (i + j)) fp (f.instructionAt (i + j)) := by
  intro n
  induction n with
  | zero =>
    intro i k z _ _ _ h
    refine ⟨k, rfl, h, fun j hj ↦ ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    obtain rfl := Nat.le_zero.1 hj
    rfl
  | succ n ih =>
    intro i k z hc hn hz h
    rw [straight, Bool.and_eq_true] at hc
    have hi : i < f.instructionCount := by omega
    obtain ⟨k1, rfl, hst, h1, h0, hz'⟩ := step_straight hf hi hz hc.1 h
    obtain ⟨k2, rfl, h2, h3, h4⟩ := ih (i + 1) k1 _ hc.2 (by omega) hz' h1
    refine ⟨k2, by omega, by rw [show i + (n + 1) = i + 1 + n by omega]; exact h2, fun j hj ↦ ?_, fun j hj hjj ↦ ?_⟩
    · cases j with
      | zero => rfl
      | succ j =>
        rw [run_succ_of_ne (gpow_ne_pcFinal (guest_pc_lt hf hi)), hst, show i + (j + 1) = i + 1 + j by omega]
        exact h3 j (by omega)
    · cases j with
      | zero => exact h0 hjj
      | succ j =>
        rw [show i + (j + 1) = i + 1 + j by omega] at hjj ⊢
        exact h4 j (by omega) hjj

/-- A halting run takes a `JUMP` on a cell that holds `1`. -/
private theorem step_taken (hf : f ∈ Data.functions) {i k oc od of : ℕ} (hi : i < f.instructionCount) (hins : f.instructionAt i = .jump oc od of)
    (hc : L.read (fp * addressOfIndex oc) = some 1) (h : Safe guestProgram L k ⟨addressOfIndex (f.entryPc + i), fp⟩) :
    ∃ k' d f', k = k' + 1 ∧ L.read (fp * addressOfIndex od) = some d ∧ L.read (fp * addressOfIndex of) = some f' ∧
      run guestProgram L 1 ⟨addressOfIndex (f.entryPc + i), fp⟩ = some ⟨d.limb 0, f'.limb 0⟩ ∧ Safe guestProgram L k' ⟨d.limb 0, f'.limb 0⟩ := by
  obtain ⟨k', r, rfl, hr, hs⟩ := h.step (guest_fetch hf hi) (guest_pc_lt hf hi)
  have hstep := (step_of_fetch_eq_some (r := ⟨addressOfIndex (f.entryPc + i), fp⟩) (L := L) (guest_fetch hf hi)).trans hr
  rw [hins] at hr
  obtain ⟨c, d, f', hc', hd, hf', -, -, -, rfl⟩ := execute_jump_iff.mp hr
  obtain rfl : c = 1 := Option.some.inj (hc'.symm.trans hc)
  rw [ite_eq_right one_ne_zero] at hstep hs
  refine ⟨k', d, f', rfl, hd, hf', ?_, hs⟩
  show run guestProgram L (0 + 1) _ = _
  rw [run_succ_of_ne (gpow_ne_pcFinal (guest_pc_lt hf hi)), hstep]
  rfl

end

private theorem main_mem : Data.f1 ∈ Data.functions := List.mem_of_getElem? (i := 1) rfl
private theorem digest_mem : Data.f22 ∈ Data.functions := List.mem_of_getElem? (i := 22) rfl

/-- One run after another. -/
private theorem run_two {κ : ℕ} {L : MemoryImage κ} {m n : ℕ} {r s t : Registers K} (h1 : run guestProgram L m r = some s) (h2 : run guestProgram L n s = some t) : run guestProgram L (m + n) r = some t := by
  rw [run_add, h1]
  exact h2

/-- A constant that names a power of `g` holds it. -/
private theorem read_pow {κ : ℕ} {L : MemoryImage κ} {a : K} {w e : ℕ} (h : L.read a = some (OffsetInstruction.immediateWord w 0 0)) (hw : Nat.beq w (Pow.gpowM e) = true) (he : e < 2 ^ 20) :
    L.read a = some (ofK (addressOfIndex e)) := by
  rw [h, imm_of_ofBits ((Exec.gpowW_of_beq hw he).trans (Pow.gpowW_eq he))]

public section

/-- **`main`'s last call and what follows it**: a halting run from pc 12027 of `main` takes 209 steps, the first to pc 12028, all in the last 21 instructions of `main` and in `statement_digest`. -/
theorem main_tail {κ : ℕ} {L : MemoryImage κ} {k : ℕ} (h46 : L.read (addressOfIndex 46) = some 1) (h : Safe guestProgram L k ⟨addressOfIndex 12027, 1⟩) :
    k = 209 ∧ run guestProgram L 1 ⟨addressOfIndex 12027, 1⟩ = some ⟨addressOfIndex 12028, 1⟩ ∧
      ∀ n < 209, ∃ (pc : ℕ) (fp : K), run guestProgram L n ⟨addressOfIndex 12027, 1⟩ = some ⟨addressOfIndex pc, fp⟩ ∧ (12027 ≤ pc ∧ pc < 12048 ∨ 46572 ≤ pc ∧ pc < 46760) := by
  have h46' : L.read (1 * addressOfIndex 46) = some 1 := by rw [one_mul]; exact h46
  have limb0 : ∀ a : K, (ofK a).limb 0 = a := fun a ↦ by simp
  have h0 : (⟨addressOfIndex 12027, 1⟩ : Registers K) = ⟨addressOfIndex (Data.f1.entryPc + 219), 1⟩ :=
    congrArg (fun i ↦ (⟨addressOfIndex i, 1⟩ : Registers K)) (show 12027 = Data.f1.entryPc + 219 from rfl)
  rw [h0] at h
  -- to the call
  obtain ⟨k1, rfl, s1, r1, o1⟩ := walk_straight main_mem (L := L) (fp := 1) 12 219 k [] (by decide +kernel) (by decide +kernel) (by simp) h
  have key : ∀ (j : ℕ) {ins : OffsetInstruction}, Data.f1.instructionAt (219 + j) = ins → j < 12 → ins.isJump = false → Holds L (Data.f1.entryPc + (219 + j)) 1 ins := by
    rintro j _ rfl hj hn
    exact o1 j hj hn
  have hd1 : L.read (1 * addressOfIndex 132) = _ := key 0 (ins := .set 132 15188425723171106277 0 0) (by decide +kernel) (by omega) rfl
  replace hd1 := read_pow (e := 46572) hd1 (by decide +kernel) (by omega)
  obtain ⟨p, v, hp, -, -, hfpw⟩ := key 10 (ins := .deref 131 1 0 .fp) (by decide +kernel) (by omega) rfl
  obtain ⟨p', v', hp', -, -, hpcw⟩ := key 11 (ins := .deref 131 0 0 .pc) (by decide +kernel) (by omega) rfl
  rw [Option.some.inj (hp'.symm.trans hp)] at hpcw
  rw [derefSource_fp] at hfpw
  rw [derefSource_pc] at hpcw
  obtain ⟨k2, d, q, rfl, hd, hq, t1, s2⟩ := step_taken main_mem (i := 231) (oc := 46) (od := 132) (of := 131) (by decide +kernel) (by decide +kernel) h46' s1
  rw [Option.some.inj (hd.symm.trans hd1), Option.some.inj (hq.symm.trans hp), limb0, congrArg addressOfIndex (show 46572 = Data.f22.entryPc + 0 from rfl)] at t1 s2
  -- the digest
  obtain ⟨k3, rfl, s3, r2, o2⟩ := walk_straight digest_mem 187 0 k2 [] (by decide +kernel) (by decide +kernel) (by simp) s2
  have key2 : ∀ (j : ℕ) {ins : OffsetInstruction}, Data.f22.instructionAt (0 + j) = ins → j < 187 → ins.isJump = false → Holds L (Data.f22.entryPc + (0 + j)) (p.limb 0) ins := by
    rintro j _ rfl hj hn
    exact o2 j hj hn
  have h57 : L.read (p.limb 0 * addressOfIndex 57) = _ := key2 0 (ins := .set 57 1 0 0) (by decide +kernel) (by omega) rfl
  rw [imm_one] at h57
  obtain ⟨k4, d, q', rfl, hd, hq', t2, s4⟩ := step_taken digest_mem (i := 187) (oc := 57) (od := 0) (of := 1) (by decide +kernel) (by decide +kernel) h57 s3
  rw [Option.some.inj (hd.symm.trans hpcw), Option.some.inj (hq'.symm.trans hfpw), limb0, limb0, congrArg addressOfIndex (show Data.f1.entryPc + (219 + 11) + 2 = Data.f1.entryPc + 232 from rfl)] at t2 s4
  -- back in `main`, to the halting slot
  obtain ⟨k5, rfl, s5, r3, o3⟩ := walk_straight main_mem (L := L) (fp := 1) 7 232 k4 [] (by decide +kernel) (by decide +kernel) (by simp) s4
  have key3 : ∀ (j : ℕ) {ins : OffsetInstruction}, Data.f1.instructionAt (232 + j) = ins → j < 7 → ins.isJump = false → Holds L (Data.f1.entryPc + (232 + j)) 1 ins := by
    rintro j _ rfl hj hn
    exact o3 j hj hn
  have hend : L.read (1 * addressOfIndex 135) = _ := key3 6 (ins := .set 135 12261764870545049476 0 0) (by decide +kernel) (by omega) rfl
  replace hend := read_pow (e := 2 ^ 19 - 1) hend (by decide +kernel) (by omega)
  obtain ⟨k6, d, q'', rfl, hd, hq'', -, s6⟩ := step_taken main_mem (i := 239) (oc := 46) (od := 135) (of := 46) (by decide +kernel) (by decide +kernel) h46' s5
  rw [Option.some.inj (hd.symm.trans hend), Option.some.inj (hq''.symm.trans h46'), limb0, ← ofK_one, limb0] at s6
  have h6 : k6 = 0 := by
    cases k6 with
    | zero => rfl
    | succ k6 => exact absurd rfl (safe_succ_iff.mp s6).1
  subst h6
  rw [h0]
  refine ⟨rfl, r1 1 (by omega), fun n hn ↦ ?_⟩
  have h13 : run guestProgram L 13 ⟨addressOfIndex (Data.f1.entryPc + 219), 1⟩ = some ⟨addressOfIndex (Data.f22.entryPc + 0), p.limb 0⟩ := run_two (m := 12) (n := 1) (r1 12 le_rfl) t1
  have h201 : run guestProgram L 201 ⟨addressOfIndex (Data.f1.entryPc + 219), 1⟩ = some ⟨addressOfIndex (Data.f1.entryPc + 232), 1⟩ :=
    run_two (m := 13) (n := 188) h13 (run_two (m := 187) (n := 1) (r2 187 le_rfl) t2)
  have e1 : Data.f1.entryPc = 11808 := rfl
  have e2 : Data.f22.entryPc = 46572 := rfl
  by_cases ha : n ≤ 12
  · exact ⟨_, _, r1 n ha, by omega⟩
  by_cases hb : n < 201
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 13 ≤ n by omega)
    refine ⟨Data.f22.entryPc + (0 + m), p.limb 0, ?_, by omega⟩
    exact run_two h13 (r2 m (by omega))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 201 ≤ n by omega)
    refine ⟨Data.f1.entryPc + (232 + m), 1, ?_, by omega⟩
    exact run_two h201 (r3 m (by omega))

end

end LeanVM.Guest

/-- info: 'LeanVM.Guest.main_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.main_tail
