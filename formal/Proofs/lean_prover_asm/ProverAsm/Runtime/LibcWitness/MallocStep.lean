module

public import ProverAsm.Runtime.LibcWitness.Memalign
public import ProverAsm.Runtime.X64.MaskedHost
public import ProverAsm.Runtime.X64.RustAllocLib

/-!
# An experiment: the contracts of `malloc` and `posix_memalign` beside the program, by `spec_ofHost`

`M` is any host that places the model library. `beside M k` is `M` with data in the library's place: the program alone, each label at its address. Its library has the library's addresses
as entries. An answer to a call is where the run of the library returns, on the host `back M k s`: `M` with data at the call's return address. On it the run ends there.

- `malloc_beside`, `memalign_beside`: the two contracts hold beside the program together, with the program's own labels.
- `rust_alloc_beside`: so does `__rust_alloc`'s, by its own walk, where `M` places it.
-/

namespace ProverAsm.Runtime.LibcWitness.MallocStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open Kraken (Labels)

@[expose] public section

/-- The library's directives. -/
abbrev Body (k n i : Nat) : Prop := k ≤ i ∧ i < k + n

/-- The library's addresses. -/
def Entry (M : Host) (k n : Nat) (a : Int64) : Prop := ∃ i, Body k n i ∧ 0 < @Kraken.Layout.size _ _ (@Host.prog M) (@Host.layout M) i ∧ @Host.addrOf M i = a

/-- `M` with data at the return address of the call at `s`, if that is not in the library. -/
abbrev back (M : Host) (k n : Nat) (s : MachineState) : Host := M.mask fun i ↦ ¬ Body k n i ∧ @Host.addrOf M i = retOf s.data

end

public section

section
variable [M : Host] {k n : Nat}

theorem index_eq {i j : Nat} (hi : 0 < Host.layout.size i) (hj : 0 < Host.layout.size j) (h : Host.addrOf i = Host.addrOf j) : i = j := by
  have key : ∀ {i j : Nat}, 0 < Host.layout.size i → i < j → Host.exe.sizeBefore i < Host.exe.sizeBefore j := fun {i j} hi hl ↦ by
    cases hd : Host.prog[i]? with
    | none =>
      unfold Kraken.Layout.size at hi
      rw [hd] at hi
      exact absurd hi (Nat.lt_irrefl 0)
    | some d =>
      have h1 := Kraken.Executable.sizeBefore_succ (e := Host.exe) (n := i) (c := { directive := d, size := Host.layout.size i }) (by rw [Host.exe_getElem?, hd]; rfl)
      have h2 := Kraken.Executable.sizeBefore_mono (e := Host.exe) (j := i + 1) (k := j) hl
      dsimp only at h1
      omega
  have h0 := Host.addr_determines_offset i j h
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · exact absurd h0 (Nat.ne_of_lt (key hi hl))
  · exact hl
  · exact absurd h0.symm (Nat.ne_of_lt (key hj hl))

theorem off_body : ∀ i d, (@Host.prog (M.mask (Body k n)))[i]? = some d → 0 < @Kraken.Layout.size _ _ (@Host.prog (M.mask (Body k n))) (@Host.layout (M.mask (Body k n))) i →
    Entry M k n (@Host.addrOf (M.mask (Body k n)) i) → IsData d := by
  rintro i d hd hz ⟨j, hj, hz', e⟩
  rw [show (M.mask (Body k n)).layout.size i = _ from mask_size i] at hz
  rw [mask_addrOf] at e
  obtain rfl := index_eq hz' hz e
  rw [show (M.mask (Body k n)).prog[j]? = _ from maskProg_getElem? j] at hd
  obtain ⟨d', -, rfl⟩ := Option.map_eq_some_iff.1 hd
  unfold maskAt
  rw [ite_eq_left ⟨hj, hz⟩]
  trivial

theorem back_dead (s : MachineState) (h : ¬ Entry M k n (retOf s.data)) (u : MachineState) (hu : Back s u) : Dead (back M k n s) u := by
  obtain ⟨m, a⟩ := u
  obtain ⟨rfl, -⟩ : a = retOf s.data ∧ _ := hu
  intro Q hQ
  by_cases hk : ∃ i, i < Host.prog.length ∧ Host.addrOf i = retOf s.data ∧ 0 < Host.layout.size i
  · obtain ⟨i, hl, ha, hz⟩ := hk
    rw [← ha] at hQ
    exact absurd hQ (mask_stuck hl hz ⟨fun hb ↦ h ⟨i, hb, hz, ha⟩, ha⟩)
  · refine (@step_none (back M k n s) _ (fun i hl ha ↦ ?_) m _).2 rfl
    rw [show (back M k n s).layout.size i = _ from mask_size i]
    exact Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨i, lt_of_lt_of_eq hl maskProg_length, (mask_addrOf i).symm.trans ha, hz⟩

end

end

@[expose] public section

/-- **The program of `M` with the library beside it.** -/
@[instance_reducible] def beside (M : Host) (k n : Nat) : Host :=
  { M.mask (Body k n) with library := ofHost (M.mask (Body k n)) (back M k n) (Entry M k n) off_body fun s _ h u hu ↦ back_dead s h u hu }

end

public section

/-- A contract that the library's run meets on each host `back M k n s` holds beside the program. -/
theorem beside_spec {M : Host} {k n : Nat} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hE : Entry M k n entry)
    (h : ∀ s, @NativeRustcX64.Spec (back M k n s) entry P Q) : @LibRun.Spec (beside M k n) entry P Q :=
  have key := spec_ofHost (K := M.mask (Body k n)) (H := back M k n) (E := Entry M k n) (off := off_body) (away := fun s _ h u hu ↦ back_dead s h u hu) hE h
  key

section
variable [M : Host] {N : Names} {k B S : Nat} (hp : NativeRustcX64.Placed (libcOf N) k) (hdf : DfKept)
include hp

theorem back_placed (s : MachineState) : @NativeRustcX64.Placed (back M k (libcOf N).length s) (libcOf N) k :=
  hp.mask fun i hi _ h ↦ h.1 ⟨Nat.le_add_right _ _, by omega⟩

/-- A function's label in the library is at one of the library's addresses. -/
theorem label_entry {j : Nat} {l : Label} {i : Instr} (h : (libcOf N)[j]? = some (.label l)) (h' : (libcOf N)[j + 1]? = some (.instr i)) :
    Entry M k (libcOf N).length (Kraken.label! l) := by
  have hl := (List.getElem?_eq_some_iff.1 h').1
  have g : ∀ {j d}, (libcOf N)[j]? = some d → Host.prog[k + j]? = some d := fun {j d} h ↦
    (List.isInfixAt_iff_getElem?.1 hp.1 j (List.getElem?_eq_some_iff.1 h).1).trans ((List.getElem?_eq_getElem _).symm.trans h)
  have h1 := g h
  have h2 := g h'
  refine ⟨k + (j + 1), ⟨Nat.le_add_right _ _, by omega⟩, ?_, ?_⟩
  · unfold Kraken.Layout.size
    rw [h2]
    exact Host.layout.instrSize_pos _
  · rw [hp.label h, ← Nat.add_assoc, Host.addrOf_succ h1]
    have : Host.layout.size (k + j) = 0 := by
      unfold Kraken.Layout.size
      rw [h1]
    rw [this]
    exact Int64.add_zero _

include hdf

/-- **`malloc`'s contract beside the program.** -/
theorem malloc_beside : @LibRun.MallocSpec (beside M k (libcOf N).length) (wrt B) S := by
  intro σ
  refine beside_spec ?_ fun s ↦ ?_
  · rw [show @instLabelsOfHost (beside M k (libcOf N).length) = @instLabelsOfHost M from mask_labels]
    exact label_entry hp (in_libc (i := 73) rfl).cons.1 (in_libc (i := 73) rfl).cons.2.cons.1
  · have h : @ProverAsm.Runtime.MallocSpec (back M k (libcOf N).length s) (wrt B) S := @malloc_spec (back M k (libcOf N).length s) _ _ _ _ (back_placed hp s) hdf.mask
    unfold ProverAsm.Runtime.MallocSpec at h
    rw [show @instLabelsOfHost (back M k (libcOf N).length s) = @instLabelsOfHost M from mask_labels] at h
    rw [show @instLabelsOfHost (beside M k (libcOf N).length) = @instLabelsOfHost M from mask_labels]
    exact h σ

/-- **`posix_memalign`'s contract beside the program.** -/
theorem memalign_beside : @LibRun.PosixMemalignSpec (beside M k (libcOf N).length) (wrt B) S := by
  intro σ
  refine beside_spec ?_ fun s ↦ ?_
  · rw [show @instLabelsOfHost (beside M k (libcOf N).length) = @instLabelsOfHost M from mask_labels]
    exact label_entry hp (in_libc (i := 41) rfl).cons.1 (in_libc (i := 41) rfl).cons.2.cons.1
  · have h : @ProverAsm.Runtime.PosixMemalignSpec (back M k (libcOf N).length s) (wrt B) S := @posixMemalign_spec (back M k (libcOf N).length s) _ _ _ _ (back_placed hp s) hdf.mask
    unfold ProverAsm.Runtime.PosixMemalignSpec at h
    rw [show @instLabelsOfHost (back M k (libcOf N).length s) = @instLabelsOfHost M from mask_labels] at h
    rw [show @instLabelsOfHost (beside M k (libcOf N).length) = @instLabelsOfHost M from mask_labels]
    exact h σ

/-- **`__rust_alloc` beside the library**: its own instructions walked in the program, the two calls answered in one step each. `hq`: its code is not in the library's place. -/
theorem rust_alloc_beside {q : Nat} (hc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code q)
    (hq : ∀ i < ProverX64V3Clmul.Isa.RustcRustAlloc.code.length, ¬ Body k (libcOf N).length (q + i)) (hS : 16 ≤ S) :
    @LibRun.RustAllocSpec (beside M k (libcOf N).length) (wrt B) S :=
  @LibRun.RustAlloc.rust_alloc_spec (beside M k (libcOf N).length) q (hc.mask fun i hi _ ↦ hq i hi) (wrt B) S (S - 16) (malloc_beside hp hdf) (memalign_beside hp hdf) (by omega)

end

end

end ProverAsm.Runtime.LibcWitness.MallocStep

#guard_axioms ProverAsm.Runtime.LibcWitness.MallocStep.rust_alloc_beside
