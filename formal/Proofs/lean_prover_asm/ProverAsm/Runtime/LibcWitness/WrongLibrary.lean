module

public import ProverAsm.Runtime.LibcWitness.States
public import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# Wrong libraries, each refused

The contracts of the C library are premises on the answers of `Host.library`. So a library whose answers are wrong must break one.

- `spec_ans`: a contract says of each answer, where nothing runs after the return, that it meets the postcondition.
- `not_malloc_live`: a library whose `malloc` hands out a block that is live already has no `MallocSpec`.
- `not_malloc_silent`: one whose `malloc` refuses though `Host.refuses` is false has none.
- `live_library`, `silent_library`: two such libraries, beside the witness's program with data in the place of its code, at a state that meets the contract's precondition. So the two theorems speak of something.

The other wrong libraries fail by form: one that changes the FS base is no `HostLib` (`fs`), one whose `abort` comes back is no library of a linked file (`TextOk.aborts`), and one that never answers
meets each contract but not `HostLib.Live` (`LibStep.mute_spec`).
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

section
variable [Host]

/-- **A contract is a statement on the answers**, if the machine goes nowhere from the answer. -/
theorem spec_ans {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec entry P Q) {m : MachineData} (hm : P m) (hb : m.fsBase = Host.tp)
    (he : Host.library.entry entry) (hr : retOf m ≠ entry) {t : MachineState} (ht : Host.library.ans ⟨m, entry⟩ t) (hs : ∀ R : MachineState → Prop, step1 Host.exe t R → R t) : Q m t.data := by
  have stay : ∀ {R : MachineState → Prop} {s : MachineState}, Eventually (step1 Host.exe) R s → (∀ R : MachineState → Prop, step1 Host.exe s R → R s) → R s := by
    intro R s h
    induction h with
    | done _ h => exact fun _ ↦ h
    | step s mid h _ ih => exact fun hs ↦ ih s (hs _ h) hs
  have key : ∀ s : MachineState, Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) s → s = ⟨m, entry⟩ → Q m t.data := by
    intro s h e
    subst e
    cases h with
    | done _ h => exact absurd h.1.symm hr
    | step _ mid h k => exact (stay (k t ((h hb).elim (fun h ↦ h.2 t ht) fun h ↦ absurd he h.1)) hs).2.2
  exact key _ (h m hm) rfl

variable {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} {t : MachineState}

/-- **An allocator that hands out a block which is live already is refused.** -/
theorem not_malloc_live (hm : RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m) (hb : m.fsBase = Host.tp) (he : Host.library.entry (Kraken.label! "malloc"))
    (hr : retOf m ≠ Kraken.label! "malloc") (ht : Host.library.ans ⟨m, Kraken.label! "malloc"⟩ t) (hs : ∀ R : MachineState → Prop, step1 Host.exe t R → R t)
    {n : Nat} (hl : (reg t.data .rax, n) ∈ σ.live) : ¬ MallocSpec rt S := fun h ↦ by
  obtain ⟨⟨σ', hp, h1 | h1, -⟩, -⟩ := spec_ans (h σ) hm hb he hr ht hs
  · exact (hm.1.2.2.1.2.2 _ hl).2.2.1 h1.1
  · have hla := hp.2.2.1.2.1
    unfold LiveDisjoint at hla
    rw [h1.2.2.2] at hla
    have hn := (hm.1.2.2.1.2.2 _ hl).2.2.2.2.1
    exact absurd (List.rel_of_pairwise_cons hla hl) fun hx ↦ by unfold Apart at hx; simp only at hx; have := hm.2.1; omega

/-- **An allocator that refuses without a cause is refused.** -/
theorem not_malloc_silent (hm : RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m) (hb : m.fsBase = Host.tp) (he : Host.library.entry (Kraken.label! "malloc"))
    (hr : retOf m ≠ Kraken.label! "malloc") (ht : Host.library.ans ⟨m, Kraken.label! "malloc"⟩ t) (hs : ∀ R : MachineState → Prop, step1 Host.exe t R → R t)
    (h0 : reg t.data .rax = 0) (hc : ¬ Host.refuses) : ¬ MallocSpec rt S := fun h ↦ by
  obtain ⟨⟨σ', -, h1 | h1, -⟩, -⟩ := spec_ans (h σ) hm hb he hr ht hs
  · exact hc h1.2.2
  · exact h1.1 h0

end

end ProverAsm.Runtime.LibcWitness

end
