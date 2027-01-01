module

public import ProverAsm.Runtime.X64.Cause.Library
public import Bridge.ProverAsm.Statement.Prove
import ProverAsm.Heavy

/-!
# A function that can fail, and the cause of its failure in an execution

`EndsOr`: what a proof of a function says on every host: it comes back with its postcondition, or is at a handler for a failed allocation, or comes to a state of `E`; a bad result and the handler only if
`Host.refuses`. **`no_memory`**: in an execution of the function, a bad result and the handler come only after a refused request for memory, inside the call. The function is any one that has such a theorem.

`rustAlloc_ends`, `rustAlloc_no_memory`: `__rust_alloc`'s pinned code is one. Its null answer has a refused request of `malloc` or `posix_memalign` before it.
-/

namespace ProverAsm.Runtime.Cause

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.LibStep (Back)
open Kraken (Labels)

@[expose] public section

/-- **The code is at a handler for a failed allocation**, which ends the process. -/
def AtHandler [Labels] (st : MachineState) : Prop := AtAllocFailure st ∧ AbortStop st

/-- **A function of the prover, by its theorem on every host.** From its entry with `Pre` it comes back with `Post`, or is at a handler for a failed allocation, or comes to a state of `E`. Its result is `Bad` and the
handler is reached only if `Host.refuses`. `Leaf H E`: what its other callees say on the host, with the ends `E`. -/
def EndsOr (code : List Directive) (rt : Runtime) (S : Nat) (Pre : Labels → MachineState → Prop) (Post : Labels → MachineState → MachineState → Prop) (Bad : MachineState → MachineState → Prop)
    (Leaf : Host → (MachineState → Prop) → Prop) : Prop :=
  ∀ (H : Host) (k : Nat) (E : MachineState → Prop) (s : MachineState), @NativeRustcX64.Placed H code k → @Library H rt S → Leaf H E → s.pc = @Host.addrOf H k → Pre (@instLabelsOfHost H) s →
    Eventually (@Host.step H) (fun st ↦ (Back s st ∧ Post (@instLabelsOfHost H) s st ∧ (Bad s st → @Host.refuses H)) ∨ (@AtHandler (@instLabelsOfHost H) st ∧ @Host.refuses H) ∨ E st) s

/-- **The addresses where a function ends** that is entered at `s`: its return address and the handlers. -/
def EndOf [Labels] (s : MachineState) (a : Int64) : Prop := a = retOf s.data ∨ ∃ l ∈ allocFailureEntries, a = Kraken.label! l

end

public section

variable {K : Host} {code : List Directive} {rt : Runtime} {S : Nat} {Pre : Labels → MachineState → Prop} {Post : Labels → MachineState → MachineState → Prop} {Bad : MachineState → MachineState → Prop}
  {Leaf : Host → (MachineState → Prop) → Prop}

/-- **A bad result has a refused request before it.** In an execution `r` beside the library, a function that is entered at the place `i` comes back with its postcondition, and if its result is bad then a
request for memory inside the call was refused; or it is at a handler for a failed allocation, and a request inside the call was refused; or `r` comes to a place with `G`.

`hE`: the ends are no entries of the library. `hB`: they are not in the function's own code. `hl1`, `hl2`: the other callees at the second host, with the ends `G` of `r`. -/
theorem no_memory (T : EndsOr code rt S Pre Post Bad Leaf) {k : Nat} (hp : @NativeRustcX64.Placed K code k) (L : @Library K rt S) {r : Nat → MachineState} (hr : @Exec K r) {i : Nat} (hpc : (r i).pc = @Host.addrOf K k)
    (hpre : Pre (@instLabelsOfHost K) (r i)) (hE : ∀ a, @EndOf (@instLabelsOfHost K) (r i) a → ¬ (@Host.library K).entry a)
    (hB : ∀ n < code.length, 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) (k + n) → ¬ @EndOf (@instLabelsOfHost K) (r i) (@Host.addrOf K (k + n))) {G : Nat → Prop}
    (hl1 : Leaf (K.second (@EndOf (@instLabelsOfHost K) (r i)) (fun _ _ ↦ False) (@Host.refuses K)) (Comes r i G)) (hl2 : Leaf (K.second (@EndOf (@instLabelsOfHost K) (r i)) (@Refused (@instLabelsOfHost K)) False) (Comes r i G)) :
    (∃ j, i ≤ j ∧ ((Back (r i) (r j) ∧ Post (@instLabelsOfHost K) (r i) (r j) ∧ (Bad (r i) (r j) → @NoMemory (@instLabelsOfHost K) r i j)) ∨
      (@AtHandler (@instLabelsOfHost K) (r j) ∧ @NoMemory (@instLabelsOfHost K) r i j))) ∨ ∃ j, i ≤ j ∧ G j := by
  have t1 := T _ k _ (r i) (second_placed hp hB) L.masked hl1 (by rw [second_addrOf]; exact hpc) (by rw [second_labels]; exact hpre)
  have t2 := T _ k _ (r i) (second_placed hp hB) L.second hl2 (by rw [second_addrOf]; exact hpc) (by rw [second_labels]; exact hpre)
  rw [second_labels] at t1 t2
  let Ok : MachineState → Prop := fun st ↦ Back (r i) st ∧ Post (@instLabelsOfHost K) (r i) st ∧ ¬ Bad (r i) st
  let Fail : MachineState → Prop := fun st ↦ (Back (r i) st ∧ Post (@instLabelsOfHost K) (r i) st ∧ Bad (r i) st) ∨ @AtHandler (@instLabelsOfHost K) st
  have key := ends_with_cause hr hE (Ok := Ok) (Fail := Fail) (G := G) (fun _ h ↦ .inl h.1.1) (fun _ h ↦ h.elim (fun h ↦ .inl h.1.1) fun ⟨⟨l, hl, e⟩, _⟩ ↦ .inr ⟨l, hl, e⟩)
    (why := @Host.refuses K) (no := @Refused (@instLabelsOfHost K)) (eventually_weaken _ _ _ _ (fun st h ↦ ?_) t1) (eventually_weaken _ _ _ _ (fun st h ↦ ?_) t2)
  · rcases key with ⟨j, h1, -, h2 | ⟨h2, a, h3, h4, -, h5⟩⟩ | h
    · exact .inl ⟨j, h1, .inl ⟨h2.1, h2.2.1, fun h ↦ absurd h h2.2.2⟩⟩
    · have hn : @NoMemory (@instLabelsOfHost K) r i j := ⟨a, a + 1, h3, Nat.lt_succ_self a, h4, h5⟩
      exact .inl ⟨j, h1, h2.elim (fun h ↦ .inl ⟨h.1, h.2.1, fun _ ↦ hn⟩) fun h ↦ .inr ⟨h, hn⟩⟩
    · exact .inr h
  · rcases h with ⟨h1, h2, -⟩ | ⟨h, -⟩ | h
    · by_cases hb : Bad (r i) st
      · exact .inr (.inl (.inl ⟨h1, h2, hb⟩))
      · exact .inl ⟨h1, h2, hb⟩
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr h)
  · rcases h with ⟨h1, h2, h3⟩ | ⟨-, h⟩ | h
    · exact .inl ⟨h1, h2, h3⟩
    · exact h.elim
    · exact .inr h

/-! ## `__rust_alloc` -/

/-- What a caller of `__rust_alloc` keeps, with the runtime at `σ`. -/
@[expose] def RustAllocPre (rt : Runtime) (S : Nat) (σ : RtState) (lb : Labels) (s : MachineState) : Prop :=
  @RtPre lb rt S σ s.data ∧ 0 < (reg s.data .rdi).toNat ∧ PowTwo (reg s.data .rsi).toNat ∧ CallRule s.data

/-- What `__rust_alloc` gives: a block of the size and the alignment, or the null pointer. -/
@[expose] def RustAllocPost (rt : Runtime) (S : Nat) (σ : RtState) (lb : Labels) (s st : MachineState) : Prop :=
  (∃ σ', @Allocated lb rt S σ σ' s.data st.data (reg st.data .rax) (reg s.data .rdi).toNat fun p ↦ p.toNat % (reg s.data .rsi).toNat = 0) ∧ st.data.df = false

/-- **`__rust_alloc`'s pinned code is such a function**: its bad result is the null pointer, and it comes to no handler. It calls `posix_memalign` with `S` bytes of stack and `malloc` with 16 more. -/
theorem rustAlloc_ends (σ : RtState) : EndsOr ProverX64V3Clmul.Isa.RustcRustAlloc.code rt S (RustAllocPre rt (S + 16) σ) (RustAllocPost rt (S + 16) σ) (fun _ st ↦ reg st.data .rax = 0) fun H _ ↦ @Library H rt (S + 16) := by
  intro H k E s hp L L' hpc hpre
  have h := @LibRun.RustAlloc.rust_alloc_why H k hp rt (S + 16) S (@Host.refuses H) (fun σ ↦ (L'.malloc σ).spec (L'.entries _ (by simp))) (fun σ ↦ (L.memalign σ).spec (L.entries _ (by simp))) (Nat.le_refl _) σ s.data hpre
  rw [show @Kraken.Labels.label! (@instLabelsOfHost H) rustAllocLabel = @Host.addrOf H k from hp.label (j := 0) rfl, ← hpc] at h
  exact eventually_weaken _ _ _ _ (fun st ⟨h1, h2, h3, h4⟩ ↦ .inl ⟨⟨h1, h2⟩, h3, h4⟩) h

/-- **The null answer of `__rust_alloc` has a refused request before it**, in each execution beside a library that meets the four contracts. No premise speaks of a cause. -/
theorem rustAlloc_no_memory {k : Nat} (hp : @NativeRustcX64.Placed K ProverX64V3Clmul.Isa.RustcRustAlloc.code k) (L : @Library K rt S) (L' : @Library K rt (S + 16)) {r : Nat → MachineState} (hr : @Exec K r) {i : Nat} {σ : RtState}
    (hpc : (r i).pc = @Host.addrOf K k) (hpre : RustAllocPre rt (S + 16) σ (@instLabelsOfHost K) (r i)) (hE : ∀ a, @EndOf (@instLabelsOfHost K) (r i) a → ¬ (@Host.library K).entry a)
    (hB : ∀ n < ProverX64V3Clmul.Isa.RustcRustAlloc.code.length, 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) (k + n) → ¬ @EndOf (@instLabelsOfHost K) (r i) (@Host.addrOf K (k + n))) :
    ∃ j, i ≤ j ∧ ((Back (r i) (r j) ∧ RustAllocPost rt (S + 16) σ (@instLabelsOfHost K) (r i) (r j) ∧ (reg (r j).data .rax = 0 → @NoMemory (@instLabelsOfHost K) r i j)) ∨
      (@AtHandler (@instLabelsOfHost K) (r j) ∧ @NoMemory (@instLabelsOfHost K) r i j)) :=
  (no_memory (rustAlloc_ends σ) hp L hr hpc hpre hE hB (G := fun _ ↦ False) L'.masked L'.second).elim id fun ⟨_, _, h⟩ ↦ h.elim

end

end ProverAsm.Runtime.Cause

#guard_axioms ProverAsm.Runtime.Cause.no_memory
#guard_axioms ProverAsm.Runtime.Cause.rustAlloc_no_memory
