module

public import ProverAsm.Runtime.X64.Cause.SecondHost
public import Bridge.ProverAsm.Statement.Prove
import ProverAsm.Heavy

/-!
# The contracts of the library at the second host

`Library rt S`: what each answer of `malloc`, `calloc`, `realloc` and `posix_memalign` is, with the cause in the arm of a refused request: `Host.refuses`.

- `Refused s t`, `NoMemory r i j`: a request at `s` that got no memory, with its return `t`; and one in the execution `r` from `i` to `j`. These are the words of the closed end statement of `leanvm_prover_execute`.
- **`Library.second`**: the second host without these answers meets the four contracts with `False` for the cause. So there a request is never refused.
-/

namespace ProverAsm.Runtime.Cause

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open Kraken (Labels)

@[expose] public section

/-- **The code is at a request for memory**, entered with the arguments that the contracts of the C library ask for. -/
def AsksMemory [Labels] (st : MachineState) : Prop :=
  (st.pc = Kraken.label! "malloc" ∧ 0 < (reg st.data .rdi).toNat) ∨ (st.pc = Kraken.label! "realloc" ∧ 0 < (reg st.data .rsi).toNat) ∨
  (st.pc = Kraken.label! "calloc" ∧ 0 < (reg st.data .rdi).toNat ∧ 0 < (reg st.data .rsi).toNat) ∨
  (st.pc = Kraken.label! "posix_memalign" ∧ (∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k) ∧ 0 < (reg st.data .rdx).toNat)

/-- **The request at `a` got no memory**, `b` its return: `posix_memalign` returns an error number in EAX, each other function the null pointer. -/
def GotNone [Labels] (a b : MachineState) : Prop :=
  (a.pc ≠ Kraken.label! "posix_memalign" ∧ reg b.data .rax = 0) ∨ (a.pc = Kraken.label! "posix_memalign" ∧ (reg b.data .rax).setWidth 32 ≠ 0)

/-- **`t` is the return of a request at `s` that got no memory.** -/
def Refused [Labels] (s t : MachineState) : Prop := AsksMemory s ∧ LibStep.Back s t ∧ GotNone s t

/-- **Between its places `i` and `j` the execution `r` asked for memory and got none.** -/
def NoMemory [Labels] (r : Nat → MachineState) (i j : Nat) : Prop := ∃ a b, i ≤ a ∧ a < b ∧ b ≤ j ∧ Refused (r a) (r b)

section
variable [Labels] (rt : Runtime) (S : Nat) (σ : RtState)

/-- What the callers of `malloc` keep. -/
def MallocP (m : MachineData) : Prop := RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m

/-- What `malloc` answers, as its contract says, and the cause `why` of a null answer. -/
def MallocQ (why : Prop) (m m' : MachineData) : Prop :=
  (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false ∧ (reg m' .rax = 0 → why)

/-- What the callers of `calloc` keep. -/
def CallocP (m : MachineData) : Prop := RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m

/-- What `calloc` answers. -/
def CallocQ (why : Prop) (m m' : MachineData) : Prop := CallocPost rt S σ m m' ∧ m'.df = false ∧ (reg m' .rax = 0 → why)

/-- What the callers of `realloc` keep. -/
def ReallocP (n0 : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧ NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
    0 < (reg m .rsi).toNat ∧ CallRule m

/-- What `realloc` answers. -/
def ReallocQ (why : Prop) (n0 : Nat) (m m' : MachineData) : Prop :=
  let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
  (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
    (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
      MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
      σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false ∧ (q = 0 → why)

/-- What the callers of `posix_memalign` keep. -/
def MemalignP (m : MachineData) : Prop := PosixMemalignPre rt S σ m ∧ CallRule m

/-- What `posix_memalign` answers. -/
def MemalignQ (why : Prop) (m m' : MachineData) : Prop := PosixMemalignPost rt S σ m m' ∧ m'.df = false ∧ ((reg m' .rax).setWidth 32 ≠ 0 → why)

end

/-- **The library's four functions that give memory**: entries of the library, and what each of their answers is. A request is refused only if `Host.refuses`. -/
structure Library [Host] (rt : Runtime) (S : Nat) : Prop where
  entries : ∀ l ∈ (["malloc", "calloc", "realloc", "posix_memalign"] : List Label), Host.library.entry (Kraken.label! l)
  apart : ∀ l ∈ (["malloc", "calloc", "realloc"] : List Label), Kraken.label! l ≠ Kraken.label! "posix_memalign"
  malloc : ∀ σ, Answers (Kraken.label! "malloc") (MallocP rt S σ) (MallocQ rt S σ Host.refuses)
  calloc : ∀ σ, Answers (Kraken.label! "calloc") (CallocP rt S σ) (CallocQ rt S σ Host.refuses)
  realloc : ∀ σ n0, Answers (Kraken.label! "realloc") (ReallocP rt S σ n0) (ReallocQ rt S σ Host.refuses n0)
  memalign : ∀ σ, Answers (Kraken.label! "posix_memalign") (MemalignP rt S σ) (MemalignQ rt S σ Host.refuses)

end

public section

section
variable {K : Host} {B : Int64 → Prop} {rt : Runtime} {S : Nat}

/-- **The contracts at the second host with all answers**: the same. -/
theorem Library.masked (h : @Library K rt S) : @Library (K.second B (fun _ _ ↦ False) (@Host.refuses K)) rt S := by
  obtain ⟨h0, ha, h1, h2, h3, h4⟩ := h
  refine @Library.mk (K.second B (fun _ _ ↦ False) (@Host.refuses K)) rt S ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [second_labels]
  · exact h0
  · exact ha
  · exact fun σ ↦ (h1 σ).second fun _ _ _ _ _ _ h ↦ h
  · exact fun σ ↦ (h2 σ).second fun _ _ _ _ _ _ h ↦ h
  · exact fun σ n ↦ (h3 σ n).second fun _ _ _ _ _ _ h ↦ h
  · exact fun σ ↦ (h4 σ).second fun _ _ _ _ _ _ h ↦ h

/-- **The contracts at the second host without a refused request**: the cause is `False`. -/
theorem Library.second (h : @Library K rt S) : @Library (K.second B (@Refused (@instLabelsOfHost K)) False) rt S := by
  obtain ⟨h0, ha, h1, h2, h3, h4⟩ := h
  refine @Library.mk (K.second B (@Refused (@instLabelsOfHost K)) False) rt S ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [second_labels]
  · exact h0
  · exact ha
  · exact fun σ ↦ (h1 σ).second fun _ _ hP hn hp hs h ↦ ⟨h.1, h.2.1, fun h0 ↦ hn ⟨.inl ⟨rfl, hP.2.1⟩, ⟨hp, hs⟩, .inl ⟨ha _ (by simp), h0⟩⟩⟩
  · exact fun σ ↦ (h2 σ).second fun _ _ hP hn hp hs h ↦ ⟨h.1, h.2.1, fun h0 ↦ hn ⟨.inr (.inr (.inl ⟨rfl, Nat.pos_of_mul_pos_right hP.2.1, Nat.pos_of_mul_pos_left hP.2.1⟩)), ⟨hp, hs⟩, .inl ⟨ha _ (by simp), h0⟩⟩⟩
  · exact fun σ n ↦ (h3 σ n).second fun _ _ hP hn hp hs h ↦ ⟨h.1, h.2.1, fun h0 ↦ hn ⟨.inr (.inl ⟨rfl, hP.2.2.2.2.2.1⟩), ⟨hp, hs⟩, .inl ⟨ha _ (by simp), h0⟩⟩⟩
  · exact fun σ ↦ (h4 σ).second fun _ _ hP hn hp hs h ↦ ⟨h.1, h.2.1, fun h0 ↦ hn ⟨.inr (.inr (.inr ⟨rfl, hP.1.2.1, hP.1.2.2.2.2.2.2⟩)), ⟨hp, hs⟩, .inr ⟨rfl, h0⟩⟩⟩

end

end

end ProverAsm.Runtime.Cause

#guard_axioms ProverAsm.Runtime.Cause.Library.second
