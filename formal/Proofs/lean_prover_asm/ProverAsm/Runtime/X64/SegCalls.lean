module

public import ProverAsm.Runtime.Realize
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The calls of the runtime that end a segment, one form for each kind

`RtCallIn` is a call of any of five functions of the C library. A run that counts the heap's room must know which one it
is, as only an allocation takes room.

- `QuietIn`: a call of `__tls_get_addr` or of `__cxa_thread_atexit_impl`, which allocates nothing.
- `AlignedIn`: a call of `posix_memalign` with its alignment and its size.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A call of `__tls_get_addr` or of `__cxa_thread_atexit_impl`** that ends a segment: `RtCallIn` for these two, the return alone. -/
def QuietIn [Host] (rt : Runtime) (tb : BitVec 64) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  let m := st.data
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "__tls_get_addr@PLT" ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧
    NoWrap (reg m .rdi) 16 ∧ CallRule m ∧
    (∀ q, scratchRet m S q ∨ InRange (reg m .rdi) 16 q → Rd q) ∧
    (∀ q, scratchRet m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧
      m'.df = false) m st' → post st') ∨
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "__cxa_thread_atexit_impl" ∧ RtPre rt S σ m ∧ CallRule m ∧
    reg m .rdx = addrOf dsoHandleWordLabel ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      HoleKept m m') ∧ m'.df = false) m st' → post st')

/-- **A call of `posix_memalign`** that ends a segment, for `n` bytes at the alignment `2 ^ k`. -/
def AlignedIn [Host] (rt : Runtime) (k n : Nat) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  let m := st.data
  (reg m .rsi).toNat = 2 ^ k ∧ (reg m .rdx).toNat = n ∧
    ∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "posix_memalign" ∧ PosixMemalignPre rt S σ m ∧ CallRule m ∧
      (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧ (∀ q, InRange (reg m .rdi) 8 q → Wr q) ∧
      ∀ st', RetOf (fun m m' ↦ PosixMemalignPost rt S σ m m' Host.refuses ∧ m'.df = false) m st' → post st'

end

public section

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {Rd Wr : BitVec 64 → Prop} {st : MachineState}
  {P P' : MachineState → Prop} {k n : Nat}

theorem QuietIn.call {stop : MachineState → Prop} (hs : ∀ st', LibAbort st' → stop st') (h : QuietIn rt tb Rd Wr st P) : RtCallIn rt tb Rd Wr stop st P :=
  h.imp_right fun ⟨S, σ, h1, h2, h3, h4, hd, h5, h⟩ ↦ .inl ⟨S, σ, h1, h2, h3, h4, hd, h5, fun st' ⟨a, b, c, _, d⟩ ↦ h st' ⟨a, b, c, d⟩, fun st' h _ ↦ hs st' h⟩

theorem AlignedIn.call {stop : MachineState → Prop} (h : AlignedIn rt k n Rd Wr st P) : RtCallIn rt tb Rd Wr stop st P := .inr (.inr (.inl h.2.2))

theorem QuietIn.mono (hP : ∀ st', P st' → P' st') (h : QuietIn rt tb Rd Wr st P) : QuietIn rt tb Rd Wr st P' := by
  rcases h with ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ | ⟨S, σ, h1, h2, h3, h4, hd, h5, h⟩
  · exact .inl ⟨S, σ, h1, h2, h3, h4, h5, h6, h7, h8, fun st' h' ↦ hP _ (h st' h')⟩
  · exact .inr ⟨S, σ, h1, h2, h3, h4, hd, h5, fun st' h' ↦ hP _ (h st' h')⟩

theorem AlignedIn.mono (hP : ∀ st', P st' → P' st') (h : AlignedIn rt k n Rd Wr st P) :
    AlignedIn rt k n Rd Wr st P' := by
  obtain ⟨a, b, S, σ, h1, h2, h3, h4, h5, h6, h⟩ := h
  exact ⟨a, b, S, σ, h1, h2, h3, h4, h5, h6, fun st' h' ↦ hP _ (h st' h')⟩

end

end

end ProverAsm.Runtime
