module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-! # Parts of lane A's machine, on the held line

HELD DRAFT, not approved. `RtCallInW`, `FreeInW` and `SegEndW` are lane A's (`Runtime/Pool.lean` and `Runtime/Machine.lean`
of its version 2), copied so that a pool worker's start can be stated before that text lands here. Differences: the
held `Runtime` has no `budget`, so it is the parameter `B`; the calls and the end of a segment that a start does not use
(`posix_memalign`, `malloc`, `realloc`) are left out. At the merge this file goes, and `B` becomes `rt.budget`.
On the union with rc14 the three names end in `W`, since the statement has its own: a draft's stopgap, until the worker's proofs use
`Runtime/Machine.lean`. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A call of the C library's runtime functions, taken as one step**, by a claim that runs on the thread whose block
of thread-local storage is at `tb`. These functions have no machine proof: `__tls_get_addr` (the step starts at its
procedure linkage table entry, `PltJmp`; no code of the claim may read its GOT slot) and `__cxa_thread_atexit_impl`
(the tail call of `std`'s `register`). Each is called at its entry as its runtime contract asks, and every return that
the contract allows reaches `post`. Its stack and return address, and the caller's bytes that its contract names (the
16-byte `tls_index`), are within `Rd` and `Wr`; its accesses to the runtime's memory and to unmapped memory are the
runtime's. That a call accesses only its region is trusted (`TCB-runtime.md`, the x86-TSO item). -/
def RtCallInW [Kraken.Labels] (rt : Runtime) (B : Nat) (tb : BitVec 64) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  let m := st.data
  (∃ S σ, B ≤ S ∧ st.pc = Kraken.label! "__tls_get_addr@PLT" ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧
    NoWrap (reg m .rdi) 16 ∧ m.df = false ∧
    (∀ q, scratchRet m S q ∨ InRange (reg m .rdi) 16 q → Rd q) ∧
    (∀ q, scratchRet m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧
      m'.df = false) m st' → post st') ∨
  (∃ S σ, B ≤ S ∧ st.pc = Kraken.label! "__cxa_thread_atexit_impl" ∧ RtPre rt S σ m ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      HoleKept m m') ∧ m'.df = false) m st' → post st')

/-- **A call of `free` that ends a segment**: at its entry, as `FreeSpec` asks, its stack and the block within `Rd`
and `Wr`; every return the contract allows reaches `post`, which takes the bytes freed: from the call on they are
not the claim's. -/
def FreeInW [Kraken.Labels] (rt : Runtime) (B : Nat) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : (BitVec 64 → Prop) → MachineState → Prop) : Prop :=
  let m := st.data
  ∃ S σ n, B ≤ S ∧ st.pc = Kraken.label! "free" ∧ FreePre rt S σ n m ∧ m.df = false ∧
    (∀ q, scratchRet m S q ∨ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false) m st' →
      post (fun q ↦ reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) st'

/-- **The end of a segment** at `st`, of a claim with the footprint `Rd`, `Wr`, the others' being `oR`, `oW`, and
`Sh` the bytes it may share: the next boundary, given the bytes freed, meets `G`, and is

- here (a cut), or
- after an atomic instruction (`AtomicAt`) on a naturally aligned word that no other claim may write, and that no other
  claim may read unless the instruction only reads it, or
- after a call of `Once::call` that may also touch the bytes `X` (the `Once` word, and the words its initializer
  writes): no other claim may write them, and when the initializer runs no other claim may read them, or
- after a call of `free`, which gives a block back.

A cut is no synchronization, and needs none: the state before the cut and the state after it both have no race, and
another claim's code runs in both of them. A plain access to a word that another claim may touch is never an end. -/
def SegEndW [Kraken.Labels] (exe : Executable) (rt : Runtime) (B : Nat) (Rd Wr oR oW Sh : BitVec 64 → Prop)
    (st : MachineState) (G : (BitVec 64 → Prop) → MachineState → Prop) : Prop :=
  G (fun _ ↦ False) st ∨
  (∃ a, AlignedWords [a] ∧ (∀ q, InRange a.1 a.2 q → Sh q ∧ ¬ oW q) ∧ AtomicAt exe [a] st ∧
    (((∀ q, InRange a.1 a.2 q → ¬ oR q) ∧ step1 exe st (G fun _ ↦ False)) ∨
      step1In exe (fun q ↦ Rd q ∨ InRange a.1 a.2 q) Wr st (G fun _ ↦ False))) ∨
  (∃ X : BitVec 64 → Prop, (∀ q, X q → Sh q ∧ ¬ oW q) ∧
    (WordAt st.data.dmem (reg st.data .rdi) 4 3 → ∀ q, X q → ¬ oR q) ∧
    OnceCallIn exe rt (fun q ↦ Rd q ∨ X q) (fun q ↦ Wr q ∨ X q) st (G fun _ ↦ False)) ∨
  FreeInW rt B Rd Wr st G

end

end ProverAsm.Runtime
