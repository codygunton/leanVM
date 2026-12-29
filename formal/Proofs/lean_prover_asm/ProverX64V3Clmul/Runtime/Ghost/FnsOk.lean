module

public import ProverX64V3Clmul.Runtime.Ghost.FnsDef
public import ProverX64V3Clmul.Runtime.Ghost.CfgOk

/-!
# The C library's contracts that a callee takes of its run (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.Ghost.Fns`: `MallocFn`, `FreeFn`, `MemcpyFn`, `MemmoveFn`, `MemsetFn`, the
contracts of `RunCfg.Ok` by name, and `RunCfg.FnOr`, a contract whose run may stop.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A contract with `S` bytes of stack** under the run `E`, whose run may stop in `Stp`. -/
def RunCfg.FnOr [Host] (E : RunCfg) (Stp : MachineState → Prop) (S : Nat) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m ∧ E.OnStk S m → Eventually E.tr
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

/-- `malloc`. -/
def MallocFn [Host] (E : RunCfg) (rt : Runtime) (S : Nat) (σ : RtState) : Prop :=
  E.Fn S (Kraken.label! "malloc") (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) ∧
      m'.df = false)

/-- `free` of a live block. -/
def FreeFn [Host] (E : RunCfg) (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) : Prop :=
  E.Fn S (Kraken.label! "free")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n,
      ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧ m.df = false ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ E.Frozen m.dmem q)
    (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false)

/-- `memcpy`. -/
def MemcpyFn [Host] (E : RunCfg) (S : Nat) : Prop :=
  E.Fn S (Kraken.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m S ∧ m.df = false) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q →
      E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- `memmove`. -/
def MemmoveFn [Host] (E : RunCfg) (S : Nat) : Prop :=
  E.Fn S (Kraken.label! "memmove")
    (fun m ↦ (MemmovePre S m ∧ m.df = false) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false)

/-- `memset`. -/
def MemsetFn [Host] (E : RunCfg) (S : Nat) : Prop :=
  E.Fn S (Kraken.label! "memset")
    (fun m ↦ (MemsetPre m ∧ StackOk m S ∧ m.df = false) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q →
      E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

end

public section

variable [Host] {E : RunCfg}

theorem MallocFn.spec {rt : Runtime} {S : Nat} {σ : RtState} (h : MallocFn E rt S σ) :
    NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "malloc")
    (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false) ∧ E.OnStk S m)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) ∧
      m'.df = false) := h

theorem FreeFn.spec {rt : Runtime} {S n : Nat} {σ : RtState} (h : FreeFn E rt S σ n) :
    NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "free")
    (fun m ↦ (RtPre rt S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n,
      ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧ m.df = false ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ E.Frozen m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false) := h

theorem MemcpyFn.spec {S : Nat} (h : MemcpyFn E S) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "memcpy")
    (fun m ↦ ((MemcpyPre m ∧ StackOk m S ∧ m.df = false) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q →
      E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) := h

theorem MemmoveFn.spec {S : Nat} (h : MemmoveFn E S) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "memmove")
    (fun m ↦ ((MemmovePre S m ∧ m.df = false) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false) := h

theorem MemsetFn.spec {S : Nat} (h : MemsetFn E S) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "memset")
    (fun m ↦ ((MemsetPre m ∧ StackOk m S ∧ m.df = false) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q →
      E.Wr m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) := h

theorem RunCfg.Ok.mallocFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) (σ : RtState) : MallocFn E E.rt S σ :=
    h.malloc S hS σ

theorem RunCfg.Ok.freeFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) (σ : RtState) (n : Nat) : FreeFn E E.rt S σ n :=
    h.free S hS σ n

theorem RunCfg.Ok.memcpyFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) : MemcpyFn E S := h.memcpy S hS

theorem RunCfg.Ok.memmoveFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) : MemmoveFn E S := h.memmove S hS

theorem RunCfg.Ok.memsetFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) : MemsetFn E S := h.memset S hS

end

end ProverAsm.Runtime
