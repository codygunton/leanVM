module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverAsm.Runtime.X64.CallRule

/-!
# The C library's contracts that a callee takes of its run (x86-64)

`MallocFn`, `FreeFn`, `MemcpyFn`, `MemmoveFn`, `MemsetFn`: `RunCfg.Ok`'s contracts, by name, for a runtime `rt`; `RunCfg.Ok.mallocFn`, ... give them at the
run's own. `RunCfg.FnOr`: a contract with `S` bytes of the run's stack whose run may stop in `Stp`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **A contract with `S` bytes of stack** under the run `E`, whose run may stop in `Stp`. -/
def RunCfg.FnOr [Host] (E : RunCfg) (Stp : MachineState → Prop) (S : Nat) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m ∧ E.OnStk S m → Eventually E.tr
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

/-- What a call at `m` with `S` bytes of stack may write: the runtime's bytes, its stack, `X`, bytes not mapped. -/
def CallW (σ : RtState) (S : Nat) (m : MachineData) (X : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  σ.own q ∨ scratch m S q ∨ X q ∨ (m.dmem.get? q).isNone

/-- **Nothing that a call at `m` may write becomes frozen** while the call writes only that. -/
def Thaw (E : RunCfg) (σ : RtState) (S : Nat) (m : MachineData) (X : BitVec 64 → Prop) : Prop :=
  ∀ d, SameOutside m.dmem d (CallW σ S m X) → ∀ q, CallW σ S m X q → ¬ E.Frozen d q

/-- `malloc`. -/
def MallocFn [Host] (E : RunCfg) (rt : Runtime) (S : Nat) (σ : RtState) : Prop :=
  E.Fn S (Kraken.label! "malloc") (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false)

/-- `free` of a live block. -/
def FreeFn [Host] (E : RunCfg) (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) : Prop :=
  E.Fn S (Kraken.label! "free")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧ CallRule m ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ E.Frozen m.dmem q)
    (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false)

/-- `memcpy`. -/
def MemcpyFn [Host] (E : RunCfg) (S : Nat) : Prop :=
  E.Fn S (Kraken.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m S ∧ DataRule E.rt (CopyMem S m) m) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- `memmove`. -/
def MemmoveFn [Host] (E : RunCfg) (S : Nat) : Prop :=
  E.Fn S (Kraken.label! "memmove")
    (fun m ↦ (MemmovePre S m ∧ DataRule E.rt (CopyMem S m) m) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false)

/-- `memset`. -/
def MemsetFn [Host] (E : RunCfg) (S : Nat) : Prop :=
  E.Fn S (Kraken.label! "memset")
    (fun m ↦ (MemsetPre m ∧ StackOk m S ∧ DataRule E.rt (CopyMem S m) m) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

end

public section

variable [Host] {E : RunCfg}

omit [Host] in
/-- **The premise of a callee's call**, which writes no more than its caller may. -/
theorem Thaw.call {σ σ1 : RtState} {S S1 : Nat} {m m1 : MachineData} {X X1 : BitVec 64 → Prop} (h : Thaw E σ S m X)
    (hs : SameOutside m.dmem m1.dmem (CallW σ S m X)) (hsub : ∀ q, CallW σ1 S1 m1 X1 q → CallW σ S m X q) : Thaw E σ1 S1 m1 X1 :=
  fun d hd q hq ↦ h d (fun p hp ↦ (hd p fun h ↦ hp (hsub p h)).trans (hs p hp)) q (hsub q hq)

/-! `SpecR` forms, as a call leaf takes them (`At2.callR`). -/

theorem MallocFn.spec {rt : Runtime} {S : Nat} {σ : RtState} (h : MallocFn E rt S σ) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "malloc")
    (fun m ↦ (RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m) ∧ E.OnStk S m)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false) := h

theorem FreeFn.spec {rt : Runtime} {S n : Nat} {σ : RtState} (h : FreeFn E rt S σ n) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "free")
    (fun m ↦ (RtPre rt S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧ CallRule m ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ E.Frozen m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false) := h

theorem MemcpyFn.spec {S : Nat} (h : MemcpyFn E S) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "memcpy")
    (fun m ↦ ((MemcpyPre m ∧ StackOk m S ∧ DataRule E.rt (CopyMem S m) m) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) := h

theorem MemmoveFn.spec {S : Nat} (h : MemmoveFn E S) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "memmove")
    (fun m ↦ ((MemmovePre S m ∧ DataRule E.rt (CopyMem S m) m) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false) := h

theorem MemsetFn.spec {S : Nat} (h : MemsetFn E S) : NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! "memset")
    (fun m ↦ ((MemsetPre m ∧ StackOk m S ∧ DataRule E.rt (CopyMem S m) m) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q) ∧ E.OnStk S m)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) := h

theorem RunCfg.Ok.mallocFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) (σ : RtState) : MallocFn E E.rt S σ := h.malloc S hS σ
theorem RunCfg.Ok.freeFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) (σ : RtState) (n : Nat) : FreeFn E E.rt S σ n := h.free S hS σ n
theorem RunCfg.Ok.memcpyFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) : MemcpyFn E S := h.memcpy S hS
theorem RunCfg.Ok.memmoveFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) : MemmoveFn E S := h.memmove S hS
theorem RunCfg.Ok.memsetFn (h : E.Ok) {S : Nat} (hS : E.rt.budget ≤ S) : MemsetFn E S := h.memset S hS

end

end ProverAsm.Runtime
