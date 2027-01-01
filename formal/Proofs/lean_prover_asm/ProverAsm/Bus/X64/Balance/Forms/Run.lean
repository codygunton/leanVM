module

public import ProverAsm.Bus.X64.Balance.Forms.StepE
public import ProverAsm.Bus.X64.Balance.Forms.Ends
public import ProverAsm.Heavy

/-!
# `prove_balance`'s forms: the whole part

From the start (`cS`, 3467, `PS`) the run reaches a refused allocation of the function (`BalanceRefused`) or the sides loop's head (`cD 0`, 4805) with `PD`:
the claims' `Vec` empty and the three sides' forms finished (`forms_run`), putting the steps together side by side
and table by table. A refused allocation is a call of `malloc` or `__rust_alloc` that answered `0`: each step that ends in such a call gives the answer (`CallAnswered`), each null test that
goes to a failure entry gives that the answer was `0` (`stop_cM`, `stop_cA`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

omit [Host] in
theorem mallocs_mem {s : Nat} (hs : s < 3) : ((mallocRets.getD s 0 - 1, "malloc@GOTPCREL") : Nat × Label) ∈
    (callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "") :=
  formAllocs_calls _ (by interval_cases s <;> decide)

omit [Host] in
theorem rusts_mem {s t : Nat} (hs : s < 3) (ht : t < 6) : (((allocRets.getD s []).getD t 0 - 1, rustAllocLabel) : Nat × Label) ∈
    (callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "") :=
  formAllocs_calls _ (by interval_cases s <;> interval_cases t <;> decide)

/-- **A refused `malloc(432)`**: the answer `0` at side `s`'s `cM`, the run then on to the failure entry. -/
theorem stop_cM (hf : ∃ calls, leafJobAllocs calls) {s : Nat} (hs : s < 3) {s0 st st2 : MachineState}
    (hpc : st.pc = Host.addrOf (k + (cM s).i)) (ans : CallAnswered "malloc" s0 st (reg st.data .rax)) (hz : reg st.data .rax = 0)
    (hr : Reaches st st2) (he : RefusedExit st2) : BalanceRefused k s0 st2 :=
  balance_lib (mallocs_mem hs) allocOf_malloc hf ans hz (by
    rw [show (cM s).i = mallocRets.getD s 0 from rfl] at hpc
    rw [hpc, Nat.sub_add_cancel (by interval_cases s <;> decide)]) hr he

/-- **A refused `__rust_alloc`**: the answer `0` at table `t` of side `s`'s `cA`, the run then on to the failure entry. -/
theorem stop_cA (hf : ∃ calls, leafJobAllocs calls) {s t : Nat} (hs : s < 3) (ht : t < 6) {s0 st st2 : MachineState}
    (hpc : st.pc = Host.addrOf (k + (cA s t).i)) (ans : CallAnswered rustAllocLabel s0 st (reg st.data .rax)) (hz : reg st.data .rax = 0)
    (hr : Reaches st st2) (he : RefusedExit st2) : BalanceRefused k s0 st2 :=
  balance_lib (rusts_mem hs ht) allocOf_rust hf ans hz (by
    rw [show (cA s t).i = (allocRets.getD s []).getD t 0 from rfl] at hpc
    rw [hpc, Nat.sub_add_cancel (by interval_cases s <;> interval_cases t <;> decide)]) hr he

/-- **The forms' part**: from `cS` with `PS`, with the allocators' and `memset`'s contracts on `Sr` bytes of stack
below the frame and `alignD`'s facts (`halign`), the run reaches a refused allocation of the function (from `s0`, which reaches the start) or `cD 0` with `PD`. -/
theorem forms_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hral : RustAllocSpec rt Sr) (hset : MemsetSpec rt Sr)
    (hSr : Sr + fsz ≤ S) (halign : ∀ {c : Cut2} {g : Nat → BitVec 64} {d : MachineData},
      (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) →
      ∀ q ∈ alignD, (q.1.eval (c.envAt k g d)).toNat < q.2)
    (h : BalanceInputs rt S σ0 a m0) (hf : ∃ calls, leafJobAllocs calls) {s0 : MachineState} {g : Nat → BitVec 64} {st : MachineState}
    (hr : Reaches s0 st) (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) cS (PS rt σ0 m0 a X) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => BalanceRefused k s0 st ∨
      ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cD 0) (PD rt S σ0 m0 a X) g st (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  let R : MachineState → Prop := fun st => BalanceRefused k s0 st ∨
    ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cD 0) (PD rt S σ0 m0 a X) g st (rtRel σ0.own)
  have ez25 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 2 5) (PZ rt S σ0 m0 a X 2 5) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun _ hA => (step_cZ25 hp halign h hS hA).mono fun _ ⟨g, h⟩ => .inr ⟨g, h⟩
  have ea25 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 2 5) (PA rt S σ0 m0 a X 2 5) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA25 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez25 (ans.reaches.trans hr2) h
  have ez24 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 2 4) (PZ rt S σ0 m0 a X 2 4) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ24 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea25 (ans.pre hr) h
  have ea24 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 2 4) (PA rt S σ0 m0 a X 2 4) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA24 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez24 (ans.reaches.trans hr2) h
  have ez23 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 2 3) (PZ rt S σ0 m0 a X 2 3) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ23 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea24 (ans.pre hr) h
  have ea23 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 2 3) (PA rt S σ0 m0 a X 2 3) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA23 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez23 (ans.reaches.trans hr2) h
  have ez22 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 2 2) (PZ rt S σ0 m0 a X 2 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ22 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea23 (ans.pre hr) h
  have ea22 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 2 2) (PA rt S σ0 m0 a X 2 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA22 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez22 (ans.reaches.trans hr2) h
  have ez21 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 2 1) (PZ rt S σ0 m0 a X 2 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ21 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea22 (ans.pre hr) h
  have ea21 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 2 1) (PA rt S σ0 m0 a X 2 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA21 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez21 (ans.reaches.trans hr2) h
  have ez20 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 2 0) (PZ rt S σ0 m0 a X 2 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ20 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea21 (ans.pre hr) h
  have ea20 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 2 0) (PA rt S σ0 m0 a X 2 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA20 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez20 (ans.reaches.trans hr2) h
  have eb2 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cB 2) (PB rt S σ0 m0 a X 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cB2 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea20 (ans.pre hr) h
  have em2 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered "malloc" s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cM 2) (PM rt S σ0 m0 a X 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cM2 hp h hS hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cM hf (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => eb2 (ans.reaches.trans hr2) h
  have ez15 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 1 5) (PZ rt S σ0 m0 a X 1 5) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ15 hp hmal hSr h hA).bind fun _ ⟨_, h, ans⟩ => em2 (ans.pre hr) h
  have ea15 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 1 5) (PA rt S σ0 m0 a X 1 5) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA15 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez15 (ans.reaches.trans hr2) h
  have ez14 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 1 4) (PZ rt S σ0 m0 a X 1 4) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ14 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea15 (ans.pre hr) h
  have ea14 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 1 4) (PA rt S σ0 m0 a X 1 4) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA14 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez14 (ans.reaches.trans hr2) h
  have ez13 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 1 3) (PZ rt S σ0 m0 a X 1 3) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ13 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea14 (ans.pre hr) h
  have ea13 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 1 3) (PA rt S σ0 m0 a X 1 3) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA13 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez13 (ans.reaches.trans hr2) h
  have ez12 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 1 2) (PZ rt S σ0 m0 a X 1 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ12 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea13 (ans.pre hr) h
  have ea12 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 1 2) (PA rt S σ0 m0 a X 1 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA12 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez12 (ans.reaches.trans hr2) h
  have ez11 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 1 1) (PZ rt S σ0 m0 a X 1 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ11 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea12 (ans.pre hr) h
  have ea11 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 1 1) (PA rt S σ0 m0 a X 1 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA11 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez11 (ans.reaches.trans hr2) h
  have ez10 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 1 0) (PZ rt S σ0 m0 a X 1 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ10 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea11 (ans.pre hr) h
  have ea10 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 1 0) (PA rt S σ0 m0 a X 1 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA10 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez10 (ans.reaches.trans hr2) h
  have eb1 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cB 1) (PB rt S σ0 m0 a X 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cB1 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea10 (ans.pre hr) h
  have em1 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered "malloc" s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cM 1) (PM rt S σ0 m0 a X 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cM1 hp h hS hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cM hf (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => eb1 (ans.reaches.trans hr2) h
  have ez05 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 0 5) (PZ rt S σ0 m0 a X 0 5) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ05 hp hmal hSr h hA).bind fun _ ⟨_, h, ans⟩ => em1 (ans.pre hr) h
  have ea05 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 0 5) (PA rt S σ0 m0 a X 0 5) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA05 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez05 (ans.reaches.trans hr2) h
  have ez04 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 0 4) (PZ rt S σ0 m0 a X 0 4) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ04 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea05 (ans.pre hr) h
  have ea04 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 0 4) (PA rt S σ0 m0 a X 0 4) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA04 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez04 (ans.reaches.trans hr2) h
  have ez03 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 0 3) (PZ rt S σ0 m0 a X 0 3) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ03 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea04 (ans.pre hr) h
  have ea03 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 0 3) (PA rt S σ0 m0 a X 0 3) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA03 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez03 (ans.reaches.trans hr2) h
  have ez02 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 0 2) (PZ rt S σ0 m0 a X 0 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ02 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea03 (ans.pre hr) h
  have ea02 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 0 2) (PA rt S σ0 m0 a X 0 2) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA02 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez02 (ans.reaches.trans hr2) h
  have ez01 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 0 1) (PZ rt S σ0 m0 a X 0 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ01 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea02 (ans.pre hr) h
  have ea01 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 0 1) (PA rt S σ0 m0 a X 0 1) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA01 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez01 (ans.reaches.trans hr2) h
  have ez00 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cZ 0 0) (PZ rt S σ0 m0 a X 0 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cZ00 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea01 (ans.pre hr) h
  have ea00 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered rustAllocLabel s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA 0 0) (PA rt S σ0 m0 a X 0 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cA00 hp hset hSr h hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cA hf (by decide) (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => ez00 (ans.reaches.trans hr2) h
  have eb0 : ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cB 0) (PB rt S σ0 m0 a X 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun hr hA => (step_cB0 hp hral hSr h hA).bind fun _ ⟨_, h, ans⟩ => ea00 (ans.pre hr) h
  have em0 : ∀ {g : Nat → BitVec 64} {st : MachineState}, CallAnswered "malloc" s0 st (reg st.data .rax) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cM 0) (PM rt S σ0 m0 a X 0) g st (rtRel σ0.own) → Eventually (step1 Host.exe) R st :=
    fun ans hA => (eventually_reaches (step_cM0 hp h hS hA)).bind fun _ ⟨hx, hr2⟩ =>
      hx.elim (fun ⟨he, r2, hz⟩ => .done _ (.inl (stop_cM hf (by decide) hA.pc ans hz r2 he)))
        fun ⟨_, h⟩ => eb0 (ans.reaches.trans hr2) h
  exact (step_cS hp hmal hSr h hA).bind fun _ ⟨_, h, ans⟩ => em0 (ans.pre hr) h

end

#guard_axioms forms_run

end

end ProverAsm.Bus.X64.Balance.Forms
