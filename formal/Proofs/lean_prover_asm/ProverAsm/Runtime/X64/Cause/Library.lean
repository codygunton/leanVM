module

public import ProverAsm.Runtime.X64.Cause.SecondHost
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# The allocator's contracts at the host of one execution

- `AllocAnswers rt S`: what each answer of `malloc`, `calloc`, `realloc` and `posix_memalign` is: the postconditions of `MallocSpec` and the others, with no word on the cause of a null answer. It is a premise on the real library.
- `Refused s t`: `t` is the return of a request for memory at `s` that got none.
- **`AllocAnswers.second`**: at the host without the refused requests, but where `why` holds, the four contracts hold as they stand, with `Host.refuses` for `why`.

`Spec` alone does not go over. It says that the call comes to a return with its postcondition in the end, and the first answer may be another state: then the null answer that it speaks of is no answer of the library, and nothing takes it away.
-/

namespace ProverAsm.Runtime.Cause

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (BackFrom)

@[expose] public section

/-- **A request for memory at `st`**, of more than zero bytes, with arguments that the contracts take. -/
def AsksMemory [Kraken.Labels] (st : MachineState) : Prop :=
  (st.pc = Kraken.label! "malloc" ∧ 0 < (reg st.data .rdi).toNat) ∨ (st.pc = Kraken.label! "realloc" ∧ 0 < (reg st.data .rsi).toNat) ∨
  (st.pc = Kraken.label! "calloc" ∧ 0 < (reg st.data .rdi).toNat ∧ 0 < (reg st.data .rsi).toNat) ∨
  (st.pc = Kraken.label! "posix_memalign" ∧ (∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k) ∧ 0 < (reg st.data .rdx).toNat)

/-- **The request at `a` got no memory**, `b` its return: `posix_memalign` returns an error number in EAX, each other function the null pointer. -/
def GotNone [Kraken.Labels] (a b : MachineState) : Prop :=
  (a.pc ≠ Kraken.label! "posix_memalign" ∧ reg b.data .rax = 0#64) ∨ (a.pc = Kraken.label! "posix_memalign" ∧ (reg b.data .rax).setWidth 32 ≠ 0#32)

/-- **`t` is the return of a request at `s` that got no memory.** -/
def Refused [Kraken.Labels] (s t : MachineState) : Prop := AsksMemory s ∧ BackFrom s.data t ∧ GotNone s t

/-- **The library's four functions that give memory**: entries of the library, and what each of their answers is. -/
structure AllocAnswers [Host] (rt : Runtime) (S : Nat) : Prop where
  entries : ∀ l ∈ (["malloc", "calloc", "realloc", "posix_memalign"] : List Label), Host.library.entry (Kraken.label! l)
  apart : ∀ l ∈ (["malloc", "calloc", "realloc"] : List Label), Kraken.label! l ≠ Kraken.label! "posix_memalign"
  malloc : ∀ σ, Answers (Kraken.label! "malloc") (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
  calloc : ∀ σ, Answers (Kraken.label! "calloc") (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m)
    (fun m m' ↦ CallocPost rt S σ m m' ∧ m'.df = false)
  realloc : ∀ σ n0, Answers (Kraken.label! "realloc")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rsi).toNat ∧ CallRule m)
    (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false)
  memalign : ∀ σ, Answers (Kraken.label! "posix_memalign") (fun m ↦ PosixMemalignPre rt S σ m ∧ CallRule m) (fun m m' ↦ PosixMemalignPost rt S σ m m' ∧ m'.df = false)

/-- **Each answer of `__cxa_thread_atexit_impl`** is its return, as `CxaThreadAtexitSpec` says, or the end of the process at `abort`, on a stack below the call's. -/
structure RecordAnswers [Host] (rt : Runtime) (S : Nat) : Prop where
  entry : Host.library.entry (Kraken.label! "__cxa_thread_atexit_impl")
  ans : ∀ σ m, RtPre rt S σ m → CallRule m → reg m .rdx = (Kraken.label! dsoHandleWordLabel).toBitVec → m.fsBase = Host.tp → ∀ t, Host.library.ans ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩ t →
    (t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧
      (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m t.data ∧ σ'.live = σ.live ∧ HoleKept m t.data) ∧ (reg t.data .rax).setWidth 32 = 0#32 ∧ t.data.df = false) ∨
      (LibAbort t ∧ (rspOf t.data).toNat < (rspOf m).toNat)

/-- **The process ended at `t`, as the C library had no memory for a destructor's record**: the call at `s` is answered with `abort`. -/
def RecordRefused [Kraken.Labels] (s t : MachineState) : Prop := s.pc = Kraken.label! "__cxa_thread_atexit_impl" ∧ LibAbort t

/-- The code is at a handler for a failed allocation. -/
def AtHandler [Kraken.Labels] (st : MachineState) : Prop := st.pc = Kraken.label! handleAllocErrorLabel ∨ (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0)

/-- **A dispatch to the thread pool ended at a handler for a failed allocation**: the call of `drain` at `s` is answered with it. The request can be another thread's. -/
def DispatchFailed [Kraken.Labels] (s t : MachineState) : Prop := s.pc = Kraken.label! drainLabel ∧ (AtHandler t ∨ LibAbort t)

/-- **The answer `t` to the call at `s` tells of a request for memory that got none**: the request `s` itself, the library's own for a destructor's record, or one in a dispatch that stopped. -/
def Failed [Kraken.Labels] (s t : MachineState) : Prop := Refused s t ∨ RecordRefused s t ∨ DispatchFailed s t

/-- **Between its places `i` and `j` the execution `r` asked for memory and got none.** The library answers in one step, so the answer is the next place. -/
def NoMemory [Kraken.Labels] (r : Nat → MachineState) (i j : Nat) : Prop := ∃ a, i ≤ a ∧ a < j ∧ Refused (r a) (r (a + 1))

/-- **The causes of a failure at the place `j`**, for a call that `r` entered at `i`: a request of `r` itself got no memory; or the library answered with `abort` in a call that records a destructor; or a dispatch to the pool stopped.
The case of a dispatch (`DispatchFailed`) says only that the process ended at a handler in this `drain`. That a request of a claim got no memory is not said: it comes with the theorem on the threads. -/
def NoMemoryOr [Kraken.Labels] (r : Nat → MachineState) (i j : Nat) : Prop :=
  NoMemory r i j ∨ (∃ a, i ≤ a ∧ a < j ∧ RecordRefused (r a) (r (a + 1))) ∨ ∃ a, i ≤ a ∧ a < j ∧ DispatchFailed (r a) (r (a + 1))

end

public section

variable {K : Host} {B : Int64 → Prop} {rt : Runtime} {S : Nat} {no : MachineState → MachineState → Prop} {why : Prop}

/-- **The allocator's contracts at the second host.** `hno`: among the answers that it has no more is each refused request, or `why` holds. -/
theorem AllocAnswers.second (h : @AllocAnswers K rt S) (hno : ∀ s t, @Refused (@instLabelsOfHost K) s t → ¬ no s t → why) :
    @MallocSpec (K.second B no why) rt S ∧ @CallocSpec (K.second B no why) rt S ∧ @ReallocSpec (K.second B no why) rt S ∧ @PosixMemalignSpec (K.second B no why) rt S := by
  obtain ⟨h0, ha, h1, h2, h3, h4⟩ := h
  unfold MallocSpec CallocSpec ReallocSpec PosixMemalignSpec
  rw [second_labels]
  refine ⟨fun σ ↦ @Answers.spec (K.second B no why) _ _ _ (h0 "malloc" (by simp)) ((h1 σ).second fun m t hP hn hp hs h ↦ ?_), fun σ ↦ @Answers.spec (K.second B no why) _ _ _ (h0 "calloc" (by simp)) ((h2 σ).second fun m t hP hn hp hs h ↦ ?_),
    fun σ n ↦ @Answers.spec (K.second B no why) _ _ _ (h0 "realloc" (by simp)) ((h3 σ n).second fun m t hP hn hp hs h ↦ ?_), fun σ ↦ @Answers.spec (K.second B no why) _ _ _ (h0 "posix_memalign" (by simp)) ((h4 σ).second fun m t hP hn hp hs h ↦ ?_)⟩
  · obtain ⟨⟨σ', g1, g2, g3⟩, g4⟩ := h
    exact ⟨⟨σ', g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, hno _ _ ⟨.inl ⟨rfl, hP.2.1⟩, ⟨hp, hs⟩, .inl ⟨ha _ (by simp), g.1⟩⟩ hn⟩, g3⟩, g4⟩
  · obtain ⟨⟨σ', ⟨g1, g2, g3⟩, g5⟩, g4⟩ := h
    exact ⟨⟨σ', ⟨g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, hno _ _ ⟨.inr (.inr (.inl ⟨rfl, Nat.pos_of_mul_pos_right hP.2.1, Nat.pos_of_mul_pos_left hP.2.1⟩)), ⟨hp, hs⟩, .inl ⟨ha _ (by simp), g.1⟩⟩ hn⟩, g3⟩, g5⟩, g4⟩
  · obtain ⟨⟨σ', g1, g3⟩, g4⟩ := h
    exact ⟨⟨σ', g1.imp_left fun g ↦ ⟨g.1, g.2.1, g.2.2, hno _ _ ⟨.inr (.inl ⟨rfl, hP.2.2.2.2.2.1⟩), ⟨hp, hs⟩, .inl ⟨ha _ (by simp), g.1⟩⟩ hn⟩, g3⟩, g4⟩
  · obtain ⟨⟨σ', g1, g3⟩, g4⟩ := h
    exact ⟨⟨σ', g1.imp_right fun g ↦ ⟨g.1, g.2.1, g.2.2.1, hno _ _ ⟨.inr (.inr (.inr ⟨rfl, hP.1.2.1, hP.1.2.2.2.2.2.2⟩)), ⟨hp, hs⟩, .inr ⟨rfl, g.1⟩⟩ hn⟩, g3⟩, g4⟩

/-- **`__cxa_thread_atexit_impl`'s contract at the second host**, with its end `DtorNoMemory` and the cause in it. -/
theorem RecordAnswers.second (h : @RecordAnswers K rt S) (hno : ∀ s t, @RecordRefused (@instLabelsOfHost K) s t → ¬ no s t → why) : @CxaThreadAtexitSpec (K.second B no why) rt S := by
  unfold CxaThreadAtexitSpec DtorNoMemory
  rw [second_labels]
  exact fun σ m h1 h2 h3 ↦ eventually_weaken _ _ _ _ (fun t h ↦ h.imp_right fun h ↦ ⟨h.1.1, h.1.2, h.2⟩) (answers_or_second h.entry (h.ans σ m h1 h2 h3) fun t h ↦ hno _ _ ⟨rfl, h.1⟩)

/-- **The other contracts of the C library at the second host**, from the same ones at the program with data at `B`. They name no cause. -/
theorem libc_second {tb : BitVec 64} (h : letI : Host := K.mask (@AtBad K B); MemcpySpec rt S ∧ MemmoveSpec rt S ∧ MemsetSpec rt S ∧ BcmpSpec S ∧ FreeSpec rt S ∧ FutexWakeSpec S ∧ TlsGetAddrSpec rt S tb ∧ PltJmp "__tls_get_addr" ∧ Log10Spec rt S) :
    letI : Host := K.second B no why; MemcpySpec rt S ∧ MemmoveSpec rt S ∧ MemsetSpec rt S ∧ BcmpSpec S ∧ FreeSpec rt S ∧ FutexWakeSpec S ∧ TlsGetAddrSpec rt S tb ∧ PltJmp "__tls_get_addr" ∧ Log10Spec rt S :=
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  ⟨fun m hm ↦ run_second (h1 m hm), fun m hm ↦ run_second (h2 m hm), fun m hm ↦ run_second (h3 m hm), fun m hm ↦ run_second (h4 m hm), fun σ n m hm ↦ run_second (h5 σ n m hm),
    fun m hm ↦ run_second (h6 m hm), fun σ m hm ↦ run_second (h7 σ m hm), fun m hm ↦ run_second (h8 m hm), fun m hm ↦ run_second (h9 m hm)⟩

end

end ProverAsm.Runtime.Cause

#guard_axioms ProverAsm.Runtime.Cause.AllocAnswers.second
#guard_axioms ProverAsm.Runtime.Cause.RecordAnswers.second
#guard_axioms ProverAsm.Runtime.Cause.libc_second
