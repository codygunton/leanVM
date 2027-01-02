module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverAsm.Runtime.X64.Cause.Library
public import ProverAsm.Runtime.X64.MaskedCall
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# The C library's answers, and its contracts where an address is not passed (x86-64)

A contract (`Spec`) says what a call comes to in the end. It does not say what the library's first answer is, nor through which addresses the run goes. Two uses need more:

- the cause of a failure in one execution (`Runtime/X64/Cause`): the refused request has to be a step of this execution;
- the first arrival at an address `a`, such as a call's return address (`Runtime/FirstArrival.lean`): the contracts are needed at the host with data at `a` (`Host.mask`).

Both come from one premise on the C library, **`LibraryAnswers`**: a call of it is one step, to its return, as its contract says. Then it holds its contracts at each host with data at other addresses than its entries.

`RuntimeContracts` has more than the C library: the setups of `TOPOLOGY` and `POOL`, and `drain`. They are the prover's own code, and a run of them passes many addresses. **`SetupsPass`** is what is needed of them at the masked host. `Once::call` is proved from its placed code.

**`runtime_mask`**, `libDf_mask`: these premises give `RuntimeContracts` and `LibDf` at the masked host.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Cause

@[expose] public section

/-- **Each answer of the C library to a call is the call's return, as the contract of the function says**, with `S` bytes of stack.

- `alloc`: the four functions that give memory. `cause`: if such a request got none, then `Host.refuses`;
- `record`: `__cxa_thread_atexit_impl` returns, or the process ends at `abort`, where the library has no memory for the record;
- the other functions: entries of the library, and what each of their answers is.

It is an assumption on the C library, as its contracts are. `RuntimeContracts` does not give it. It is asked only of calls in the thread of `Host.tp`, from states that the contract takes. That a call has an answer is not asked: that is `HostLib.Live`.
The linkage table's entry of `__tls_get_addr` is not here: it is code of the linked file. -/
structure LibraryAnswers [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop where
  alloc : AllocAnswers rt S
  record : RecordAnswers rt S
  cause : ∀ s t, Host.library.ans s t → Refused s t ∨ RecordRefused s t → Host.refuses
  entries : ∀ l ∈ (["memcpy", "memmove", "memset", "bcmp", "free", "syscall", "__tls_get_addr", "log10"] : List Kraken.Label), Host.library.entry (Kraken.label! l)
  memcpy : Answers (Kraken.label! "memcpy") (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m) fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false
  memmove : Answers (Kraken.label! "memmove") (fun m ↦ MemmovePre S m ∧ DataRule rt (CopyMem S m) m) fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false
  memset : Answers (Kraken.label! "memset") (fun m ↦ MemsetPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m) fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false
  bcmp : Answers (Kraken.label! "bcmp") (fun m ↦ BcmpPre S m ∧ CallRule m) fun m m' ↦ BcmpPost S m m' ∧ m'.df = false
  free : ∀ σ n, Answers (Kraken.label! "free") (fun m ↦ FreePre rt S σ n m ∧ CallRule m) fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false
  wake : Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S m ∧ CallRule m) fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false
  tls : ∀ σ, Answers (Kraken.label! "__tls_get_addr") (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧ CallRule m)
    fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧ m'.df = false
  log10 : Answers (Kraken.label! "log10") (fun m ↦ StackOk m S ∧ CallRule m ∧ 0 < m.zmms.zmm0.toNat % 2 ^ 64 ∧ m.zmms.zmm0.toNat % 2 ^ 64 < 2 ^ 63 ∧ rt.DataOk (scratchRet m S) m.dmem) (NoEffectPost S)

/-- **The pool's own code passes no address of `B`**: the contracts of the two setups and of `drain` hold also at the host with data at `B`. Of the setups also that they return with the direction flag clear.

The setups' parts are proved for the prover's exits from their placed code (`Shim/P08/ExitSetups.lean`). `drain`'s is open there, as `ThreadsPassNoExit`. -/
structure SetupsPass [H : Host] (B : Int64 → Prop) (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  topology : @TopologyInitSpec (H.mask (AtBad B)) rt S tb
  pool : @PoolInitSpec (H.mask (AtBad B)) rt S tb off
  drain : ∀ S', S ≤ S' → S' ≤ Sw → @DrainSpec (H.mask (AtBad B)) rt S' cell off
  topologyFlag : @Topo.TopologyInitDfIn (H.mask (AtBad B)) (@TopologyInitEnd (H.mask (AtBad B)) (@AtStop (@instLabelsOfHost (H.mask (AtBad B))))) rt S tb
  poolFlag : @PoolInitEnds (H.mask (AtBad B)) rt S tb off

end

public section

section
variable {K : Host} {B : Int64 → Prop} {rt : Runtime} {S Sw off : Nat} {tb cell : BitVec 64}

/-- A run of the library without the answers that it does not give is one of the library. -/
private theorem run_first {P : MachineState → Prop} {s : MachineState}
    (h : Eventually (@NativeRustcX64.step1 (K.second B (fun s t ↦ ¬ K.library.ans s t) K.refuses) (@Host.exe (K.second B (fun s t ↦ ¬ K.library.ans s t) K.refuses))) P s) :
    Eventually (@NativeRustcX64.step1 (K.mask (@AtBad K B)) (@Host.exe (K.mask (@AtBad K B)))) P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih => exact .step _ mid (fun hb ↦ (h hb).imp_left fun h ↦ ⟨h.1, fun t ht ↦ h.2 t ⟨ht, not_not_intro ht⟩⟩) ih

/-- A contract on the answers, at the host with data at `B`. -/
private theorem answers_mask {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (he : K.library.entry e) (h : @Answers K e P Q) : @Spec (K.mask (@AtBad K B)) e P Q :=
  @Answers.spec (K.mask (@AtBad K B)) _ _ _ he h

/-- **The C library's contracts at the host with data at `B`.** `hp`: the linkage table's entry passes no address of `B`. -/
theorem LibraryAnswers.mask (L : @LibraryAnswers K rt S tb) (hp : @PltJmp (K.mask (@AtBad K B)) "__tls_get_addr") :
    letI : Host := K.mask (@AtBad K B); MemcpySpec rt S ∧ MemmoveSpec rt S ∧ MemsetSpec rt S ∧ BcmpSpecDf S ∧ MallocSpec rt S ∧ CallocSpec rt S ∧ ReallocSpec rt S ∧ PosixMemalignSpec rt S ∧ FreeSpec rt S ∧ FutexWakeSpec S ∧ TlsGetAddrSpec rt S tb ∧
      PltJmp "__tls_get_addr" ∧ Log10Spec rt S ∧ CxaThreadAtexitSpec rt S := by
  have why : ∀ {s t : MachineState}, ¬ ¬ K.library.ans s t → K.library.ans s t := fun h ↦ Classical.not_not.1 h
  obtain ⟨m1, m2, m3, m4⟩ := L.alloc.second (B := B) (no := fun s t ↦ ¬ K.library.ans s t) (why := K.refuses) fun s t h hn ↦ L.cause s t (why hn) (.inl h)
  have c := L.record.second (B := B) (no := fun s t ↦ ¬ K.library.ans s t) (why := K.refuses) fun s t h hn ↦ L.cause s t (why hn) (.inr h)
  refine ⟨?_, ?_, ?_, ?_, fun σ m hm ↦ run_first (m1 σ m hm), fun σ m hm ↦ run_first (m2 σ m hm), fun σ n m hm ↦ run_first (m3 σ n m hm), fun σ m hm ↦ run_first (m4 σ m hm), ?_, ?_, ?_, hp, ?_,
    ?_⟩
  · unfold MemcpySpec; rw [mask_inst]; exact answers_mask (L.entries _ (by simp)) L.memcpy
  · unfold MemmoveSpec; rw [mask_inst]; exact answers_mask (L.entries _ (by simp)) L.memmove
  · unfold MemsetSpec; rw [mask_inst]; exact answers_mask (L.entries _ (by simp)) L.memset
  · unfold BcmpSpecDf; rw [mask_inst]; exact answers_mask (L.entries _ (by simp)) L.bcmp
  · unfold FreeSpec; rw [mask_inst]; exact fun σ n ↦ answers_mask (L.entries _ (by simp)) (L.free σ n)
  · unfold FutexWakeSpec; rw [mask_inst]; exact answers_mask (L.entries _ (by simp)) L.wake
  · unfold TlsGetAddrSpec; rw [mask_inst]; exact fun σ ↦ answers_mask (L.entries _ (by simp)) (L.tls σ)
  · unfold Log10Spec; rw [mask_inst]; exact answers_mask (L.entries _ (by simp)) L.log10
  · unfold CxaThreadAtexitSpec DtorNoMemory at c ⊢
    rw [second_labels] at c
    rw [mask_inst]
    exact fun σ m h1 h2 h3 ↦ eventually_weaken _ _ _ _ (fun t ↦ Or.imp_right fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (run_first (c σ m h1 h2 h3))

/-- **The runtime's contracts at the host with data at `B`**, from those at the first host, the library's answers, and what the pool's code passes. `hO`: `Once::call` has no instruction at an address of `B`. -/
theorem runtime_mask (C : @RuntimeContracts K rt S Sw tb cell off) (L : @LibraryAnswers K rt S tb) (hp : @PltJmp (K.mask (@AtBad K B)) "__tls_get_addr") (T : @SetupsPass K B rt S Sw tb cell off) (hw : S ≤ Sw)
    (hO : ∃ k, @NativeRustcX64.Placed (K.mask (@AtBad K B)) ProverX64V3Clmul.Isa.OnceCall.code k) : @RuntimeContracts (K.mask (@AtBad K B)) rt S Sw tb cell off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := L.mask (B := B) hp
  obtain ⟨⟨f1, f2, -⟩, -⟩ := C
  obtain ⟨k, hk⟩ := hO
  have once : ∀ S', @OnceCallSpec (K.mask (@AtBad K B)) rt S' := by
    let _ := K.mask (@AtBad K B)
    exact fun _ ↦ ProverAsm.Runtime.OnceWalk.onceCall_spec hk
  have bc : @BcmpSpec (K.mask (@AtBad K B)) S := fun m hm ↦ eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (h4 m hm)
  refine ⟨⟨?_, ?_, h1, h2, h3, bc, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, T.topology, T.pool, T.drain S (Nat.le_refl _) hw, once S⟩, T.drain, once⟩
  · rw [mask_inst]; exact f1
  · rw [mask_inst]; exact f2

/-- **`bcmp` and the setups return there with the direction flag clear.** -/
theorem libDf_mask (L : @LibraryAnswers K rt S tb) (hp : @PltJmp (K.mask (@AtBad K B)) "__tls_get_addr") (T : @SetupsPass K B rt S Sw tb cell off) : @LibDf (K.mask (@AtBad K B)) rt S tb off :=
  @LibDf.mk (K.mask (@AtBad K B)) _ _ _ _ (L.mask (B := B) hp).2.2.2.1 T.topologyFlag T.poolFlag

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.runtime_mask
#guard_axioms ProverX64V3Clmul.DispKit.libDf_mask
