module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverAsm.Runtime.X64.Cause.Library
public import ProverAsm.Runtime.X64.MaskedCall
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.PoolInit.Library
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Runtime.X64.PoolInit.SpecOf
import ProverAsm.Heavy

/-!
# The C library's answers, and its contracts where an address is not passed (x86-64)

A contract (`Spec`) says what a call comes to in the end. It does not say what the library's first answer is, nor through which addresses the run goes. Two uses need more:

- the cause of a failure in one execution (`Runtime/X64/Cause`): the refused request has to be a step of this execution;
- the first arrival at an address `a`, such as a call's return address (`Runtime/FirstArrival.lean`): the contracts are needed at the host with data at `a` (`Host.mask`).

Both come from one premise on the C library, **`LibraryAnswers`**: a call of it is one step, to its return, as its contract says. Then it holds its contracts at each host with data at other addresses than its entries.

`RuntimeContracts` has more than the C library: the setups of `TOPOLOGY` and `POOL`, and `drain`. They are the prover's own code, and a run of them passes many addresses. **`SetupsPass`** is what is needed of them at the masked host. `Once::call` is proved from its placed code.

**`RuntimeCode`** is what `RuntimeContracts` and `LibDf` have beside the C library: contracts of code of the linked file, and two facts on the model. The end theorems take `LibraryAnswers` and `RuntimeCode`. **`runtimeCode_iff`**: beside `LibraryAnswers`,
`RuntimeCode` says the same as `RuntimeContracts` and `LibDf` together. So nothing is asked beyond these and the answers.

**`runtime_mask`**, `libDf_mask`: these premises give `RuntimeContracts` and `LibDf` at the masked host. **`LibraryAnswers.contracts`**: the C library's contracts at the host itself.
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

/-- **What the end theorems ask of the runtime beside the C library**, with `S` bytes of stack, for a worker `Sw`:

- `fits`, `cellAt`: the model's budget and its law on the threads' records; `WORKER_ID` is at `cell`;
- `plt`: the linkage table's entry of `__tls_get_addr`. It is code of the linked file;
- `topology`, `pool`: the setups of `TOPOLOGY` and `POOL`, which return with the direction flag clear or are at one of their ends. They are proved from the functions of the C library and the system that they call, and a new thread's start (`LibraryContracts.runtime`);
- `drainAt`, `drain`: the dispatch to the pool, until the theorem on the threads proves it;
- `once`: `Once::call`, proved from its placed code (`onceCall_spec`). -/
structure RuntimeCode [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  fits : RuntimeFits rt S
  cellAt : cell = tb + addrOf workerIdDtpoffLabel
  plt : PltJmp "__tls_get_addr"
  topology : Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt S tb
  pool : PoolInitEnds rt S tb off
  drainAt : DrainSpec rt S cell off
  drain : ∀ S', S ≤ S' → S' ≤ Sw → DrainSpec rt S' cell off
  once : ∀ S', OnceCallSpec rt S'

/-- **The pool's own code passes no address of `B`**: the contracts of the two setups and of `drain` hold also at the host with data at `B`. Of the setups also that they return with the direction flag clear.

The setups' parts are proved for the prover's exits from their placed code (`Shim/P08/ExitSetups.lean`). `drain`'s part, that the run of a dispatch passes no address of `B`, does not follow from `DrainSpec`, which says only where the
run ends. **It is open, and owed by the thread proof**: the run from the opening of a dispatch to the site's exit steps only in the site's, `drain`'s, the claims' and the library's code, none of it at an address of `B` (`ThreadsPassNoExit`). The theorem that retires
`DrainSpec` is to discharge it. So it is a named premise of intermediate theorems, and no end theorem is to keep it. -/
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

/-- **The C library's contracts at the host with data at `B`**, all but the one on the linkage table's entry. -/
theorem LibraryAnswers.mask (L : @LibraryAnswers K rt S tb) :
    letI : Host := K.mask (@AtBad K B); MemcpySpec rt S ∧ MemmoveSpec rt S ∧ MemsetSpec rt S ∧ BcmpSpecDf S ∧ MallocSpec rt S ∧ CallocSpec rt S ∧ ReallocSpec rt S ∧ PosixMemalignSpec rt S ∧ FreeSpec rt S ∧ FutexWakeSpec S ∧ TlsGetAddrSpec rt S tb ∧
      Log10Spec rt S ∧ CxaThreadAtexitSpec rt S := by
  have why : ∀ {s t : MachineState}, ¬ ¬ K.library.ans s t → K.library.ans s t := fun h ↦ Classical.not_not.1 h
  obtain ⟨m1, m2, m3, m4⟩ := L.alloc.second (B := B) (no := fun s t ↦ ¬ K.library.ans s t) (why := K.refuses) fun s t h hn ↦ L.cause s t (why hn) (.inl h)
  have c := L.record.second (B := B) (no := fun s t ↦ ¬ K.library.ans s t) (why := K.refuses) fun s t h hn ↦ L.cause s t (why hn) (.inr h)
  refine ⟨?_, ?_, ?_, ?_, fun σ m hm ↦ run_first (m1 σ m hm), fun σ m hm ↦ run_first (m2 σ m hm), fun σ n m hm ↦ run_first (m3 σ n m hm), fun σ m hm ↦ run_first (m4 σ m hm), ?_, ?_, ?_, ?_, ?_⟩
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

/-- **The C library's contracts for a function that runs alone, at the host with data at `B`**, with the contract `hp` of the linkage table's entry there. -/
theorem LibraryAnswers.lone_mask (L : @LibraryAnswers K rt S tb) (hp : @PltJmp (K.mask (@AtBad K B)) "__tls_get_addr") : @ProverAsm.Runtime.LoneLib (K.mask (@AtBad K B)) (rt.withBudget S) tb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, _, h13⟩ := L.mask (B := B)
  exact @ProverAsm.Runtime.LoneLib.mk (K.mask (@AtBad K B)) _ _ (@MemSpecs.mk (K.mask (@AtBad K B)) _ _ h1 h2 h3 h4) hp h11 h13 h8 h5 h6 h9 h7

/-- A run of the host with no data put in is one of the host. -/
private theorem run_same {P : MachineState → Prop} {s : MachineState} (h : Eventually (@NativeRustcX64.step1 (K.mask (@AtBad K fun _ ↦ False)) (@Host.exe (K.mask (@AtBad K fun _ ↦ False)))) P s) : Eventually (@NativeRustcX64.step1 K (@Host.exe K)) P s :=
  let _ := K
  Eventually.ofThread fun hb ↦ (eventually_shut (Bad := fun _ ↦ False) (fun _ h ↦ h.elim) hb h).of_imp fun _ _ h _ ↦ h.2

/-- **Today's contracts of the C library follow from its answers** (`LibraryAt`, with `bcmp`'s flag), and `hp`, the contract of the linkage table's entry, which is code of the linked file. So a theorem can take `LibraryAnswers` in the place of them.

It is not asked that a call has an answer: a call with none meets each contract. So `HostLib.Live` stays a premise of its own. -/
theorem LibraryAnswers.contracts (L : @LibraryAnswers K rt S tb) (hp : @PltJmp K "__tls_get_addr") : @ProverAsm.Runtime.X64.PoolInit.LibraryAt K rt S tb ∧ @BcmpSpecDf K S := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := L.mask (B := fun _ ↦ False)
  have bc : @BcmpSpecDf K S := by unfold BcmpSpecDf at h4; rw [mask_inst] at h4; exact fun m hm ↦ run_same (h4 m hm)
  refine ⟨@ProverAsm.Runtime.X64.PoolInit.LibraryAt.mk K _ _ _ ?_ ?_ ?_ (fun m hm ↦ eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (bc m hm)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp ?_ ?_, bc⟩
  · unfold MemcpySpec at h1; rw [mask_inst] at h1; exact fun m hm ↦ run_same (h1 m hm)
  · unfold MemmoveSpec at h2; rw [mask_inst] at h2; exact fun m hm ↦ run_same (h2 m hm)
  · unfold MemsetSpec at h3; rw [mask_inst] at h3; exact fun m hm ↦ run_same (h3 m hm)
  · unfold MallocSpec at h5; rw [mask_inst] at h5; exact fun σ m hm ↦ run_same (h5 σ m hm)
  · unfold CallocSpec at h6; rw [mask_inst] at h6; exact fun σ m hm ↦ run_same (h6 σ m hm)
  · unfold ReallocSpec at h7; rw [mask_inst] at h7; exact fun σ n m hm ↦ run_same (h7 σ n m hm)
  · unfold PosixMemalignSpec at h8; rw [mask_inst] at h8; exact fun σ m hm ↦ run_same (h8 σ m hm)
  · unfold FreeSpec at h9; rw [mask_inst] at h9; exact fun σ n m hm ↦ run_same (h9 σ n m hm)
  · unfold FutexWakeSpec at h10; rw [mask_inst] at h10; exact fun m hm ↦ run_same (h10 m hm)
  · unfold TlsGetAddrSpec at h11; rw [mask_inst] at h11; exact fun σ m hm ↦ run_same (h11 σ m hm)
  · unfold Log10Spec at h12; rw [mask_inst] at h12; exact fun m hm ↦ run_same (h12 m hm)
  · unfold CxaThreadAtexitSpec DtorNoMemory at h13 ⊢; rw [mask_inst] at h13; exact fun σ m g1 g2 g3 ↦ run_same (h13 σ m g1 g2 g3)

/-- **The library's answers are the same where code of the program is data.** So at such a host the premise on the C library asks for nothing more. -/
theorem LibraryAnswers.masked {M : Nat → Prop} [DecidablePred M] (L : @LibraryAnswers K rt S tb) : @LibraryAnswers (K.mask M) rt S tb := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨r1, r2⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := L
  refine @LibraryAnswers.mk (K.mask M) _ _ _ (@AllocAnswers.mk (K.mask M) _ _ ?_ ?_ ?_ ?_ ?_ ?_) (@RecordAnswers.mk (K.mask M) _ _ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [mask_inst]
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact r1
  · exact r2
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

/-- **The premises of the end theorems give `RuntimeContracts`**: the C library's part is from its answers. -/
theorem RuntimeCode.contracts (P : @RuntimeCode K rt S Sw tb cell off) (L : @LibraryAnswers K rt S tb) : @RuntimeContracts K rt S Sw tb cell off := by
  let _ := K
  obtain ⟨C, -⟩ := L.contracts P.plt
  exact ⟨⟨P.fits, P.cellAt, C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free, C.futexWake, C.tls, C.plt, C.log10, C.cxa, P.topology.init.spec fun _ h ↦ h, P.pool.spec, P.drainAt, P.once S⟩, P.drain, P.once⟩

/-- **And `LibDf`.** -/
theorem RuntimeCode.libDf (P : @RuntimeCode K rt S Sw tb cell off) (L : @LibraryAnswers K rt S tb) : @LibDf K rt S tb off :=
  @LibDf.mk K _ _ _ _ (L.contracts P.plt).2 P.topology P.pool

/-- **Beside the library's answers, `RuntimeCode` is what `RuntimeContracts` and `LibDf` say.** So `LibraryAnswers` and `RuntimeCode` ask for nothing beyond these two and the answers. -/
theorem runtimeCode_iff (L : @LibraryAnswers K rt S tb) : @RuntimeCode K rt S Sw tb cell off ↔ @RuntimeContracts K rt S Sw tb cell off ∧ @LibDf K rt S tb off := by
  let _ := K
  refine ⟨fun P ↦ ⟨P.contracts L, P.libDf L⟩, fun ⟨C, D⟩ ↦ ?_⟩
  obtain ⟨⟨f1, f2, -, -, -, -, -, -, -, -, -, -, -, f3, -, -, -, -, f4, -⟩, f5, f6⟩ := C
  exact ⟨f1, f2, f3, D.topology, D.pool, f4, f5, f6⟩

/-- **The runtime's contracts at the host with data at `B`**, from those at the first host, the library's answers, and what the pool's code passes. `hO`: `Once::call` has no instruction at an address of `B`. -/
theorem runtime_mask (C : @RuntimeContracts K rt S Sw tb cell off) (L : @LibraryAnswers K rt S tb) (hp : @PltJmp (K.mask (@AtBad K B)) "__tls_get_addr") (T : @SetupsPass K B rt S Sw tb cell off) (hw : S ≤ Sw)
    (hO : ∃ k, @NativeRustcX64.Placed (K.mask (@AtBad K B)) ProverX64V3Clmul.Isa.OnceCall.code k) : @RuntimeContracts (K.mask (@AtBad K B)) rt S Sw tb cell off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := L.mask (B := B)
  obtain ⟨⟨f1, f2, -⟩, -⟩ := C
  obtain ⟨k, hk⟩ := hO
  have once : ∀ S', @OnceCallSpec (K.mask (@AtBad K B)) rt S' := by
    let _ := K.mask (@AtBad K B)
    exact fun _ ↦ ProverAsm.Runtime.OnceWalk.onceCall_spec hk
  have bc : @BcmpSpec (K.mask (@AtBad K B)) S := fun m hm ↦ eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (h4 m hm)
  refine ⟨⟨?_, ?_, h1, h2, h3, bc, h5, h6, h7, h8, h9, h10, h11, hp, h12, h13, T.topology, T.pool, T.drain S (Nat.le_refl _) hw, once S⟩, T.drain, once⟩
  · rw [mask_inst]; exact f1
  · rw [mask_inst]; exact f2

/-- **`bcmp` and the setups return there with the direction flag clear.** -/
theorem libDf_mask (L : @LibraryAnswers K rt S tb) (T : @SetupsPass K B rt S Sw tb cell off) : @LibDf (K.mask (@AtBad K B)) rt S tb off :=
  @LibDf.mk (K.mask (@AtBad K B)) _ _ _ _ (L.mask (B := B)).2.2.2.1 T.topologyFlag T.poolFlag

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.runtime_mask
#guard_axioms ProverX64V3Clmul.DispKit.libDf_mask
#guard_axioms ProverX64V3Clmul.DispKit.LibraryAnswers.lone_mask
#guard_axioms ProverX64V3Clmul.DispKit.LibraryAnswers.contracts
#guard_axioms ProverX64V3Clmul.DispKit.RuntimeCode.contracts
#guard_axioms ProverX64V3Clmul.DispKit.runtimeCode_iff
#guard_axioms ProverX64V3Clmul.DispKit.LibraryAnswers.masked
