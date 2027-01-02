module

public import ProverAsm.Runtime.LibcWitness.Memalign
public import ProverAsm.Runtime.LibcWitness.Realloc
public import NativeRustcX64.Callees
import ProverAsm.Heavy

/-!
# The C library's contracts on any host

`cContracts`: a host that places the witness's library, rustc's `memcpy` and rustc's `memset` meets the 14 contracts of
`Contracts` that speak of the C library (`CContracts`). It needs nothing of the host's other code, which can write
vector registers and the direction flag. The runs are proved on `stripZmmsDfHost`, the host with each such instruction
taken out, and lifted (`Spec.keepZmmsDf`).

The library's stand-ins for the four pinned functions can have labels of their own (`Names`), so the host can place the
pinned functions too. Nothing is said here of the contracts of those four.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

@[expose] public section

/-- `memcpy`'s contract with the scratch stack and the direction flag, from rustc's `memcpy`. -/
theorem memcpy_contract [Host] {rt : Runtime} (hdf : DfKept) {S : Nat}
    (h : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost) : MemcpySpec rt S :=
  spec_df' hdf (fun _ h => h.2.2.call.df) fun m hm => Eventually.mono (h m hm.1) fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩

/-- `memset`'s contract with the scratch stack and the direction flag, from rustc's `memset`. -/
theorem memset_contract [Host] {rt : Runtime} (hdf : DfKept) {S : Nat}
    (h : Spec (Kraken.label! "memset") MemsetPre MemsetPost) : MemsetSpec rt S :=
  spec_df' hdf (fun _ h => h.2.2.call.df) fun m hm => Eventually.mono (h m hm.1) fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, upToScratch_of h3 h3.2.2.2.2⟩

/-- **The contracts of the C library**, for the runtime `rt`, the stack `S` and the dispatcher's block at `tb`. -/
structure CContracts [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop where
  memcpy : MemcpySpec rt S
  memmove : MemmoveSpec rt S
  memset : MemsetSpec rt S
  bcmp : BcmpSpec S
  malloc : MallocSpec rt S
  calloc : CallocSpec rt S
  realloc : ReallocSpec rt S
  memalign : PosixMemalignSpec rt S
  free : FreeSpec rt S
  futexWake : FutexWakeSpec S
  tls : TlsGetAddrSpec rt S tb
  plt : PltJmp "__tls_get_addr"
  log10 : Log10Spec rt S
  cxa : CxaThreadAtexitSpec rt S
  cxaReturns : CxaReturnsSpec rt S

/-- A contract on the stripped host is one on the host. -/
theorem spec_of_strip [h : Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hs : @Spec (stripZmmsDfHost h) entry P Q) : Spec entry P Q := fun m hm =>
  Eventually.mono (hs.keepZmmsDf m hm) fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.1⟩

/-- **The library's `__cxa_thread_atexit_impl` always returns** on each host that places the library. -/
theorem cxaReturns [h : Host] {N : Names} {k B S : Nat} (hp : NativeRustcX64.Placed (libcOf N) k)
    (hno : (libcOf N).all noZmmsDf = true) : CxaReturnsSpec (wrt B) S := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have cxa : @CxaReturnsSpec (stripZmmsDfHost h) (wrt B) S :=
    @cxaThreadAtexit_spec (stripZmmsDfHost h) _ _ _ _ (hp.toStripZmmsDf hno) (dfKept_stripZmmsDf h)
  unfold CxaReturnsSpec at cxa
  rw [hL] at cxa
  exact fun σ => spec_of_strip (cxa σ)

/-- **The 14 contracts hold on each host that places the library, `memcpy` and `memset`**, and whose allocator may refuse (`hR`): this one's heap is small. -/
theorem cContracts [h : Host] {N : Names} {k kc ks B S : Nat} (hp : NativeRustcX64.Placed (libcOf N) k)
    (hno : (libcOf N).all noZmmsDf = true) (hc : NativeRustcX64.Placed Common.Memcpy.code kc)
    (hs : NativeRustcX64.Placed Common.Memset.code ks) (hR : Host.refuses := by trivial) : CContracts (wrt B) S (BitVec.ofNat 64 tlsBase) := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have hdf := dfKept_stripZmmsDf h
  have hp' := hp.toStripZmmsDf hno
  have hmc := @Mem.Memcpy.memcpy_spec (stripZmmsDfHost h) _ (hc.toStripZmmsDf Common.Memcpy.code_noZmmsDf)
  have hms := @Mem.Memset.memset_spec (stripZmmsDfHost h) _ (hs.toStripZmmsDf Common.Memset.code_noZmmsDf)
  have memmove : @MemmoveSpec (stripZmmsDfHost h) (wrt B) S :=
    @memmove_spec (stripZmmsDfHost h) _ _ _ _ hp' hdf
  have bcmp : @BcmpSpec (stripZmmsDfHost h) S :=
    @bcmp_spec (stripZmmsDfHost h) _ _ _ hp'
  have futexWake : @FutexWakeSpec (stripZmmsDfHost h) S :=
    @futexWake_spec (stripZmmsDfHost h) _ _ _ hp' hdf
  have log10 : @Log10Spec (stripZmmsDfHost h) (wrt B) S :=
    @log10_spec (stripZmmsDfHost h) _ _ _ hp' (wrt B)
  have tls : @TlsGetAddrSpec (stripZmmsDfHost h) (wrt B) S (BitVec.ofNat 64 tlsBase) :=
    @tlsGetAddr_spec (stripZmmsDfHost h) _ _ _ hp' hdf (wrt B)
  have malloc : @MallocSpec (stripZmmsDfHost h) (wrt B) S :=
    @malloc_spec (stripZmmsDfHost h) _ _ _ _ hp' hdf hR
  have calloc : @CallocSpec (stripZmmsDfHost h) (wrt B) S :=
    @calloc_spec (stripZmmsDfHost h) _ _ _ _ hp' hdf hms hR
  have realloc : @ReallocSpec (stripZmmsDfHost h) (wrt B) S :=
    @realloc_spec (stripZmmsDfHost h) _ _ _ _ hp' hdf hmc hR
  have memalign : @PosixMemalignSpec (stripZmmsDfHost h) (wrt B) S :=
    @posixMemalign_spec (stripZmmsDfHost h) _ _ _ _ hp' hdf hR
  have free : @FreeSpec (stripZmmsDfHost h) (wrt B) S :=
    @free_spec (stripZmmsDfHost h) _ _ _ _ hp' hdf
  have memcpy : @MemcpySpec (stripZmmsDfHost h) (wrt B) S :=
    @memcpy_contract (stripZmmsDfHost h) _ hdf _ hmc
  have memset : @MemsetSpec (stripZmmsDfHost h) (wrt B) S :=
    @memset_contract (stripZmmsDfHost h) _ hdf _ hms
  have plt := @tlsGetAddr_plt (stripZmmsDfHost h) _ _ hp'
  unfold MemmoveSpec at memmove
  unfold BcmpSpec at bcmp
  unfold FutexWakeSpec at futexWake
  unfold Log10Spec at log10
  unfold TlsGetAddrSpec at tls
  unfold MallocSpec at malloc
  unfold CallocSpec at calloc
  unfold ReallocSpec at realloc
  unfold PosixMemalignSpec at memalign
  unfold FreeSpec at free
  unfold MemcpySpec at memcpy
  unfold MemsetSpec at memset
  rw [hL] at memmove bcmp futexWake log10 tls malloc calloc realloc memalign free memcpy memset
  exact {
    memmove := spec_of_strip memmove
    bcmp := spec_of_strip bcmp
    futexWake := spec_of_strip futexWake
    log10 := spec_of_strip log10
    tls := fun σ => spec_of_strip (tls σ)
    malloc := fun σ => spec_of_strip (malloc σ)
    calloc := fun σ => spec_of_strip (calloc σ)
    realloc := fun σ n => spec_of_strip (realloc σ n)
    memalign := fun σ => spec_of_strip (memalign σ)
    free := fun σ n => spec_of_strip (free σ n)
    cxa := (cxaReturns hp hno).spec
    cxaReturns := cxaReturns hp hno
    memcpy := spec_of_strip memcpy
    memset := spec_of_strip memset
    plt := fun m hw => by
      have hw' : ProverAsm.Runtime.WordAt m.dmem (@gotAddr (@instLabelsOfHost (stripZmmsDfHost h)) "__tls_get_addr") 8
          (@Kraken.Labels.label! (@instLabelsOfHost (stripZmmsDfHost h)) "__tls_get_addr").toBitVec.toNat := by
        rw [hL]
        exact hw
      have e := Eventually.lift_stripZmmsDf (plt m hw')
      rw [hL] at e
      exact Eventually.mono e fun _ h => h.1 }

end

#guard_axioms cContracts

end ProverAsm.Runtime.LibcWitness
