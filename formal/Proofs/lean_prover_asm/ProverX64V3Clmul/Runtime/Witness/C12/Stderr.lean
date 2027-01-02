import ProverAsm.Runtime.X64.Eprint.MainEnds
import ProverAsm.Witness.StopLibFacts
import ProverAsm.Witness.StopTopology
import ProverAsm.Heavy

/-!
# C12.17 and C12.18: the premises on the host and the library hold together, for the calls that print and that ask for random bytes

On `StopLib.hostS`:

- `diagnosticReturnFrame_outer`: the code of `__eprint` and of its writer, the C library, and a message of one literal and no argument;
- `ioStopSource_outer`: these, and the code and the library of the call for random bytes.

**What is not shown**: a state at the entry of either function, a message with an argument, and a call that fails. The model `write` returns `1` and writes nothing. It says nothing of a real C library or kernel.
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Eprint ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.DispKit (Trace CallThen)
open ProverAsm.Witness ProverAsm.Witness.StopLib ProverAsm.Witness.EntryProve

attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostS

private theorem cell_near {l : Label} {k : Nat} (h : (l, k) ∈ Place.All.cellsAt) (hk : k ≤ 8192) : NoWrap (addrOf l) 8 := by
  unfold NoWrap
  rw [cellsS h, BitVec.toNat_ofNat]
  omega

private theorem near {l : Label} (hl : l ∈ ImageWindows.proveLabels) {o : Nat} (ho : o ≤ 4096) : NoWrap (addrOf l + BitVec.ofNat 64 o) 8 := by
  have h1 := hostFactsS.few
  have h2 : ImageWindows.proveLabels.idxOf l < ImageWindows.proveLabels.length := List.idxOf_lt_length_of_mem hl
  unfold NoWrap
  rw [hostFactsS.data _ hl, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold ImageWindows.idxAddr
  omega

/-- The host has the image of the writer. -/
theorem writerImageS : WriterImage where
  words w hw := by
    have hv : adapterVtable ∈ ImageWindows.proveLabels := by decide +kernel
    simp only [writerWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact near hv (by decide)
    · exact near hv (by decide)
    · exact near hv (by decide)
    · exact cell_near (k := Place.All.slotOf "write") (by decide +kernel) (by decide +kernel)
    · exact cell_near (k := Place.All.slotOf "__errno_location") (by decide +kernel) (by decide +kernel)
    · exact near (l := hrkOsTable) (by decide +kernel) (by decide)
  zero := by
    obtain ⟨j, hj, h4⟩ := zeroError_at
    have h1 := LibHost.bytes_take libS j
    have h2 := libS_size
    have h3 := Place.All.few_ok
    have h0 : PlaceHost.dataAt = 0x1000000 := rfl
    have e : addrOf writeZeroLabel = BitVec.ofNat 64 (PlaceHost.dataAt + 0x4000 * CallLabels.callLabels.length + SeqHost.bytes (libS.take j)) := lib_addr _ _ _ labelsS hj rfl
    have en : (addrOf writeZeroLabel).toNat = PlaceHost.dataAt + 0x4000 * CallLabels.callLabels.length + SeqHost.bytes (libS.take j) := by
      rw [e, BitVec.toNat_ofNat]
      omega
    refine ⟨by omega, fun h ↦ ?_⟩
    rw [h] at en
    have : (0#64).toNat = 0 := rfl
    omega

/-- The premises on the host and the library of a message, with the stacks `400`, `288`, `176` and `64`, in each execution. -/
structure EprintOuter (k kf ks ka ki : Nat) : Prop where
  code : Placed ProverX64V3Clmul.Runtime.StdioEprint.code k
  writer : WriterCode kf ks ka ki
  tls : TlsGetAddrSpec (wrt 64) 288 tbP
  plt : PltJmp "__tls_get_addr"
  write : ∀ r, Trace r → (r 0).data.fsBase = Host.tp → WriteCalls (wrt 64) (CallThen r) (fun _ _ _ _ ↦ True) 64 bumpW
  shape : Shape 0#64 [.lit [104, 105]] []
  args : ∀ r, ∀ x ∈ ([] : List Arg), ArgOk (wrt 64) (CallThen r) (fun _ _ _ _ ↦ True) (fun _ _ _ ↦ True) 176 bumpW x

/-- **C12.17: the premises of `diagnosticReturnFrame` on the host and the library hold together.** -/
theorem diagnosticReturnFrame_outer : ∃ k kf ks ka ki, EprintOuter k kf ks ka ki := by
  obtain ⟨k, h⟩ := placedS (f := Place.Runtime1.fStdioEprint) (inRuntime1 _ (by simp [Place.Runtime1.fns]))
  obtain ⟨kf, h1⟩ := fmtS.write
  obtain ⟨ks, h2⟩ := placedS (f := Place.Runtime1.fStderrWriteStr) (inRuntime1 _ (by simp [Place.Runtime1.fns]))
  obtain ⟨ka, h3⟩ := placedS (f := Place.Runtime1.fStderrWriteAll) (inRuntime1 _ (by simp [Place.Runtime1.fns]))
  obtain ⟨ki, h4⟩ := setupCodeS.mount.intr
  obtain ⟨_, hw⟩ := write_in
  obtain ⟨_, l1⟩ := libc_in
  obtain ⟨_, l2⟩ := memcpy_in
  obtain ⟨_, l3⟩ := memset_in
  have C := cContracts (B := 64) (S := 288) l1 Place.All.lib_flags l2 l3
  have W := writeCalls_of dfKeptS hw (StopRun.setupLibcS 64 64).hrk.errno
  exact ⟨k, kf, ks, ka, ki, h, ⟨writerImageS, h1, h2, h3, h4⟩, C.tls, C.plt,
    fun r ht hb ↦ ⟨W.errno, fun σ m hm ↦ ((W.write σ m hm).mono fun _ ⟨a, b, c, d⟩ ↦ ⟨a, b, c.mono fun _ _ _ _ _ ↦ trivial, d⟩).callThen ht hb fun _ h ↦ ⟨h.1, h.2.1⟩⟩,
    ⟨by decide, by decide, by decide⟩, nofun⟩

/-- **C12.18: the premises of `ioStopSource` on the host and the library hold together**, those of both calls. -/
theorem ioStopSource_outer : (∃ k kf ks ka ki, EprintOuter k kf ks ka ki) ∧ ∃ V k kn kd ko ki kc,
    Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k ∧ Placed ProverX64V3Clmul.Isa.ErrorError.code kn ∧
    Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd ∧ Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko ∧
    Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki ∧ Placed ProverX64V3Clmul.Isa.OnceCall.code kc ∧
    ∀ r, Trace r → (r 0).data.fsBase = Host.tp → HrkCallsOn r (wrt 64) 64 bumpW V := by
  obtain ⟨V, hV⟩ := (StopRun.setupLibcS 64 64).keys
  obtain ⟨k, h1⟩ := setupCodeS.keys
  obtain ⟨kn, h2⟩ := setupCodeS.error
  obtain ⟨kd, h3⟩ := setupCodeS.device
  obtain ⟨ko, h4⟩ := setupCodeS.mount.openC
  obtain ⟨ki, h5⟩ := setupCodeS.mount.intr
  obtain ⟨kc, h6⟩ := setupCodeS.once
  exact ⟨diagnosticReturnFrame_outer, V, k, kn, kd, ko, ki, kc, h1, h2, h3, h4, h5, h6, hV⟩

#guard_axioms diagnosticReturnFrame_outer
#guard_axioms ioStopSource_outer

end ProverX64V3Clmul.Runtime.Witness.C12
