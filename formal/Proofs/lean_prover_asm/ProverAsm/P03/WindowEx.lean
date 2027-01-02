import ProverAsm.P03.RecFacts
import ProverX64V3Clmul.Runtime.Threads.Examples.WindowEx

/-!
# `WindowThm`'s premises at the recorded host: the parts shown so far (example with two threads)

At the host of the linked test file with the C library at the recorded addresses (`recFacts`), the library's places
`LibEntry lib`, no hypothesis:

- `winLib_recorded`: `WinLib` with the witness library (`libModel_exists`), a succeeding `pthread_create` at its
  entry (`spawnAt`), the pool a live block, for any runtime and layout;
- `winCode_recorded`: `WinCode` but `hlibP`: the loop and `drain` placed, 201 and 205 no places of the library
  (`notLib_instr`), the stop entries alone. `hlibP : LibOffProg lib` is false on this host (`libOff_not_syscall`);
- `ParkFeet`'s label premises: `errno_lib_recorded` (`herr`), `errno_ne_syscall_recorded` (`hne`),
  `spawnAt_ns_recorded` (`hns` for `spawnAt`); `topo_nowrap_recorded` (`htn`);
- `current_dtpoff_neg_recorded`: `CURRENT`'s `@DTPOFF` is negative, so `hcT` in the form with the block starting at
  the thread's pointer is false here (`current_dtpoff_not_start_recorded`).
-/

namespace ProverAsm.P03.Recorded

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.P03 ProverAsm.Contract.Prove.EntryImage ProverAsm.P02CertSrc _root_.Cert Wave.L
open ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Pool ProverAsm.Threads.Examples

/-- **`WinLib` at the recorded host.** -/
theorem winLib_recorded (rt : Runtime) (L : PoolLayout) (i : Nat) (sp : BitVec 64) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    ∃ C : LibCalls (Start.WLib fun q ↦ ThEx L q ∨ HostImage q),
      LibModel rt C (Instance.LibEntry lib) L.errnoOff ∧ OwnApart C (ThEx L) ∧
      WinLib (Instance.LibEntry lib) C (spawnAt L i sp) rt (BlEx L) HostImage (ThEx L) ∧
      (∀ g, C.ok g) ∧ ∀ g q, C.own g q ↔ g.O q :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  winLib_rec recFacts rt L i sp

/-- **`WinCode` but `LibOffProg` at the recorded host.** -/
theorem winCode_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    ∃ k kD, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k ∧
      Placed ProverX64V3Clmul.Pool.ParallelDrain.code kD ∧
      ¬ Instance.LibEntry lib (Host.addrOf (k + 201)) ∧ ¬ Instance.LibEntry lib (Host.addrOf (k + 205)) ∧
      LabelsAlone ProverX64V3Clmul.DispKit.stopLabels :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  winCode_rest recFacts

/-- **`__errno_location` is a place of the library** at the recorded host (`ParkFeet.herr`). -/
theorem errno_lib_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    Instance.LibEntry lib (Kraken.label! "__errno_location") :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  errno_lib text_ok

/-- **`__errno_location` is not `syscall`** at the recorded host (`ParkFeet.hne`). -/
theorem errno_ne_syscall_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    Kraken.label! "__errno_location" ≠ Kraken.label! "syscall" :=
  apart_label (by decide +kernel)

/-- **`pthread_create` is not `__errno_location`** at the recorded host. -/
theorem pthread_ne_errno_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    Kraken.label! "pthread_create" ≠ Kraken.label! "__errno_location" :=
  apart_label (by decide +kernel)

/-- **`ParkFeet.hns` for `spawnAt`** at the recorded host. -/
theorem spawnAt_ns_recorded {G : Type} (L : PoolLayout) (i : Nat) (sp : BitVec 64) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    ∀ tb (g : G) st g' st' o, spawnAt L i sp tb g st g' st' o →
      st.pc ≠ Kraken.label! "syscall" ∧ st.pc ≠ Kraken.label! "__errno_location" :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  spawnAt_ns other_apart pthread_ne_errno_recorded L i sp

/-- **`TOPOLOGY` does not wrap** at the recorded host (`WinSetup.htn`, `site_feet`'s and `drain`'s `htn`): its address
is the file's label's (`place_label`). -/
theorem topo_nowrap_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    NoWrap (addrOf topologyLabel) topoBytes := by
  let _ : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  have h : (placeOf topologyLabel).isSome = true ∧
      (placeOf topologyLabel).all (fun a ↦ decide (a + topoBytes ≤ 2 ^ 64)) = true := by decide +kernel
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h.1
  have hb := h.2
  rw [ha] at hb
  show (Kraken.label! topologyLabel).toBitVec.toNat + topoBytes ≤ 2 ^ 64
  rw [place_label ha]
  simpa using hb

/-- **`CURRENT`'s `@DTPOFF` is negative** at the recorded host (as a signed word): the thread's pointer is the END
of its block of thread-local storage, and `CURRENT` lies below it. -/
theorem current_dtpoff_neg_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    2 ^ 63 ≤ (addrOf currentDtpoffLabel).toNat := by
  let _ : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  have h : (placeOf currentDtpoffLabel).isSome = true ∧
      (placeOf currentDtpoffLabel).all (fun a ↦ decide (2 ^ 63 ≤ a)) = true := by decide +kernel
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h.1
  have hb := h.2
  rw [ha] at hb
  show 2 ^ 63 ≤ (Kraken.label! currentDtpoffLabel).toBitVec.toNat
  rw [place_label ha]
  simpa using hb

/-- **`ParkFeet.hcT`'s host part in the START form is false** at the recorded host: with `ThreadsAt`'s `tb` the
start of `L.tls i`, `CURRENT`'s 8 bytes at `tb + @DTPOFF` are not in the block's first 4096 bytes
(`Examples/WinLayout.lean`'s `CurIn`). The END form (`8 ≤ -@DTPOFF ≤ size`) waits for the `ThreadsAt` repair. -/
theorem current_dtpoff_not_start_recorded :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    ¬ (addrOf currentDtpoffLabel).toNat + 8 ≤ 4096 :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  fun h ↦ by
    have hn : 2 ^ 63 ≤ (addrOf currentDtpoffLabel).toNat := current_dtpoff_neg_recorded
    omega

#guard_axioms topo_nowrap_recorded
#guard_axioms current_dtpoff_neg_recorded
#guard_axioms current_dtpoff_not_start_recorded
#guard_axioms errno_lib_recorded
#guard_axioms errno_ne_syscall_recorded
#guard_axioms pthread_ne_errno_recorded
#guard_axioms spawnAt_ns_recorded
#guard_axioms winLib_recorded
#guard_axioms winCode_recorded

end ProverAsm.P03.Recorded
