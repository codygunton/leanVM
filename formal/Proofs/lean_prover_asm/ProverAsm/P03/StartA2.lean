import ProverAsm.P03.StartA1
import ProverAsm.P03.StartHost
import ProverAsm.P03.HostImage
import ProverX64V3Clmul.Runtime.Threads.Examples.StartA2

/-!
# Example (a2) of the start at the recorded host

`Examples.start_a2` (`Threads/Examples/StartA2.lean`) closes `startSafe_of`'s run premises at (a1)'s state, on a host
whose image leaves the box at `0x300000000000` and whose runtime GOT slots lie below `0x40000000`. At the recorded host
with the C library at the recorded addresses:

- `a2Check_recorded`: the GOT slots' facts, by the recording's numbers (`placeOf`);
- `boxOffImg_recorded`: the image holds no byte of the box (the image is the pieces' bytes, all below `0x1a6da8`);
- `start_a2_recorded`: the example, for a library whose stack budget is at most `0x8000`, no hypothesis but the
  library's entries being the starts of its sections (`LibEntry lib`, as `mkX64HostLib` has it).
-/

set_option maxRecDepth 100000

namespace ProverAsm.P03.Recorded

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.P03 ProverAsm.Contract.Prove.EntryImage ProverAsm.P02CertSrc _root_.Cert Wave.L
open ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start ProverAsm.Threads.Examples

/-- **The runtime's GOT slots lie below `0x40000000`** (`a2Check`) by the recording's numbers. -/
theorem a2Check_recorded : a2Check placeOf = true := by
  decide +kernel

/-- **The image holds no byte of the box** at the recorded host, whose library's entries are the starts of its
sections: the image is the pieces' bytes (`hostImage_iff`), all below `imageEnd` (`pieces_low`). -/
theorem boxOffImg_recorded {Lb Rf tp} (hE : ∀ a, Lb.entry a ↔ LibEntry lib a) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    BoxOffImg := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  intro i hi h
  obtain ⟨s, hs, hq⟩ := (hostImage_iff hE).mp h
  have hb := box_nat hi
  have hl := pieces_low hs
  unfold imageEnd at hl
  have hle : s.vaddr + s.byteLen < 2 ^ 64 := by omega
  have := (ProverX64V3Clmul.Runtime.inRange_iff (a := BitVec.ofNat 64 s.vaddr) (n := s.byteLen)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).mp hq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- **Example (a2) of the start at the recorded host**: `start_safe`'s premises at the state of (a1), for a library
whose stack budget is at most `0x8000` and whose entries are the starts of its sections: at every moment `M`, the
premises of `startSafe_of`'s `hrun` hold on the run, and the worker's `StartSafeAt` holds (`start_safe`, no premise
left). -/
theorem start_a2_of_entries {Lb Rf tp} (hE : ∀ a, Lb.entry a ↔ LibEntry lib a) (rt : Runtime) (hb : rt.budget ≤ 0x8000) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    ∃ k, Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k ∧
    ∃ (C : LibCalls (Start.WLib ThS)) (r : Run (arch (LibEntry lib) C noSpawn)),
      r.s 0 = exS0 k ∧ (∀ n, r.who n = 0) ∧ LibContracts rt C (LibEntry lib) exL.errnoOff WLib.B WLib.K ∧
      ∀ M, (DtorsOthers r 1 (fun _ ↦ False) WLib.K 0 M ∧ KeysHeld r 1 WLib.K 0 M ∧ StackGotApart rt exSp1 ∧
          BoxOthers r 1 (fun _ ↦ False) exSp1 exBox WLib.B 0 M ∧ StartNoRead r 1 (fun _ ↦ False) exL exBox 0 M) ∧
        StartSafeAt r 1 0 (fun _ ↦ False) exSp1 (exL.tb 1) exL.p exL.wp exTp 1 1 M := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  obtain ⟨k, hk, hk0⟩ := repl_recorded (Lb := Lb) (Rf := Rf) (tp := tp)
  obtain ⟨hln, hal, ⟨kts, hkts⟩, ⟨kst, hkst⟩, ⟨klz, hklz⟩, ⟨ks, hks⟩, ⟨kh, hkh⟩, ⟨kd, hkd⟩, ⟨kg, hkg⟩, ⟨kl, hkl⟩,
    ⟨ki, hki⟩, ⟨ko, hko⟩, ⟨kc, hkc⟩, kr, hkr, hkrT⟩ := startHost_recorded (Lb := Lb) (Rf := Rf) (tp := tp)
  exact ⟨k, hk, start_a2 lib_apart start_apart other_apart _ text_ok dtpoffIn_recorded startTlsFit_recorded
    dtors_align_recorded (f := placeOf) (fun _ _ h ↦ place_label h) a1Check_recorded a2Check_recorded hk hk0 rt hb
    (boxOffImg_recorded hE) hln hkts hkst hklz hks hkh hkr hkd hkg hkl hki hko hkc hkrT⟩

/-- **Example (a2) of the start at the recorded host**, no hypothesis: the host that has the recorded library beside
the program (`mkX64HostLib`: its entries are the starts of `lib`'s sections), for any answers `ans` of the library, any
`Rf` and `tp`, and a library whose stack budget is at most `0x8000`. -/
theorem start_a2_recorded {ans : MachineState → MachineState → Prop} {fs' Rf tp} (rt : Runtime)
    (hb : rt.budget ≤ 0x8000) :
    letI : Host := mkX64HostLib (specOf fs ts) (layOf fs ts) Xs lib lib_layout lib_secOk ans fs' Rf tp
    ∃ k, Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k ∧
    ∃ (C : LibCalls (Start.WLib ThS)) (r : Run (arch (LibEntry lib) C noSpawn)),
      r.s 0 = exS0 k ∧ (∀ n, r.who n = 0) ∧ LibContracts rt C (LibEntry lib) exL.errnoOff WLib.B WLib.K ∧
      ∀ M, (DtorsOthers r 1 (fun _ ↦ False) WLib.K 0 M ∧ KeysHeld r 1 WLib.K 0 M ∧ StackGotApart rt exSp1 ∧
          BoxOthers r 1 (fun _ ↦ False) exSp1 exBox WLib.B 0 M ∧ StartNoRead r 1 (fun _ ↦ False) exL exBox 0 M) ∧
        StartSafeAt r 1 0 (fun _ ↦ False) exSp1 (exL.tb 1) exL.p exL.wp exTp 1 1 M :=
  start_a2_of_entries (Lb := ⟨LibEntry lib, ans, BinaryBridge.libEntry_off lib_layout lib_secOk, fs'⟩)
    (fun _ ↦ Iff.rfl) rt hb

#guard_axioms a2Check_recorded
#guard_axioms boxOffImg_recorded
#guard_axioms start_a2_of_entries
#guard_axioms start_a2_recorded

end ProverAsm.P03.Recorded
