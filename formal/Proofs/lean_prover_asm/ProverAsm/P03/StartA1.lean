import ProverAsm.P03.TlsLayout
import ProverX64V3Clmul.Runtime.Threads.Examples.StartA1

/-!
# Example (a1) of the start at the recorded host

`Examples.start_a1` (`Threads/Examples/StartA1.lean`) states `StartSafe`'s premises at one state with two threads,
thread 0 at `replicate`'s wait and the worker at `thread_start`'s entry, over any host that meets its facts on the
library, the text, the labels and `replicate`'s place. In the host of the linked test file with the C library at the
recorded addresses they hold, no hypothesis:

- `a1Check_recorded`: the example's facts on the labels, by the recording's numbers (`placeOf`);
- `repl_recorded`: `replicate` placed, its wait's directives (109 to 127) at none of the stops' entries;
- `start_a1_recorded`: the example, for a library whose stack budget is at most `0x8000`.
-/

set_option maxRecDepth 100000

namespace ProverAsm.P03.Recorded

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.X64 ProverAsm.P03 ProverAsm.Contract.Prove.EntryImage ProverAsm.P02CertSrc _root_.Cert Wave.L
open ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start ProverAsm.Threads.Examples

/-- **The example's facts on the labels** (`a1Check`) by the recording's numbers. -/
theorem a1Check_recorded : a1Check placeOf = true := by
  decide +kernel

/-- `replicate`'s section, and its wait's directives at none of the stops' entries. -/
theorem repl_ok : (fs.any fun f ↦ decide (f.1.2 = ProverX64V3Clmul.Ntt.SourceReplicate.code) &&
    (List.range 19).all fun x ↦ stopLs.all fun l ↦ (placeOf l).any fun a ↦
      a != ((fnSec f).vaddr + secOffset (fnSec f) (109 + x)) % 2 ^ 64) = true := by
  decide +kernel

/-- **`replicate` is placed, its wait at none of the stops' entries**, in the recorded host. -/
theorem repl_recorded {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    ∃ k, Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k ∧
      ∀ x ≤ 18, ∀ l ∈ stopLs, Kraken.label! l ≠ Host.addrOf (k + 109 + x) := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  obtain ⟨g, hg, e⟩ := List.any_eq_true.mp repl_ok
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp e
  have hc : (fnSec g).prog = ProverX64V3Clmul.Ntt.SourceReplicate.code := of_decide_eq_true e1
  obtain ⟨k, hP, ha⟩ := X64ElfLayout.structuralOkExt_addrOf lib_layout (fn_sec_rec hg)
  refine ⟨k, hc ▸ hP, fun x hx l hl he ↦ ?_⟩
  have hlen : 109 + x ≤ (fnSec g).prog.length := by rw [hc]; have := repl_len; omega
  have h2 := ha (109 + x) hlen
  obtain ⟨a, hpa, hne⟩ := opt_any (List.all_eq_true.mp (List.all_eq_true.mp e2 x (List.mem_range.mpr (by omega)))
    l hl)
  have h1 := place_label hpa (Lb := Lb) (Rf := Rf) (tp := tp)
  rw [he, Nat.add_assoc, h2, Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at h1
  rw [h1] at hne
  simp at hne

/-- **Example (a1) of the start at the recorded host**: `StartSafe`'s premises at one state with two threads, thread
0 back from `drain` at `replicate`'s wait, the worker at `thread_start`'s entry, in `exL` with the real TLS block, for
a library whose stack budget is at most `0x8000`: `StartSafe` there gives the worker's `StartSafeAt` at every moment
of the run. -/
theorem start_a1_recorded {Lb Rf tp} (rt : Runtime) (hb : rt.budget ≤ 0x8000) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
    ∃ k, Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k ∧
    ∃ (C : LibCalls (Start.WLib ThS)) (r : Run (arch (LibEntry lib) C noSpawn)),
      r.s 0 = exS0 k ∧ (∀ n, r.who n = 0) ∧
      ∀ M, StartSafe (LibEntry lib) C noSpawn rt exL (r.s 0) exLg exRr (fun _ ↦ False) →
        StartSafeAt r 1 0 (fun _ ↦ False) exSp1 (exL.tb 1) exL.p exL.wp exTp 1 1 M :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout Lb Rf tp
  let ⟨k, hk, hk0⟩ := repl_recorded
  ⟨k, hk, start_a1 lib_apart start_apart other_apart _ text_ok dtpoffIn_recorded startTlsFit_recorded
    dtors_align_recorded (f := placeOf) (fun _ _ h ↦ place_label h) a1Check_recorded hk hk0 rt hb⟩

#guard_axioms a1Check_recorded
#guard_axioms repl_recorded
#guard_axioms start_a1_recorded

end ProverAsm.P03.Recorded
