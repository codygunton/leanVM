import ProverAsm.P03Rec.Library
import ProverX64V3Clmul.Runtime.Threads.Examples.RecFacts

/-!
# The recorded host's facts for the examples with two threads (`RecFacts`)

At the host of the linked test file with the C library at the recorded addresses (`P03Rec.Library`), with the
library's places `LibEntry lib`: `lib_apart`, `start_apart`, `other_apart`, `text_ok`, and from the certificate's
`FileFacts` (`p08_file_recorded`) the pool's four functions placed and `LabelsAlone stopLabels`. Built with
`ProverAsmP03` (it needs the generated `P03Rec`).
-/

namespace ProverAsm.P03.Recorded

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.P03
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.PlacedCode ProverAsm.P02CertSrc _root_.Cert Wave.L
open ProverAsm.Statement.X64 (proverFunctions proverFunctionsMain)

theorem loop_in : ((proverFunctions ++ proverFunctionsMain).any fun f ↦
    decide (f.2 = ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code)) = true := by decide +kernel
theorem drain_in : ((proverFunctions ++ proverFunctionsMain).any fun f ↦
    decide (f.2 = ProverX64V3Clmul.Pool.ParallelDrain.code)) = true := by decide +kernel
theorem repl_in : ((proverFunctions ++ proverFunctionsMain).any fun f ↦
    decide (f.2 = ProverX64V3Clmul.Ntt.SourceReplicate.code)) = true := by decide +kernel
theorem open_in : ((proverFunctions ++ proverFunctionsMain).any fun f ↦
    decide (f.2 = ProverX64V3Clmul.KeccakGkr.OpenOpen.code)) = true := by decide +kernel

/-- A function of the two lists is placed, on any host with `ListPlaced` and `MorePlaced`. -/
theorem placed_of_lists [Host] (hl : ListPlaced) (hm : MorePlaced) {code : List Directive}
    (hc : ((proverFunctions ++ proverFunctionsMain).any fun f ↦ decide (f.2 = code)) = true) : ∃ k, Placed code k := by
  obtain ⟨f, hf, e⟩ := List.any_eq_true.mp hc
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨k, hk⟩ := hl f hf
    exact ⟨k, of_decide_eq_true e ▸ hk⟩
  · obtain ⟨k, hk⟩ := hm f hf
    exact ⟨k, of_decide_eq_true e ▸ hk⟩

/-- `RecFacts` on any host with the file's facts and the library's. -/
theorem recFacts_of [Host] {kp ke kl : Nat} (F : Frozen.P08.FileFacts kp ke kl)
    {lib : Int64 → Prop} (hA : ProverAsm.Threads.LibApart) (hS : ProverAsm.Threads.StartApart ProverAsm.Threads.glibcAlloc)
    (hO : ProverAsm.Threads.X64.OtherApart) (hT : ProverAsm.Threads.X64.TextOk lib) :
    ProverAsm.Threads.Examples.RecFacts lib :=
  ⟨hA, hS, hO, hT, placed_of_lists F.listed F.more loop_in, placed_of_lists F.listed F.more drain_in,
    placed_of_lists F.listed F.more repl_in, placed_of_lists F.listed F.more open_in, F.stops⟩

/-- **`RecFacts` at the recorded host.** -/
theorem recFacts :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
    ProverAsm.Threads.Examples.RecFacts (ProverAsm.Threads.Instance.LibEntry lib) :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) lib_layout
  (p08_file_recorded (bs := img S.C.t S.C.n) rfl).elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ F ↦
    recFacts_of F lib_apart start_apart other_apart text_ok

#guard_axioms recFacts

end ProverAsm.P03.Recorded
