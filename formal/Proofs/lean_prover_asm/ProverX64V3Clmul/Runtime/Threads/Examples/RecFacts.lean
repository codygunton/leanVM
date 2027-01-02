import ProverX64V3Clmul.Runtime.Threads.Pool.WindowThm

/-!
# The recorded host's facts, as one bundle (threads, the examples)

The examples with two threads (`WindowThm`'s premises, `DrainEnds`') are proved over any host that has these facts;
`ProverAsm/P03/*.lean` gives them at the recorded host (`mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib)
lib_layout`, `lib := LibEntry lib`) from `P03Rec.Library`'s `lib_apart`, `start_apart`, `other_apart`, `text_ok`
and the certificate's `FileFacts` (placements, `LabelsAlone stopLabels`).
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start

/-- **The recorded host's facts** at the library's places `lib`: the library's entries apart (`LibApart`,
`StartApart glibcAlloc`, `OtherApart`), its text (`TextOk`), the pool's code placed (the workers' loop, `drain`,
`replicate`, `open`), and the stop entries alone at their labels. -/
structure RecFacts [Host] (lib : Int64 → Prop) : Prop where
  apart : LibApart
  start : StartApart glibcAlloc
  other : OtherApart
  text : TextOk lib
  loop : ∃ k, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k
  drain : ∃ k, Placed ProverX64V3Clmul.Pool.ParallelDrain.code k
  repl : ∃ k, Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k
  openS : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code k
  stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels

end ProverAsm.Threads.Examples
