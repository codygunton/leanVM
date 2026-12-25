module

public import ProverX64V3Clmul.Execute.SegRun.Worker.FixupsReads
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk

/-!
# The worker's kit meets the fixups law (`KitFixups`), from `HeapAt`

NOT A CLOSED WORKER LINK (WorkerSite-10c): `heapAt_fixups` is `FixupsHeap.heapParts_fixupsAt` and
`FixupsReads.heapParts_reads` for `HeapAt`'s witnesses; `workerKit_fixups` is `KitFixups` of
`SegWalk.Kit.workerKit` (`Heap := HeapAt walkConsts`, `ro := walkConsts`). Open facts stay the law's:
`SegFixOk` of the walk's result (the model line) and the blocks' ends below `2 ^ 64` (the runtime).
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Segment)
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.SegWalk.Kit

@[expose] public section

/-- **A heap's output's fixups and what they read.** -/
theorem heapAt_fixups [Kraken.Labels] {ro : List Region} {d : DataMem} {o : BitVec 64} {r : Run}
    {g : Segment} {ks : Array KeccakState} {bl : List Region}
    (H : HeapAt ro d o (o + 288#64) (o + 560#64) r g ks bl)
    (hlow : ∀ b ∈ bl, b.1.toNat + b.2 < 2 ^ 64) (hF : SegFixOk g) :
    ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d o g fp ctrl tt cp nch addr fx ∧
      ∀ q, SegFixupsReads o fp ctrl g.fixups.size tt.mask cp nch q →
        InRange o outBytes q ∨ InRegions bl q ∨ InRegions ro q := by
  obtain ⟨hs, es, hc, pcs, x, h, rs, lb, hrun, hseg, hP, hbl, hE⟩ := H
  subst hbl
  obtain ⟨fx, addr, hA⟩ := heapParts_fixupsAt hseg hP hlow hF
  exact ⟨fx, _, _, _, _, _, addr, hA, fun q hq ↦ heapParts_reads hseg hP hlow hE hq⟩

/-- **The worker's kit meets the fixups law.** -/
theorem workerKit_fixups [Kraken.Labels]
    (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    KitFixups (workerKit reads E) :=
  fun _ _ _ _ _ _ H hlow hF ↦ heapAt_fixups H hlow hF

end

end ProverX64V3Clmul.Execute.SegRun
