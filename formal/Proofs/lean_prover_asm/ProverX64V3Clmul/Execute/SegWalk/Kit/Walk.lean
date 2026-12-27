module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Fresh
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared

/-!
# The worker's kit (x86-64)

`workerKit`: the instance of `WalkKit` of `walk::<Segment>`, for a set of shared reads and a predicate on the streams' entries: `SharedAt`,
`EntriesAt` and `HeapAt`, with their laws.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.SegWalk.Loop

@[expose] public section

variable [Kraken.Labels]

/-- **The worker's kit**, for the shared reads `reads` and the streams' entries' predicate `E`. -/
noncomputable def workerKit (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    WalkKit GPow where
  Shared := SharedAt reads
  Entries := EntriesAt reads E
  reads := reads
  gBlocks := gBlocksOf reads
  shared_frame _ _ _ _ _ _ h hag := sharedAt_frame h hag
  entries_frame _ _ _ _ h hag := entriesAt_frame h hag
  entries_next _ _ _ _ h := h
  entries_vec _ _ _ es h hs := entriesAt_vec h es hs
  ro := walkConsts
  Heap := HeapAt walkConsts
  heap_move _ _ _ _ _ _ _ _ _ _ _ _ H hr hs hl hb hro := heapAt_move H hr hs hl hb hro
  heap_init _ _ _ _ _ _ _ _ _ _ _ _ hrun hseg hF hro hby hal hsc hst hsm hoc hlc hlk hc hp hn hr :=
    heapAt_init hrun hseg hF hro hby hal hsc hst hsm hoc hlc hlk hc hp hn hr
  out_frame _ _ _ _ _ _ H hO hag hro :=
    outAt_frame H hO (fun p hp ↦ hag p (hp.elim .inl fun h ↦ .inr (.inl h))) hro
  objs_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ hr hs hl hb hro :=
    objs_out_of H hr hs hl (fun p hp ↦ hb p (.inl hp)) hro
  heap_lanes _ _ _ _ _ _ _ _ _ _ H hv := heapAt_lanes H hv
  heap_streams _ _ _ _ _ _ _ _ _ _ H hv := heapAt_streams H hv
  heap_counts _ _ _ _ _ _ _ _ _ _ H hv := heapAt_counts H hv
  heap_rows _ _ _ _ _ _ _ _ H := heapAt_rows H

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
