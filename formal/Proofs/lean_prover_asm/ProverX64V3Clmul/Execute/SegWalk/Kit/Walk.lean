module

public import ProverX64V3Clmul.Execute.SegWalk.Kit.Fresh
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared

/-!
# The worker's kit (x86-64)

`workerKit reads E`: the `WalkKit` of the segment worker's `walk::<Segment>`, for the shared reads
`reads` and a stream's entries' predicate `E`: the shared data stable on `reads` (`SharedAt`,
`gBlocksOf`, `EntriesAt`), the objects' heap `HeapAt walkConsts`, the read-only data `walkConsts`.
Its laws hold by construction:

- `workerKit`'s fields: `heapAt_move`, `heapAt_init`, `outAt_frame`, `objs_out_of`;
- `heapLaws`: `HeapLaws` with the worker's `loopKit`, `HeapAt`'s definition;
- `sharedLaws_workerKit`: `SharedLaws` with `loopKit`;
- `workerKit_gBlocks`: the g-power table's blocks read off the shared reads (`Callees.gBlocks`).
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

/-- hashbrown's static empty group is among `walkConsts`. -/
theorem group_mem_walkConsts : (addrOf emptyGroupLabel, 16) ∈ walkConsts :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

/-- **The worker's kit's heap laws**: `HeapAt` is `heap_open`'s conclusion, an empty table's group
the static one among `walkConsts`. -/
theorem heapLaws (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    HeapLaws (workerKit reads E) loopKit where
  heap_open _ _ _ _ _ _ _ _ H :=
    let ⟨hs, es, hc, pcs, x, h, rs, lb, h1, h2, h3, h4, _⟩ := H
    ⟨hs, es, hc, pcs, x, h, rs, lb, h1, h2, h3, h4⟩
  heap_close _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hseg hP hE :=
    ⟨_, _, _, _, _, _, _, _, hrun, hseg, hP, rfl, fun e he p hp ↦
      ⟨_, group_mem_walkConsts, by rw [← hE e he]; exact hp⟩⟩

/-- **The worker's kit's shared laws.** -/
theorem sharedLaws_workerKit (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    SharedLaws (workerKit reads E) loopKit :=
  sharedLaws _ rfl rfl

/-- **The g-power table's blocks are read off the shared reads** (`Callees.gBlocks`). -/
theorem workerKit_gBlocks (reads : BitVec 64 → Prop)
    (E : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) :
    ∀ d d' ga g, (∀ p, (workerKit reads E).reads p → d'.get? p = d.get? p) →
      (workerKit reads E).gBlocks d' ga g = (workerKit reads E).gBlocks d ga g :=
  fun _ _ _ _ hag ↦ gBlocksOf_frame hag

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
