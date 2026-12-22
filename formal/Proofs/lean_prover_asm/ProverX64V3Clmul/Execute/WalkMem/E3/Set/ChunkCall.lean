module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof

/-!
# `Set`'s push into a new chunk: `NewChunkPushOk`'s call premises (x86-64)

`NewChunkPushOk` (`WalkMem/RowChunk.lean`) takes, at `malloc`'s call, a spill leaf from the loop's
state (`SpillLeaf`), the call's entry (`CallEntry`, RSP `R - 8`) and RDI the chunk's bytes
(`rowBytes[j] · CHUNK`). This module shows that `Set`'s call at 3955–3959 meets them
(`malloc_call_premises`), so the hypothesis is not vacuous there: `Set`'s table is `2`, `Srow`'s
16 bytes, `16 · 16384 = 262144` the code's `movl $262144, %edi`.

`On.spillLeaf_of_match`, for any handler's call leaf: a walk's leaf from a machine of the loop's
frame (`c.env m2 …`, the loop at `s` at `m`), writing only region `0`'s ranges that `frameFree`
passes, is a spill leaf from that machine, and its call entry.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **A call leaf that wrote only frame bytes the handler spills** (region `0`'s ranges, within
the frame, that `frameFree` passes) is a spill leaf (`SpillLeaf`) from the walk's machine `m2`, and
the call's entry (`CallEntry`, RSP `.ptr 0 0`): the loop at `s` at `m` (its frame, what `Held`
reads). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.spillLeaf_of_match {m m2 m3 : MachineData}
    (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m2 ex ro ret).WFRo) {S : SState} (hm : Match (c.env m2 ex ro ret) S m3)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hok : frameFree false ro lim = true)
    (h0 : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameBytes) (hdf : m3.df = false) :
    SpillLeaf c s m2 m3 ∧ CallEntry c m3 := by
  have hb0 : (c.env m2 ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hok' := h.spills_ok (ex := ex) (ret := ret) hok
  have hnw := h.frame_noWrap
  refine ⟨⟨hm.kept_ro hwf, limW (c.env m2 ex ro ret) lim, hm.sameOutside_within hwf hw,
    fun p hp ↦ ?_⟩, ?_, hdf⟩
  · obtain ⟨⟨-, hnr, -⟩, hnl⟩ := hok' p hp
    refine ⟨?_, hnr, fun h' ↦ hnl (h'.elim .inl fun h' ↦ .inr (.inl h'))⟩
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
    obtain ⟨hq0, hq2⟩ := h0 q hq
    rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
    omega
  · show m3.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    simpa using eval_ptr hb0 0

omit [Host] in
/-- `Set`'s table and its chunk's bytes: `Srow` (16 bytes) times `CHUNK`. -/
theorem set_chunkBytes : rowBytes.getD 2 0 * chunkRows = 262144 := rfl

omit [Host] in
/-- **`malloc`'s call leaf** (3955 to the call, back at 3960): RSP `R - 8`, only the return
address written, RDI `262144`. -/
theorem malloc_leaf : wMalloc.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wMalloc.S0 [(0, 0, 8)] = true ∧ frameFree false [5] [(0, 0, 8)] = true ∧
    wMalloc.S0.reg .rdi = some (.lit 262144) := by
  decide +kernel

/-- **`NewChunkPushOk`'s call premises at `Set`'s `malloc`** (the witness): from the loop's state at
`m` (the walk's entry at 3955, region `5` `malloc`'s GOT slot), the state `m1` the walk reaches at
the call is a spill leaf from `m`, the call's entry, with RDI `Srow`'s chunk bytes. -/
theorem malloc_call_premises {m m1 : MachineData} (h : On c s L m) {ex : List Region}
    {ret : BitVec 64} (hwf : (c.env m ex [5] ret).WFRo)
    (hm : Match (c.env m ex [5] ret) wMalloc.S0 m1) :
    SpillLeaf c s m m1 ∧ CallEntry c m1 ∧
      reg m1 .rdi = BitVec.ofNat 64 (rowBytes.getD 2 0 * chunkRows) := by
  obtain ⟨hrsp, hw, hok, hrdi⟩ := malloc_leaf
  obtain ⟨hsl, hce⟩ := h.spillLeaf_of_match hwf hm hrsp hw hok
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm.df.trans h.df)
  refine ⟨hsl, hce, ?_⟩
  show m1.regs.get64 .rdi = _
  rw [hm.regs .rdi _ hrdi, set_chunkBytes]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
