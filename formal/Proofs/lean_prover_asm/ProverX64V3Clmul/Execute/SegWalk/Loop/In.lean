module

public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined
public import ProverX64V3Clmul.Execute.SegWalk.Loop.State

/-!
# `walk::<Segment>`'s loop under a run (x86-64): the bytes that the run holds

`LoopIn E c s m`: at the loop's state `s`, in the machine state `m`, the bytes of the run `E` (`RunCfg`) that the loop and its handlers use: what a handler takes
(`HBytes`, for any hint or op), the walk's whole stack, the result, the `Run`, the header of the Keccak steps' `Vec`, the shared reads, the constants, the jump tables;
and the segment's cache sound (`CacheSound`), which the cache's insert asks. The blocks of the segment and of the loop are not in it: they are live
(`RunCfg.Ok.live`) and none of them is frozen (`LoopIn.has_block`, `LoopIn.has_segBlock`).

A handler's obligation (`HintOk`, `OpOk` in `Inv.lean`) takes `LoopIn` at its entry. It does not give it at its end: the loop proves it again from the call's bytes and
the model (`Keep.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-- **The run `E` holds the loop's bytes** at the loop's state `s` in `m` (see the module's docstring). -/
structure LoopIn [Kraken.Labels] (E : RunCfg) (c : Ctx) (s : LS) (m : MachineData) : Prop where
  hin : HBytes E (c.hctx s 0 0 m)
  /-- The walk's stack, its frame in it. -/
  stk : ∀ q, scratchRet c.m0 c.S q → E.Stk q
  res : Owns E (InRange c.res walkResBytes)
  run : Owns E (InRange c.ra runBytes)
  lanes : Owns E (InRange c.la 24)
  reads : Reads E c.K.reads
  /-- The streams' names are short, if the run needs it. -/
  names : AnyStop E ∨ ∀ i < s.r.streams.size, NameFew m.dmem (s.hs.ptr + BitVec.ofNat 64 (40 * i))
  consts : Reads E (InRegions walkConsts)
  jt : Reads E (InRegions segJtRegions)
  cache : CacheSound s.mem

end

public section

variable {E : RunCfg} {c : Ctx} {s : LS} {m : MachineData}

/-- **What a hint handler takes of the run** (`HIn`), the hint at `q` of stream `sid`; `hroom`: the segment's lists have room. -/
theorem LoopIn.hctx [Kraken.Labels] (h : LoopIn E c s m) {n r : Nat} (hroom : Room E s.mem (n + 1) (r + 1)) (q : BitVec 64) (sid : Nat) :
    HIn E (c.hctx s q sid m) := { h.hin with room := hroom.mono (Nat.le_add_left 1 n) (Nat.le_add_left 1 r) }

/-- **What an op handler takes of the run**, the op at `q`, its count `cnt`. -/
theorem LoopIn.octx [Kraken.Labels] (h : LoopIn E c s m) {n r : Nat} (hroom : Room E s.mem (n + 1) (r + 1)) (q : BitVec 64) (cnt : Nat) :
    HIn E (c.octx s q cnt m).toHCtx := { h.hin with room := hroom.mono (Nat.le_add_left 1 n) (Nat.le_add_left 1 r) }

/-- **The hint's or the op's own bytes** are the run's to read, where they are among the shared reads. -/
theorem LoopIn.at [Kraken.Labels] (h : LoopIn E c s m) {q : BitVec 64} {n : Nat} (hq : ∀ j < n, c.K.reads (q + BitVec.ofNat 64 j)) : Reads E (InRange q n) := fun d p hp ↦ by
  have e : p = q + BitVec.ofNat 64 (p - q).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact h.reads d _ (hq _ hp)

/-- `KECCAK`'s tables are among the constants. -/
theorem LoopIn.kconsts [Kraken.Labels] (h : LoopIn E c s m) : Reads E (InRegions keccakRoRegions) := fun d q ⟨r, hr, hq⟩ ↦
  h.consts d q ⟨r, by simp [walkConsts, hr], hq⟩

/-- **No byte of the loop's own blocks is frozen**: they are apart from the g-power table's blocks and from `TABLE`'s; the memory `d2` has `TABLE`'s bytes as `d1`, which holds the table. -/
theorem On.not_frozen [Kraken.Labels] {m' : MachineData} {s' : LS} (hon : On c s' m') (hfz : FrozenIsTable E (InRegions (c.gh.blocks s'.mem.mem.g)))
    {σ1 : RtState} {d1 d2 : DataMem} (hT1 : DlogTableAt σ1 d1 s'.tb) (hag : ∀ q, TableMem s'.tb q → d2.get? q = d1.get? q)
    {b : Region} (hb : b ∈ c.fixedRegs ++ s'.blocks) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ E.Frozen d2 q := fun hf ↦ by
  have hD := hon.held.disj
  have hT := hon.on.held.table
  have hmem : b ∈ s'.regions c := by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ hb
  rcases hfz σ1 d1 d2 s'.tb hT1 hag q hf with ht | ⟨y, hy, hin⟩
  · obtain ⟨h1, h2⟩ := hon.held.offTable b hb
    rcases ht with ht | ⟨x, hx, y, hy, ht⟩
    · exact not_inRange_of_apart' (hD.1 b hmem) hT.2.1 h1 hq ht
    · rw [hx] at hT
      exact not_inRange_of_apart' (hD.1 b hmem) (hT.2.2.2.2.2.2.2.2.1.1 y (List.mem_cons_of_mem _ hy)) (h2 x hx y hy) hq ht
  · have hyS : y ∈ segRegions c.sa c.ga c.pgt c.n c.pg s'.h c.gh s'.mem.mem.g := List.mem_append_right _ hy
    have hyR : y ∈ s'.regions c := List.mem_append_left _ (List.mem_append_right _ hyS)
    have hap : Apart b.1 b.2 y.1 y.2 := by
      have hP := hD.2
      unfold LS.regions at hP
      obtain ⟨h12, -, h3⟩ := List.pairwise_append.1 hP
      rcases List.mem_append.1 hb with hb | hb
      · exact (List.pairwise_append.1 h12).2.2 b hb y hyS
      · have := h3 y (List.mem_append_right _ hyS) b hb
        unfold Apart at this ⊢
        omega
    exact not_inRange_of_apart' (hD.1 b hmem) (hD.1 y hyR) hap hq hin

/-- `On.not_frozen` in the loop's own memory. -/
theorem LoopIn.not_frozen [Kraken.Labels] (h : LoopIn E c s m) {m' : MachineData} {s' : LS} (hon : On c s' m') (hg : s'.mem.mem.g = s.mem.mem.g)
    {b : Region} (hb : b ∈ c.fixedRegs ++ s'.blocks) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ E.Frozen m'.dmem q :=
  hon.not_frozen (hg ▸ h.hin.frozen) hon.on.held.table (fun _ _ ↦ rfl) hb hq

/-- **A block of the loop is the run's** at a later state `s'` of the walk, whose g-power table is the same. -/
theorem LoopIn.has_block [Host] (h : LoopIn E c s m) (hE : E.Ok) {m' : MachineData} {s' : LS} (hon : On c s' m') (hg : s'.mem.mem.g = s.mem.mem.g) {b : Region}
    (hb : b ∈ s'.blocks) : Has E m'.dmem b.1 b.2 := by
  have hrt : c.rt = E.rt := h.hin.rt
  exact has_live hE (hrt ▸ hon.on.rt.2.1) hon.on.rt.2.2.1 (hon.held.live b hb).1 fun _ hq ↦ h.not_frozen hon hg (List.mem_append_right _ hb) hq

/-- **A block of the segment's tables is the run's** at a later state `s'` of the walk. -/
theorem LoopIn.has_segBlock [Host] (h : LoopIn E c s m) (hE : E.Ok) {m' : MachineData} {s' : LS} (hon : On c s' m') (hg : s'.mem.mem.g = s.mem.mem.g) {b : Region}
    (hb : b ∈ s'.h.blocks) : Has E m'.dmem b.1 b.2 := h.hin.has_block hE hon.on.rt.2.1 hon.on.rt.2.2.1 hon.on.held hg hb

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
