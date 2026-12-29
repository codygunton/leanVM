module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.HintLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.BitsLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Geom
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Lift
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Loop
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.On
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s witness hints lifted to the loop (x86-64), shared

`WitnessStack` and `WitnessHeap` pop their values from the run's streams. Their contracts are
stated under `WitnessPre` (`Streams.lean`); the loop's `HintPre` gives it (`HintPre.toWitness`),
the streams at the taken streams' `Vec` (`s.hs.ptr`, the entries' slices `s.ent`), the reads the
walk's kit's (`c.K.reads`):

- each stream's 40 bytes (`streamBlock_ok`) lie in the taken streams' block, one of the loop's
  blocks: mapped, none of the runtime's, no GOT slot nor read-only data, apart from the frame, the
  callees' stack, the segment's regions, the empty tables' groups and `TABLE` (`Held`'s), off the
  shared reads (`Held.reads`), and so apart from the hint (which the shared reads hold);
- the shared reads none of the runtime's, data memory, none of what a call on the segment, `TABLE`
  or the handler writes (`Held.readsOk`, `Held.reads`).

The model: a pop of stream `sid` (`popStream_next`) changes only its cursor and keeps the count;
`putRunSeg` keeps the rows, the pending counts and the bumps (`putRunSeg_keeps`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Execute.LoopEntry (apart_comm)
open ProverAsm.Model.Execute (Run RHint Stream popStream runAt cellAt maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## The model -/

/-- **A pop of stream `sid`** that succeeds: `sid` is a stream, the count kept, each stream the
old one but its cursor. -/
theorem popStream_next {streams st : Array Stream} {sid len : Nat} {vs : List LeanVM.Parameters.E}
    (h : popStream streams sid len = .ok (vs, st)) :
    sid < streams.size ∧ st.size = streams.size ∧
      ∀ i (hi : i < st.size) (hi' : i < streams.size),
        st[i] = { streams[i] with next := st[i].next } := by
  unfold popStream at h
  rcases hs : streams[sid]? with _ | s
  · rw [hs] at h; cases h
  rw [hs] at h
  have hsid : sid < streams.size := (Array.getElem?_eq_some_iff.1 hs).1
  have e0 : streams[sid] = s := (Array.getElem?_eq_some_iff.1 hs).2
  rcases hp : s.pop len with f | ⟨e, s'⟩
  · simp [hp, bind, Except.bind] at h
  simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hs' : s' = { s with next := s'.next } := by
    unfold Stream.pop at hp
    split at hp
    · cases hp
    · split at hp
      · cases hp
      · split at hp
        · cases hp
        · cases hp; rfl
  refine ⟨hsid, by simp, fun i hi hi' ↦ ?_⟩
  by_cases hii : sid = i
  · subst hii
    simp only [Array.set!, Array.getElem_setIfInBounds_self]
    rw [e0]; exact hs'
  · have e1 : (streams.set! sid s')[i] = streams[i] := by
      simp only [Array.set!]
      exact Array.getElem_setIfInBounds_ne hi' hii
    rw [e1]

/-- A run of cells within `MAX_CELLS` starts at `base + offset`. -/
theorem runAt_ok {base offset len : Nat} (h : base + offset + len ≤ maxCells) :
    runAt base offset len = .ok (base + offset) := by
  unfold runAt; rw [ite_eq_left h]; rfl

/-- A run of cells past `MAX_CELLS` is `OutOfMemory`. -/
theorem runAt_err {base offset len : Nat} (h : maxCells < base + offset + len) :
    runAt base offset len = .error .outOfMemory := by
  unfold runAt; rw [ite_eq_right (by omega)]; rfl

/-- **`putRunSeg` keeps the rows, the pending counts and the bumps**: each of its writes is a
`put`. -/
theorem putRunSeg_keeps (s : SegMem GPow) (b : Nat) (vs : List LeanVM.Parameters.E) :
    SegKeeps s (Witness.putRunSeg s b vs) := by
  rw [WitnessStack.putRunSeg_eq]
  exact putEachSeg_keeps _ _ _ _

/-! ## The precondition -/

variable [Host] {c : Ctx} {s : LS} {m : MachineData} {i n : Nat} {hp sp : BitVec 64}
  {h : RHint} {sid : Nat}

/-- **Stream `j`'s 40 bytes** at a hint handler's entry (`StreamBlockOk`): in the taken streams'
block, one of the loop's blocks. -/
theorem streamBlock_ok (P : HintPre c s i n hp sp h sid m) {j : Nat} (hj : j < s.r.streams.size) :
    StreamBlockOk (c.hctx s (hintAddr hp i) sid m) c.K.reads
      (s.hs.ptr + BitVec.ofNat 64 (40 * j)) := by
  have hn := P.on
  have H := hn.held
  have hsz := H.taken.1
  have hjc : j < s.hs.cap.toNat := by omega
  have hc0 : s.hs.cap ≠ 0#64 := fun h0 ↦ by simp [h0] at hjc
  -- The taken streams' block.
  let blk : Region := (s.hs.ptr, 40 * s.hs.cap.toNat)
  have hblk : blk ∈ s.hs.block 40 := by simp [blk, VecHdr.block, hc0]
  have hB : blk ∈ s.blocks := LS.hs_blocks hblk
  have hR : blk ∈ s.regions c := Ctx.mem_regions_block hB
  have hFB : blk ∈ c.fixedRegs ++ s.blocks := List.mem_append_right _ hB
  have hO : blk ∈ s.ownRegions c := by simp [LS.ownRegions, hB]
  have hnwB : s.hs.ptr.toNat + 40 * s.hs.cap.toNat ≤ 2 ^ 64 := H.noWrap hR
  set a := s.hs.ptr + BitVec.ofNat 64 (40 * j) with ha_def
  have ha : a.toNat = s.hs.ptr.toNat + 40 * j :=
    toNat_add_of_lt (a := s.hs.ptr) (i := 40 * j) (by omega)
  have inB : ∀ p, InRange a 40 p → InRange blk.1 blk.2 p := fun p hp ↦ by
    obtain ⟨r, hr, hpr⟩ := LoopEnv.VecHdr.inBlock_of (size := 40) hjc hp
    simp only [VecHdr.block] at hr
    split at hr
    · simp at hr
    · rw [List.mem_singleton.1 hr] at hpr
      exact hpr
  have sub : ∀ {b : BitVec 64} {k : Nat}, Apart blk.1 blk.2 b k → Apart a 40 b k := by
    intro b k hap
    unfold Apart at hap ⊢
    rw [ha]
    dsimp only [blk] at hap
    omega
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hn.on.rt.1
    rwa [hn.rsp, c.win_eq] at this
  obtain ⟨hqnw, hrd⟩ := P.hintReads
  refine
    { mapped := fun q hq ↦ mapped_byte (H.live blk hB).2.1 (inB _ (inRange_off0 hq))
      noWrap := by unfold NoWrap streamBytes; omega
      notOwned := fun p ⟨r, hr, hpr⟩ ↦ by
        rw [List.mem_singleton.1 hr] at hpr
        exact H.notOwned p ⟨blk, hFB, inB p hpr⟩
      got := fun l hl q hq hin ↦ H.got blk hFB l hl q hq (inB _ hin)
      ro := fun q hq ↦ H.blocksRo blk hB _ (inB _ (inRange_off0 hq))
      frame := sub (apart_comm (H.fixed_block List.mem_cons_self hB))
      stack := sub (H.stack blk (List.mem_append_left _ hB))
      hint := LoopEnv.apart_of_forall (by unfold NoWrap streamBytes; omega) hqnw (by decide)
        (by decide) fun q hq hin ↦ by
          obtain ⟨q', hq', he⟩ := inRange_addr hin
          have he' : hintAddr hp i + BitVec.ofNat 64 q' = a + BitVec.ofNat 64 q := he.symm
          have hr' := hrd q' hq'
          rw [he'] at hr'
          exact H.reads _ ⟨blk, hO, inB _ (inRange_off0 hq)⟩ hr'
      seg := fun x hx ↦ sub (apart_comm (H.seg_block hx hB))
      empty := fun e he ↦ sub (apart_comm (H.emptyOff e he blk hFB))
      table := fun r hr ↦ by
        rw [List.mem_singleton.1 hr]
        obtain ⟨h1, h2⟩ := H.offTable blk hFB
        exact ⟨sub h1, fun y hy b hb ↦ sub (h2 y hy b hb)⟩
      rd := fun q hq hr ↦ H.reads _ ⟨blk, hO, inB _ (inRange_off0 hq)⟩ hr }

/-- **A witness hint's precondition from the loop's** (`WitnessPre`, over `Ctx.hctx`): the
handler's (`HintPre.toHandler`); R14 the stream, all 64 bits; the other copies of the program and
the pc (`HintPre.locals2`); the run's streams in the taken streams' `Vec` (the fixed locals `824`
and `480`, `TakenAt`), their entries `Vec<F192>`s on the shared reads (`K.entries_vec`) and their
names (`TakenAt`'s `StreamNameIn`); each stream's 40 bytes (`streamBlock_ok`); the shared reads
off what the handler writes. -/
theorem HintPre.toWitness (P : HintPre c s i n hp sp h sid m) :
    WitnessPre (c.hctx s (hintAddr hp i) sid m) c.K.reads s.r s.hs.ptr s.ent := by
  have hn := P.on
  have H := hn.held
  refine
    { toHandlerPre := P.toHandler
      r14 := P.r14Full
      locals2 := P.locals2
      streams := ⟨hn.slots.1 (824, 8, s.hs.ptr.toNat) (by simp [slotWords]),
        hn.slots.1 (480, 8, s.r.streams.size) (by simp [slotWords]),
        fun j hj ↦ (H.taken.2.2.1 j hj).1⟩
      entries := fun j hj ents he k hk ↦ c.K.entries_vec _ _ _ _ (H.taken.2.2.1 j hj).2 he k hk
      names := fun j hj ↦ (H.taken.2.2.2.2.2.2 j hj).1
      block := fun hsid ↦ streamBlock_ok P hsid
      others := fun j hj _ ↦ streamBlock_ok P hj
      spNoWrap := ?_
      rdOk := fun p hp ↦ ?_ }
  · by_cases hc0 : s.hs.cap = 0#64
    · have : s.r.streams.size = 0 := by have := H.taken.1; rw [hc0] at this; simpa using this
      rw [this]
      unfold NoWrap
      have := s.hs.ptr.isLt
      omega
    · have hblk : (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.hs.block 40 := by
        simp [VecHdr.block, hc0]
      have hnwB : s.hs.ptr.toNat + 40 * s.hs.cap.toNat ≤ 2 ^ 64 :=
        H.noWrap (Ctx.mem_regions_block (LS.hs_blocks hblk))
      have := H.taken.1
      unfold NoWrap
      omega
  · obtain ⟨hown, hmap, htab, hstk⟩ := H.readsOk p hp
    refine ⟨hown, hmap, fun hw ↦ H.reads p (hn.segW_own hw) hp, htab, fun hW ↦ ?_⟩
    rcases hW with hsc | hf
    · change InRange (rspOf m - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8 + 8) p at hsc
      rw [hn.rsp, show c.hS + 8 + 8 = c.hS + 16 by omega] at hsc
      exact hstk hsc
    · exact H.reads p ⟨frameReg c.R, by simp [LS.ownRegions, Ctx.fixedRegs], hf⟩ hp

/-- **A witness hint's context under the run** (`WOn`): the shared reads (`LoopIn.reads`); the popped stream in the taken streams' block, live and none of the
segment's; the program's sites off every block of the loop (`SitesOk`). -/
theorem witness_on {E : RunCfg} {k : Nat} (P : HintPre c s i n hp sp h sid m) (hOn : SegWalk.On E k (c.hctx s (hintAddr hp i) sid m)) (hL : LoopIn E c s m)
    (hsid : sid < s.r.streams.size) : WitnessStack.WOn E k (c.hctx s (hintAddr hp i) sid m) c.K.reads s.hs.ptr := by
  have H := P.on.held
  have hjc : sid < s.hs.cap.toNat := by have := H.taken.1; omega
  have hc0 : s.hs.cap ≠ 0#64 := fun h0 ↦ by simp [h0] at hjc
  have hblk : ((s.hs.ptr, 40 * s.hs.cap.toNat) : Region) ∈ s.hs.block 40 := by simp [VecHdr.block, hc0]
  have hB : ((s.hs.ptr, 40 * s.hs.cap.toNat) : Region) ∈ s.blocks := LS.hs_blocks hblk
  have inB : ∀ p, InRange (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) 40 p → InRange s.hs.ptr (40 * s.hs.cap.toNat) p := fun p hp ↦ by
    obtain ⟨r, hr, hpr⟩ := LoopEnv.VecHdr.inBlock_of (size := 40) hjc hp
    have hr : r = (s.hs.ptr, 40 * s.hs.cap.toNat) := by simpa [VecHdr.block, hc0] using hr
    rw [hr] at hpr
    exact hpr
  refine { hOn with
    shared := hL.reads
    name := hL.names.imp_right fun h v hv ↦ h v ((H.taken.2.2.2.2.2.2 sid hsid).2 v hv)
    stream := ⟨_, (H.live _ hB).1, fun hb ↦ ?_, inB⟩
    sitesOff := ⟨_, P.on.sites_foot (hintAddr hp i) sid, fun p hp hin ↦ (H.sites.2 p hp).2.1 ⟨_, Ctx.mem_regions_block hB, inB p hin⟩⟩ }
  have := H.seg_block (mem_segRegions hb) hB
  unfold Apart at this
  dsimp only at this
  omega

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.popStream_next
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.streamBlock_ok
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.HintPre.toWitness

end ProverX64V3Clmul.Execute.SegWalk.Loop
