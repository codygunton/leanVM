module

public import ProverX64V3Clmul.Execute.ExecOnce.SegCall1229
import ProverAsm.Model.Segments.PlanNames
public import ProverX64V3Clmul.Execute.ExecOnce.SrcCall
public import ProverX64V3Clmul.Execute.ExecOnce.PartsShared
public import ProverX64V3Clmul.Execute.ExecOnce.EntryShared
import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
import ProverX64V3Clmul.Execute.ExecOnce.ImageTail
import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# What the call of `segments::run` takes from `execute_once`'s entry (x86-64)

- `SegConsts Z σ0 m0`: the read-only data that `segments::run` reads (`segRunImageRegions`), at the start `m0` of the
  run, as `OnceConsts` and `LoopConsts` have the function's own;
- `entryRo_of`, `segImage_of`: `EntryRo` and `SegRunImage` at the entry, from `ExecuteOncePre` and `SegConsts`;
- `entrySeg_of`: `EntrySeg`, from `ExecuteOncePre`, the laws of the representation and the read-only data.

Two facts are hypotheses, for the blocks that are live at the entry: they are off the call's stack (`StackOffLive`) and
off the caller's `Vec<Lanes>`. No contract states them.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute
open ProverAsm.Model.End
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

@[expose] public section

/-- **The read-only data of `segments::run` at the start `m0` of the run**: data memory that the run never writes
(`HeapByte`), its bytes, and the objects off the runtime's GOT slots. -/
structure SegConsts [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop where
  mapped : ∀ r ∈ segRunImageRegions, Mapped m0.dmem r.1 r.2
  noWrap : ∀ r ∈ segRunImageRegions, NoWrap r.1 r.2
  off : ∀ r ∈ segRunImageRegions, ∀ q, InRange r.1 r.2 q → ¬ HeapByte Z σ0 m0 q
  got : ∀ r ∈ segRunImageRegions, GotApart r.1 r.2
  image : SegRunImage m0.dmem

end

public section

variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr}
  {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {seg : Bool}

/-- **The read-only regions at the entry.** -/
theorem entryRo_of (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hC : SegConsts Z σ0 m0) : EntryRo (onceCall V rt S σ H program m) where
  area r hr := by
    have hoff : ∀ i < r.2, ¬ HeapByte Z σ0 m0 (r.1 + BitVec.ofNat 64 i) := fun i hi ↦
      hC.off r hr _ (ProverAsm.Runtime.inRange_add hi)
    refine area_of_bytes (image_pos r hr) (hC.noWrap r hr) fun i hi ↦
      ⟨?_, fun hx ↦ ?_, fun hx ↦ hoff i hi (h.run.2 _ (.inl hx))⟩
    · rw [h.run.1.same _ (hoff i hi)]
      exact hC.mapped r hr i hi
    · exact hx.elim (fun hx ↦ hoff i hi (h.run.1.back (.inl hx))) fun hx ↦ hoff i hi (h.held _ (hx.resolve_right id))
  live := fun p ⟨r, hr, hp⟩ b hb hin ↦
    hC.off r hr p hp (h.run.1.src (.inr (.inr ⟨b, (mem_view.mp hb).1, hin⟩))).heap
  vec := fun p ⟨r, hr, hp⟩ hx ↦
    hC.off r hr p hp (h.run.2 p (.inr ⟨(reg m .r9, 24), by simp [onceWr], hx⟩))
  got r hr := hC.got r (List.mem_append_right _ hr)

/-- **The read-only data's bytes at the entry.** -/
theorem segImage_of (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hC : SegConsts Z σ0 m0) : SegRunImage m.dmem :=
  hC.image.of_agree fun p ⟨r, hr, hp⟩ ↦ h.run.1.same p (hC.off r hr p hp)

/-- **The caller's `Vec<Lanes>`**: its header, and its buffer. -/
theorem lanesHdr_of (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m) :
    ∃ hk : VecHdr, VecHdrAt m.dmem (reg m .r9) hk 0 ∧ hk.block lanesBytes = onceBuf m ∧
      hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0 := by
  have hm := (h.objs (reg m .r9, 24) (by simp [onceWr])).1
  have w : ∀ k < 3, WordAt m.dmem (reg m .r9 + BitVec.ofNat 64 (8 * k)) 8 (fieldOf m.dmem (reg m .r9) k) :=
    fun k hk ↦ ⟨fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm _ (by show 8 * k + i < 24; omega), rfl⟩
  have lt : ∀ k, fieldOf m.dmem (reg m .r9) k < 2 ^ 64 := fun k ↦
    Nat.lt_of_lt_of_le (ProverX64V3Clmul.Execute.WalkMem.E1.wordOf_lt _ _ 8) (by decide)
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  have w2 := w 2 (by decide)
  rw [h.len0] at w2
  rw [show reg m .r9 + BitVec.ofNat 64 (8 * 0) = reg m .r9 from BitVec.add_zero _] at w0
  refine ⟨⟨BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 0), BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 1)⟩,
    ⟨?_, ?_, w2, Nat.zero_le _⟩, ?_, h.ptr⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt 0)]
    exact w0
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt 1)]
    exact w1
  · unfold VecHdr.block onceBuf vecBlock
    have e : (BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 0)).toNat = fieldOf m.dmem (reg m .r9) 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt 0)]
    by_cases h0 : fieldOf m.dmem (reg m .r9) 0 = 0
    · rw [ite_eq_left h0, ite_eq_left (by rw [h0]; rfl)]
    · have hc : BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 0) ≠ 0 := fun hx ↦ h0 (by rw [← e, hx]; rfl)
      rw [ite_eq_right h0, ite_eq_right hc]
      show [(_, lanesBytes * (BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 0)).toNat)] = _
      rw [e]

/-- **What the call takes from the entry**, but the pool and the plan's dispatch, for the control bytes `ctrl` and the
count `N` that the dispatch has named (`hM`). `hlive`, `hvec`: the blocks live at the entry are off the call's stack and
off the caller's `Vec<Lanes>`. -/
theorem entrySeg_at (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws PR) (hN : NameLaw PR) (hL : ColsLaw PR)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + frameSize)) (S + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24) {ctrl : BitVec 64} {N : Nat}
    (hM : HintMapAt (ProgIn (onceCall V rt S σ H program m)) m.dmem (reg m .rsi) program.decoded.hints ctrl N) :
    let c := onceCall V rt S σ H program m
    ∃ hk wb ops, hk.block lanesBytes = onceBuf m ∧
      EntrySeg c (program.decoded.compiled program.decoded.hints) program.decoded.witness wb hk
        (PlanJob.hintPtr c ctrl N) ops := by
  intro c
  have hlm := h.rt.2.2.1.2.2
  have hprog := obj_area h (o := (reg m .rsi, 216)) (by simp [onceRd]) (Nat.succ_pos _)
  obtain rfl : bl = programBlocks m.dmem (reg m .rsi) := h.prog.2.2
  have hPI : ProgramIn (ProgIn c) m.dmem (reg m .rsi) program :=
    hP.program h.prog hprog.2.1 (fun b hb ↦ (hlm b (h.blLive b hb)).2.1) fun b hb ↦ (hlm b (h.blLive b hb)).1
  obtain ⟨ops, hops⟩ := progSrc_of (c := c) (hs := program.decoded.hints) hPI hprog.2.1
  obtain ⟨wb, hwb, hws, hwo⟩ := witSrc_of h hL
  obtain ⟨hk, hh, hb, hform⟩ := lanesHdr_of h
  have hro := entryRo_of h hC
  -- A block with no byte in the lanes' buffer is none of its blocks.
  have hnb : ∀ b ∈ σ.live, (∀ i < b.2, ∀ o ∈ onceBuf m, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)) →
      b ∉ onceBuf m := fun b hl hoff hx ↦
    have h0 := (hlm b hl).2.2.2.2.1
    hoff 0 h0 b hx (ProverAsm.Runtime.inRange_add h0)
  refine ⟨hk, wb, ops, hb, {
    entry := (entry_of_shared h hsp hv hO hP hN).1
    live := ⟨fun b hb ↦ hlive b (mem_view.mp hb).1, fun b hb ↦ hvec b (mem_view.mp hb).1⟩
    ro := hro
    image := segImage_of h hC
    loop := loopRo_of_shared h hCl
    reads := {
      live := fun b hb' ↦ ?_
      got := h.progGot
      image := fun p ⟨r, hr, hp⟩ hx ↦ ?_
      lanes := fun b hb' p hp hx ↦ ?_ }
    lanes := fun b hb' ↦ ?_
    vec := hh
    vecForm := hform
    witOf := hwo
    witSrc := hws
    hints := hintsAt_of hM
    prog := hops
    names := ProverAsm.Model.End.streamNames_lt hv hsp }⟩
  · rw [hb]
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact ⟨mem_view.mpr ⟨h.blLive b hb', h.inputs.1 b hb'⟩, hnb b (h.blLive b hb') fun i hi o ho ↦
        (h.blOff b hb' i hi).2 o (List.mem_append_right _ ho)⟩
    · obtain ⟨h1, h2⟩ := hwb b hb'
      exact ⟨h1, hnb b (mem_view.mp h1).1 fun i hi o ho ↦ h2 i hi o (List.mem_append_right _ ho)⟩
  · -- The program is of bytes that the run may write, so none of the image's.
    refine (h.reads p ⟨(reg m .rsi, 216), by simp [onceRd], hx⟩).elim (hC.off r hr p hp) fun ⟨l, hl, hin⟩ ↦ ?_
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    exact h.progGot l hl i hi hx
  · obtain ⟨i, hi, rfl⟩ := range_offset hx
    exact ((h.buf b (hb ▸ hb')).2.2 i hi).2 (reg m .rsi, 216) (by simp [onceRd]) hp
  · have := h.buf b (hb ▸ hb')
    exact mem_view.mpr ⟨this.1, this.2.1⟩

/-- **`entrySeg_at`, the hint map's control bytes and count named here.** -/
theorem entrySeg_of (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hO : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hC : SegConsts Z σ0 m0) (hP : ProgramLaws PR) (hN : NameLaw PR) (hL : ColsLaw PR)
    (hlive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + frameSize)) (S + frameSize + 8))
    (hvec : ∀ b ∈ σ.live, Apart b.1 b.2 (reg m .r9) 24) :
    let c := onceCall V rt S σ H program m
    ∃ hk wb ctrl N ops, hk.block lanesBytes = onceBuf m ∧
      HintMapAt (ProgIn c) m.dmem (reg m .rsi) program.decoded.hints ctrl N ∧
      EntrySeg c (program.decoded.compiled program.decoded.hints) program.decoded.witness wb hk
        (PlanJob.hintPtr c ctrl N) ops := by
  intro c
  have hprog := obj_area h (o := (reg m .rsi, 216)) (by simp [onceRd]) (Nat.succ_pos _)
  have hPI := hP.program h.prog hprog.2.1 (fun b hb ↦ (h.rt.2.2.1.2.2 b (h.blLive b hb)).2.1) fun b hb ↦ (h.rt.2.2.1.2.2 b (h.blLive b hb)).1
  have e : bl = programBlocks m.dmem (reg m .rsi) := h.prog.2.2
  rw [e] at hPI
  obtain ⟨ctrl, N, hM⟩ := hintMapAt_of hPI.2.1
  obtain ⟨hk, wb, ops, h1, h2⟩ := entrySeg_at h hsp hv hO hCl hC hP hN hL hlive hvec hM
  exact ⟨hk, wb, ctrl, N, ops, h1, hM, h2⟩

end

#guard_axioms entryRo_of
#guard_axioms segImage_of
#guard_axioms lanesHdr_of
#guard_axioms entrySeg_at
#guard_axioms entrySeg_of

end ProverX64V3Clmul.Execute.ExecOnce
