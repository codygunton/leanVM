module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Run
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.Mle.FillTab.Disp
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `prove_layer`'s inline dispatches: the kit's context (x86-64)

`prove_layer` inlines four pool dispatches (`Cuts.dispSites`: `pack_products_buckets`',
`skip_sums`', `Layer::tables`' and `Round::fold`'s). Each is an instance of the dispatch kit
(`ProverX64V3Clmul.Runtime.DispKit`). The kit's frame is the local area: `locBytes` bytes from its
base `l` (`LocOk`), RSP at its `16` at each head. The local area does not reach the return address:
the realignment (`andq $-32, %rsp`) leaves `0` to `16` bytes between them, so the frame's size is a
constant only from the local area's base. The callees' stack is the call's stack below `l`.

- `LCall.ctx c l`: the kit's context of a call with its local area at `l`;
- `frameOk_of`, `stk_stack`: the kit's frame numbers, and its call's stack in the call's;
- `rd_get`, `rd_notShared`: read bytes keep their values and are not shared along the run;
- `headInv_of`: the kit's `HeadInv` at a head, from the entry's facts, the run so far (`LRun`) and
  the site's vtable (`ProveVt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions psSize)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.Prove (ProveVt)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **The kit's context** of a call `c` with its local area at `l`: the runtime, the dispatch's
parameters, the frame's base `l`, the callees' stack the call's below `l`. -/
def LCall.ctx [Kraken.Labels] (c : LCall) (l : BitVec 64) : ProverX64V3Clmul.DispKit.DispCtx :=
  ⟨c.rt, ⟨c.X.T, c.X.p, c.X.wp, c.X.it, c.X.cell, c.X.w0, c.X.tbs, c.X.off⟩, l, c.lo,
    l.toNat - c.lo.toNat + 8⟩

end

public section

variable [Kraken.Labels] {c : LCall} {l : BitVec 64} {K : ProverX64V3Clmul.DispKit.DispSite}
  {lines : Nat → BitVec 64 × Nat} {d : MachineData}

/-- The kit's shared bytes are the dispatch's. -/
theorem shared_kit {q : BitVec 64}
    (h : (c.ctx l).X.Shared lines d.dmem q) : c.X.Shared lines d.dmem q := by
  rcases h with (h | h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr (.inl h)

/-- The kit's fixed bytes are the dispatch's. -/
theorem fixed_kit {q : BitVec 64} (h : (c.ctx l).X.Fixed d.dmem q) : c.X.Fixed d.dmem q := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

omit [Kraken.Labels] in
/-- A byte of the proof's block at the entry is one of the transcript's blocks. -/
theorem proofB_blocks {p : BitVec 64} (hp : ProofB c p) : InRegions c.h.blocks p := by
  obtain ⟨r, hr, hin⟩ := hp
  exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hin⟩

/-- A byte of one of the entry's lines is one of the dispatch's shared bytes. -/
theorem oldLine_shared {p : BitVec 64} (hp : oldLine c p) : c.X.Shared c.lines c.m0.dmem p := by
  obtain ⟨i, hi, hin⟩ := hp
  exact .inl (.inr (.inr ⟨i, hi, hin⟩))

namespace LEntry

variable (he : LEntry c)
include he

/-- The local area's base is above the call's stack's lowest byte. -/
theorem lo_le (hl : LocOk c l) : c.lo.toNat ≤ l.toNat := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨-, -, -, hl4⟩ := hl
  omega

/-- **The local area is the kit's frame**: the callees' stack below it, `16`-aligned. -/
theorem frameOk_of (hl : LocOk c l) (hK : K.fsz = locBytes) :
    ProverX64V3Clmul.DispKit.FrameOk K (c.ctx l) := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  have hlo := he.lo_le hl
  obtain ⟨hl1, -, hl3, -⟩ := hl
  have hlb : locBytes = 74480 := rfl
  refine ⟨show 8 ≤ l.toNat - c.lo.toNat + 8 by omega, ?_, ?_, by rw [hK]; decide, hl1⟩
  · show c.lo.toNat + (l.toNat - c.lo.toNat + 8 - 8) = l.toNat
    omega
  · show l.toNat + K.fsz ≤ 2 ^ 64
    rw [hK]
    omega

/-- **The kit's call's stack is the call's.** -/
theorem stk_stack (hl : LocOk c l) (hK : K.fsz = locBytes) {q : BitVec 64}
    (hq : K.Stk (c.ctx l) q) : scratchRet c.m0 c.N q := by
  rw [(he.frameOk_of hl hK).stk_iff] at hq
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨-, -, hl3, -⟩ := hl
  rw [he.stack_iff]
  have hlb : locBytes = 74480 := rfl
  have : (c.ctx l).base.toNat = l.toNat := rfl
  have : (c.ctx l).lo.toNat = c.lo.toNat := rfl
  rw [hK] at hq2
  constructor <;> omega

/-- The gifts of the run are off the call's stack. -/
theorem gift_off {p : BitVec 64} (hp : oldLine c p ∨ ProofB c p) : ¬scratchRet c.m0 c.N p :=
  fun hs ↦ hp.elim (fun h ↦ he.shared p (.inl hs) (oldLine_shared h))
    (fun h ↦ (he.psOff p (.inr (proofB_blocks h))).1 hs)

/-- **A read byte, data memory at the entry, is none the run may hand out.** -/
theorem rd_notProv {p : BitVec 64} (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) :
    ¬Prov c p := by
  obtain ⟨ho, -, -, -, hb, hx, -⟩ := he.rd p hp
  rintro (h | h | h | h)
  · exact ho h
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h
  · exact hx (oldLine_shared h)
  · exact hb (proofB_blocks h)

/-- A read byte is none of the bytes the run writes. -/
theorem rd_notWr {p : BitVec 64} (hp : c.Rd p) : ¬Wr c p := by
  obtain ⟨-, hs, hr, hps, -, hx, -⟩ := he.rd p hp
  rintro (h | h | h | h | h)
  · exact hs h
  · exact hr ⟨_, List.mem_cons_self .., h⟩
  · obtain ⟨b, hb, hin⟩ := h
    exact hr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ hb))), hin⟩
  · exact hps h
  · exact hx (.inl h)

end LEntry

variable {bl : List ProverAsm.Statement.TranscriptTier.Region} {sp' : Sponge} {pf' : List UInt8}
  {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {σc : RtState}

/-- **The read bytes keep their values** along the run. -/
theorem LRun.rd_get (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : d.dmem.get? p = c.m0.dmem.get? p := by
  refine h.frame.get_eq (he.rd p hp).1 ?_ ?_ hm
  · rintro (hw | hw | ⟨b, hb, hin⟩)
    · exact he.rd_notWr hp hw
    · exact (he.rd p hp).2.2.2.2.1 (proofB_blocks hw)
    · exact he.rd_notProv hp hm ((h.blocks b hb).2.2 p hin)
  · rintro (hg | hg)
    · exact (he.rd p hp).2.2.2.2.2.1 (oldLine_shared hg)
    · exact (he.rd p hp).2.2.2.2.1 (proofB_blocks hg)

/-- **A read byte is not shared** along the run. -/
theorem LRun.rd_notShared (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : ¬c.X.Shared lines d.dmem p := fun hs ↦ by
  rcases Disp.shared_iff.mp hs with hf | ⟨i, hi, hin⟩
  · exact (he.rd p hp).2.2.2.2.2.1 (Disp.shared_iff.mpr (.inl ((Disp.fixed_congr h.arr p).mp hf)))
  · exact he.rd_notProv hp hm (h.linesFrom i hi p hin)

/-- **The kit's context at a head**: from the entry's facts, the local area at `l`, the run so
far and the site's vtable, the kit's `HeadInv` for a site whose frame is the local area. -/
theorem headInv_of (he : LEntry c) (hl : LocOk c l) (hK : K.fsz = locBytes)
    (h : LRun c lines bl sp' pf' pv σc d) (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp) :
    ProverX64V3Clmul.DispKit.HeadInv K (c.ctx l) σc lines d := by
  have hdisp := h.disp
  have hst : ∀ {q}, K.Stk (c.ctx l) q → scratchRet c.m0 c.N q := he.stk_stack hl hK
  refine ⟨he.frameOk_of hl hK, fun q hq ↦ h.frame.1 _ (he.stack_mapped (hst hq)),
    fun q hq hs ↦ h.stackX q (.inl (hst hq)) (shared_kit hs),
    fun q hq ↦ ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt h.frame
      (fun _ hp ↦ he.gift_off hp) (hst hq),
    fun l' hl' i hi hq ↦ he.rt.2.2.2.2.2 l' hl' i hi (hst hq),
    ⟨h.frame.2.1, h.frame.2.2.1, h.frame.2.2.2.2.2⟩, hdisp.pub, hdisp.pool, hdisp.tls,
    fun q hs ↦ hdisp.own q (shared_kit hs), fun q hs ↦ hdisp.mapped q (shared_kit hs),
    fun i hi q hq hf ↦ hdisp.linesApart i hi q hq (fixed_kit hf), ⟨?_, fun i hi ↦ ?_⟩⟩
  · -- the vtable's `call` slot, read bytes the run keeps
    refine ⟨hvt.1.1.of_agree fun i hi ↦ ?_, hvt.1.2⟩
    have hrd := hvt.2.2 (40 + i) (by omega)
    rw [← ProverX64V3Clmul.DispKit.add_add_ofNat] at hrd
    exact h.rd_get he hrd (hvt.1.1.1 i hi)
  · have hrd := hvt.2.2 (40 + i) (by omega)
    rw [← ProverX64V3Clmul.DispKit.add_add_ofNat] at hrd
    have hm := hvt.1.1.1 i hi
    exact ⟨fun hs ↦ (he.rd _ hrd).2.1 (hst hs), fun hs ↦ h.rd_notShared he hrd hm (shared_kit hs)⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
