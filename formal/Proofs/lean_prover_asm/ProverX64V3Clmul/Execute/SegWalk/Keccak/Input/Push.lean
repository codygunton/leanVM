module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Call
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushStep
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: the lanes' push

At the push (5749, `AtPush`), from the reads' end `m` in the runtime `σ1`: memory changed only in
`FrOff c lOk`, `keccak_steps`' `RawVecInner` (its first 16 bytes) and, given to `grow_one`, its old
block; the runtime at `σ2`, `keccak_steps`' header `hk2` with room, its block `hk2`'s, live, the old
one or one handed out; the old elements carried; the lanes at `528(%rsp)` and `848(%rsp)`. The walk
`wP` stores the lanes as the new element and the length one more: `Rounds` at 5769.

- `Solid`'s use: each region the contract keeps apart from `keccak_steps`' block (the frame, the
  callees' stack, the machine's, `TABLE`, the rows') is data memory none of `σ1`'s and apart from
  the old block, so apart from the new one whether old or handed out (`blk2_apart`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState KeccakFlags)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)

@[expose] public section

/-- **At the push** (5749), at `d`, from the reads' end `m` in `σ1` (see the module's doc). -/
structure AtPush [Kraken.Labels] (c : OpCtx) (σ1 : RtState) (m : MachineData) (la : BitVec 64)
    (hk : VecHdr) (ks : Array KeccakState) (lanes : KeccakState) (fill : Nat) (σ2 : RtState)
    (hk2 : VecHdr) (d : MachineData) : Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2 (fun p ↦ FrOff c lOk p ∨ InRange la 16 p)
    (InRegions (hk.block lanesBytes)) m d
  kept : Kept m.dmem d.dmem
  rsp : rspOf d = c.R
  df : d.df = false
  r15 : reg d .r15 = reg m .r15
  rbx : reg d .rbx = BitVec.ofNat 64 ks.size
  hdr : VecHdrAt d.dmem la hk2 ks.size
  room : ks.size < hk2.cap.toNat
  cap63 : lanesBytes * hk2.cap.toNat < 2 ^ 63
  live : BlocksLive σ2 d.dmem (hk2.block lanesBytes)
  old : ∀ i < lanesBytes * ks.size,
    d.dmem.get? (hk2.ptr + BitVec.ofNat 64 i) = m.dmem.get? (hk.ptr + BitVec.ofNat 64 i)
  swap : LiveSwap σ1 σ2 (hk.block lanesBytes) (hk2.block lanesBytes)
  handed : hk2 = hk ∨
    ∀ b ∈ hk2.block lanesBytes, Handed (c.S + 8) σ1 σ2 (InRegions (hk.block lanesBytes)) m d b.1 b.2
  lanesW : ∀ i (hi : i < 25),
    WordAt d.dmem (c.R + BitVec.ofNat 64 (528 + 8 * i)) 8 lanes[i].toNat ∧
      WordAt d.dmem (c.R + BitVec.ofNat 64 (848 + 8 * i)) 8 lanes[i].toNat
  /-- The input's fill, for the row. -/
  fillW : WordAt d.dmem (c.R + BitVec.ofNat 64 1792) 8 fill
  /-- The hole left alone since the reads' end (`AfterIn.hole`, `grow_one`'s `GrownPost`). -/
  hole : HoleKept m d

end

public section

variable [Host] {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk2 : VecHdr} {ks : Array KeccakState}
  {s : SegMem GPow} {m : MachineData} {σ1 σ2 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

omit [Host] in
/-- **The new block is apart from a solid region** (data memory none of `σ1`'s, apart from the old
block): the old block is, and so is a block handed out of the runtime's memory, unmapped memory or
the old block. -/
theorem blk2_apart {d : DataMem} (hfr : hk2 = hk ∨
      ∀ b ∈ hk2.block lanesBytes, FreshIn σ1 d (hk.block lanesBytes) b)
    (hnw : ∀ q ∈ hk.block lanesBytes, NoWrap q.1 q.2)
    (hnw2 : ∀ q ∈ hk2.block lanesBytes, NoWrap q.1 q.2 ∧ 0 < q.2) {x : Region}
    (hx : Solid σ1 d (hk.block lanesBytes) x) :
    ∀ b ∈ hk2.block lanesBytes, Apart b.1 b.2 x.1 x.2 := by
  intro b hb
  rcases hfr with rfl | hf
  · exact apart_symm (hx.apart b hb)
  · exact apart_symm (hx.apart_fresh hnw (hnw2 b hb).1 (hnw2 b hb).2 (hf b hb))

omit [Host] in
/-- A handed block is fresh. -/
theorem fresh_of_handed {S : Nat} {G : BitVec 64 → Prop} {d d' : MachineData}
    (h : hk2 = hk ∨ ∀ b ∈ hk2.block lanesBytes, Handed S σ1 σ2 G d d' b.1 b.2)
    (hG : ∀ p, G p → InRegions (hk.block lanesBytes) p) :
    hk2 = hk ∨ ∀ b ∈ hk2.block lanesBytes, FreshIn σ1 d.dmem (hk.block lanesBytes) b :=
  h.imp_right fun h b hb p hp ↦ (handed_byte (h b hb) hp).1.imp_right (Or.imp_right (hG p))

omit [Host] in
/-- A `Vec`'s block: positive, not wrapping (from `BlocksLive`). -/
theorem blk_pos {σ : RtState} {d : DataMem} {h : VecHdr} (hb : BlocksLive σ d (h.block lanesBytes)) :
    ∀ q ∈ h.block lanesBytes, NoWrap q.1 q.2 ∧ 0 < q.2 := by
  intro q hq
  refine ⟨(hb q hq).2.2, ?_⟩
  unfold VecHdr.block at hq
  split at hq
  · cases hq
  · next h0 =>
    rw [List.mem_singleton.1 hq]
    have hc0 : h.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq e)
    show 0 < lanesBytes * h.cap.toNat
    rw [show lanesBytes = 200 from rfl]
    omega

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
