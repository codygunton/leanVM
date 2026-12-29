module

public import ProverX64V3Clmul.Execute.SegRun.Args.Walks
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Runtime.Ghost.Acc
public import Mathlib.Data.Finset.Card

/-!
# `Prediction::args` (x86-64): the call and its entry facts

A call of `Prediction::args` (`Call`): the run, the runtime, the callee's stack `S`, the runtime's state, the
prediction and its `Vec`s' headers, the entry state. Its outer memory `Out` is the runtime's and the
`S` bytes below the frame that `reserve_rehash` uses; `Heapish` the bytes an allocator may hand
out. `Entry` is `ArgsPreG` and the bytes that the call takes of its run; the regions the function reads or writes are clean (`Clean`): not
wrapping, data memory, none of their bytes outer memory.

`RtNow c σ' blocks d`: the runtime at `σ'` in `d`, its memory heapish, the function's live blocks
`blocks` before the caller's, each handed out from the entry. A leaf that writes only bytes that
are none of the runtime's or a GOT slot's (`ByteSafe`) keeps it (`RtNow.keep`).

The frame's facts are `SegRun.Fr`'s, at `argsFrame` (`Call.fr`). Its call into the runtime is made with RSP at the
frame's base, so the callee's stack of `S` bytes is the outer memory below the frame.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned InRegions)
open ProverAsm.Model.Segments (Prediction Arg)

@[expose] public section

/-- A call of `Prediction::args` in the run `ρ`. -/
structure Call where
  ρ : RunCfg
  rt : Runtime
  S : Nat
  σ : RtState
  p : Prediction Arg
  hc : VecHdr
  hd : VecHdr
  ha : VecHdr
  m0 : MachineData

namespace Call


/-- The call's stack. -/
abbrev n (c : Call) : Nat := c.S + argsFrame

/-- The result's address. -/
abbrev out (c : Call) : BitVec 64 := reg c.m0 .rdi

/-- The prediction's address. -/
abbrev pr (c : Call) : BitVec 64 := reg c.m0 .rsi

/-- The frame's base, `frameSize` below the entry's RSP. -/
abbrev base (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The arguments' count. -/
abbrev nArgs (c : Call) : Nat := c.p.args.length

/-- The iteration `k` (RDX). -/
abbrev kk (c : Call) : Nat := (reg c.m0 .rdx).toNat

/-- The table's header in the frame. -/
abbrev hdr (c : Call) : BitVec 64 := c.base + 40#64

end Call


/-- The call as a function's frame (`SegRun.Fr`): `argsFrame` bytes, its callees on `S`. -/
abbrev Call.fr (c : Call) : Fr := ⟨c.rt, c.S, argsFrame, c.σ, c.m0⟩

/-- The function's outer memory: the runtime's, and the `S` bytes below the frame its callees use. -/
abbrev Out (c : Call) : BitVec 64 → Prop := c.fr.Out

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
abbrev Heapish (c : Call) : BitVec 64 → Prop := c.fr.Heapish

/-- A region the function may touch, as it was at the entry (`Fr.Clean`). -/
abbrev Clean (c : Call) : BitVec 64 → Nat → Prop := c.fr.Clean

/-- `At2` at a cut of the function: its frame, its outer memory, the runtime's memory released. -/
abbrev AtC [Host] (k : Nat) (c : Call) (H : (Nat → BitVec 64) → BitVec 64 → Prop) (B : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel

/-- **The entry's facts**: `ArgsPreG`; the runtime is the run's; the bytes that the call takes: its stack and the result to write; to read, the prediction, its
arguments, the empty table and the constants. Nothing that it may write is frozen. -/
structure Entry [Kraken.Labels] (c : Call) : Prop extends ArgsPreG c.rt c.S c.σ c.p c.hc c.hd c.ha c.m0 where
  rtE : c.rt = c.ρ.rt
  stkE : c.ρ.OnStk (c.S + argsFrame) c.m0
  outE : ∀ d q, InRange c.out 32 q → c.ρ.Rd d q ∧ c.ρ.Wr d q
  predE : ∀ d q, InRange c.pr predBytes q → c.ρ.Rd d q
  argsE : ∀ d q, InRange c.ha.ptr (argBytes * c.p.args.length) q → c.ρ.Rd d q
  tableE : ∀ d q, InRange (addrOf emptyTableLabel) 32 q → c.ρ.Rd d q
  constsE : ∀ x ∈ argsConsts, ∀ d q, InRange (addrOf x.1) 16 q → c.ρ.Rd d q
  thaw : Thaw c.ρ c.σ (c.S + argsFrame) c.m0 (InRange c.out 32)

/-- **The runtime at `σ'` in `d`** (`Fr.RtNow`), the live blocks the function's `blocks` and the caller's in some
order, as `ArgsPost` counts them. -/
structure RtNow [Kraken.Labels] (c : Call) (σ' : RtState) (blocks : List (BitVec 64 × Nat))
    (d : MachineData) : Prop extends c.fr.RtNow σ' blocks d where
  perm : σ'.live.Perm (blocks ++ c.σ.live)

end

public section

variable [Kraken.Labels] {c : Call}

/-! ## The entry's regions -/

namespace Entry

variable (he : Entry c)
include he

theorem rsp_toNat : (c.S + argsFrame) ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 (c.S + argsFrame)).toNat = (rspOf c.m0).toNat - (c.S + argsFrame) ∧
    c.base.toNat = (rspOf c.m0).toNat - frameSize := Fr.Ok.rsp_toNat (f := c.fr) he.rt

/-- The frame is clean. -/
theorem frame_clean : Clean c c.base (frameSize + 8) := Fr.Ok.frame_clean (f := c.fr) he.rt

omit he in
/-- A read-only area of the precondition is clean. -/
theorem clean_of_area {b : BitVec 64} {n : Nat} (ha : ArgsArea c.S c.σ c.m0 b n) : Clean c b n :=
  Fr.clean_of_bytes ha.2.1 fun i hi ↦ ⟨ha.1 i hi, ha.2.2.2 i hi, ha.2.2.1 i hi⟩

/-- A read-only area of the precondition, not empty, is apart from the frame. -/
theorem area_frame {b : BitVec 64} {n : Nat} (ha : ArgsArea c.S c.σ c.m0 b n) (hn : 0 < n) :
    Apart c.base (frameSize + 8) b n := Fr.Ok.apart_frame (f := c.fr) he.rt hn ha.2.2.1

theorem out_clean : Clean c c.out 32 := by
  obtain ⟨h1, h2, h3, -⟩ := he.rsp_toNat
  refine Fr.clean_of_bytes he.outNoWrap fun i hi ↦
    ⟨he.out i hi, he.outOwn _ ⟨_, List.mem_singleton_self _, inRange_of_lt _ hi⟩, fun h ↦ ?_⟩
  have hnw := he.outNoWrap
  have hap := he.outStack
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [h3] at hap
  change InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + argsFrame)) (c.S + argsFrame + 8)
    (reg c.m0 .rdi + BitVec.ofNat 64 i) at h
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega)] at h
  omega

theorem out_frame : Apart c.base (frameSize + 8) c.out 32 := by
  show Apart c.base (frameSize + 8) (reg c.m0 .rdi) 32
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF : argsFrame = 224 := rfl
  have hap := he.outStack
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [h4]
  simp only [frameSize] at *
  omega

theorem pred_clean : Clean c c.pr predBytes := Entry.clean_of_area he.predArea

theorem args_clean : Clean c c.ha.ptr (argBytes * c.p.args.length) := Entry.clean_of_area he.argsArea

theorem table_clean : Clean c (addrOf emptyTableLabel) 32 := Entry.clean_of_area he.table

theorem const_clean {q : Label × List UInt8} (hq : q ∈ argsConsts) : Clean c (addrOf q.1) 16 :=
  Entry.clean_of_area (he.consts q hq).1

theorem base_sub : c.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + argsFrame) :=
  Fr.Ok.base_sub (f := c.fr) he.rt

/-- The result's bytes are safe. -/
theorem safe_out {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {i : Nat} (hi : i < 32) :
    ByteSafe σ' (c.out + BitVec.ofNat 64 i) :=
  ⟨Fr.not_own_clean hown he.out_clean hi, fun ⟨l, hl, j, hj, he'⟩ ↦
    he.outGot l hl j hj (he' ▸ inRange_of_lt _ hi)⟩

/-- The frame's bytes are safe. -/
theorem safe_frame {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {i : Nat}
    (hi : i < frameSize + 8) : ByteSafe σ' (c.base + BitVec.ofNat 64 i) :=
  Fr.Ok.safe_frame (f := c.fr) he.rt hown hi

/-- The runtime at the entry. -/
theorem rtNow : RtNow c c.σ [] c.m0 := ⟨Fr.Ok.rtNow (f := c.fr) he.rt, .refl _⟩

/-- **The arguments are at most `2 ^ 32`**: their offsets are distinct and below it. -/
theorem nArgs_le : c.nArgs ≤ 2 ^ 32 := by
  have h1 : (c.p.args.map (·.1)).toFinset ⊆ Finset.range (2 ^ 32) := fun o ho ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
    exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (he.fits a ha))
  have h2 := Finset.card_le_card h1
  rwa [List.toFinset_card_of_nodup he.nodup, List.length_map, Finset.card_range] at h2

end Entry

/-! ## The runtime -/

/-- **The runtime after writes it allows** (`Fr.RtNow.keep`). -/
theorem RtNow.keep {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (h : RtNow c σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ByteSafe σ' a) (hRm : ∀ a, R a → (d.dmem.get? a).isSome) :
    RtNow c σ' bl d' := ⟨h.toRtNow.keep hs hk hR hRm, h.perm⟩

end

end ProverX64V3Clmul.Execute.SegRun.Args
