module

public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Own.Walks
public import ProverX64V3Clmul.Execute.SegRun.Frame

/-!
# `Prediction::own` (x86-64): the call and its entry facts

A call of `Prediction::own` (`Call`): the runtime, the callees' stack `S`, the runtime's state, the
prediction and its cursors' `Vec`s, the entry state. Its outer memory `Out` is the runtime's and the
`S` bytes below the frame that `malloc` and `free` use; `Heapish` the bytes an allocator may hand
out. `Entry` is `OwnPre`; the regions the function reads or writes are clean (`Clean`): not
wrapping, data memory, none of their bytes outer memory.

`RtNow c σ' blocks d`: the runtime at `σ'` in `d`, its memory heapish, the function's live blocks
`blocks` before the caller's, each handed out from the entry. A leaf or a call that writes only
bytes that are none of the runtime's or a GOT slot's (`ByteSafe`) keeps it (`RtNow.keep`).

The frame's facts are `SegRun.Fr`'s, at `ownFrame` (`Call.fr`). Every call into the runtime is made with RSP at the
frame's base (`rtPre_call`, `callEff_rt`), so the callee's stack of `S` bytes is the outer memory below the frame. The
function's run keeps the memory of its entry (`RunCfg.Full`), so its cuts release nothing.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned InRegions)
open ProverAsm.Model.Segments (Prediction)

@[expose] public section

/-- A call of `Prediction::own`. -/
structure Call (A : Type) where
  rt : Runtime
  S : Nat
  σ : RtState
  p : Prediction A
  hc : VecHdr
  hd : VecHdr
  m0 : MachineData

namespace Call

variable {A : Type}

/-- The result's address. -/
abbrev out (c : Call A) : BitVec 64 := reg c.m0 .rdi

/-- The prediction's address. -/
abbrev pr (c : Call A) : BitVec 64 := reg c.m0 .rsi

/-- The frame's base, `frameSize` below the entry's RSP. -/
abbrev base (c : Call A) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The cursors' count. -/
abbrev nn (c : Call A) : Nat := min c.p.at2.cursors.length c.p.dcur.length

/-- A block of the cursors' bytes, `malloc(8 n)`. -/
abbrev blk (c : Call A) : Nat := 8 * c.nn

/-- The call as a function's frame (`SegRun.Fr`): `ownFrame` bytes, its callees on `S`. -/
abbrev fr (c : Call A) : Fr := ⟨c.rt, c.S, ownFrame, c.σ, c.m0⟩

end Call

variable {A : Type}

/-- The function's outer memory: the runtime's, and the `S` bytes below the frame its callees use. -/
abbrev Out (c : Call A) : BitVec 64 → Prop := c.fr.Out

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
abbrev Heapish (c : Call A) : BitVec 64 → Prop := c.fr.Heapish

/-- A region the function may touch, as it was at the entry (`Fr.Clean`). -/
abbrev Clean (c : Call A) : BitVec 64 → Nat → Prop := c.fr.Clean

/-- The footprint of a call into the runtime at `σ'` from `d1`. -/
abbrev rtFoot (c : Call A) : RtState → MachineData → (BitVec 64 → Prop) → BitVec 64 → Prop := c.fr.rtFoot

/-- **The entry's facts**: `OwnPre`. -/
abbrev Entry [Kraken.Labels] (c : Call A) : Prop := OwnPre c.rt c.S c.σ c.p c.hc c.hd c.m0

/-- **The runtime at `σ'` in `d`** (`Fr.RtNow`), the function's live blocks `blocks` before the caller's. -/
structure RtNow [Kraken.Labels] (c : Call A) (σ' : RtState) (blocks : List (BitVec 64 × Nat))
    (d : MachineData) : Prop extends c.fr.RtNow σ' blocks d where
  list : σ'.live = blocks ++ c.σ.live

end

public section

variable {A : Type} [Kraken.Labels] {c : Call A}

/-! ## The entry's regions -/

namespace Entry

variable (he : Entry c)
include he

theorem rsp_toNat : (c.S + ownFrame) ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 (c.S + ownFrame)).toNat = (rspOf c.m0).toNat - (c.S + ownFrame) ∧
    c.base.toNat = (rspOf c.m0).toNat - frameSize := Fr.Ok.rsp_toNat (f := c.fr) he.rt

/-- The frame is clean. -/
theorem frame_clean : Clean c c.base (frameSize + 8) := Fr.Ok.frame_clean (f := c.fr) he.rt

omit he in
/-- A read-only area of the precondition is clean. -/
theorem clean_of_area {b : BitVec 64} {n : Nat} (ha : OwnArea c.S c.σ c.m0 b n) : Clean c b n :=
  Fr.clean_of_bytes ha.2.1 fun i hi ↦ ⟨ha.1 i hi, ha.2.2.2 i hi, ha.2.2.1 i hi⟩

/-- A read-only area of the precondition, not empty, is apart from the frame. -/
theorem area_frame {b : BitVec 64} {n : Nat} (ha : OwnArea c.S c.σ c.m0 b n) (hn : 0 < n) :
    Apart c.base (frameSize + 8) b n := Fr.Ok.apart_frame (f := c.fr) he.rt hn ha.2.2.1

theorem out_clean : Clean c c.out 16 := by
  obtain ⟨h1, h2, h3, -⟩ := he.rsp_toNat
  refine Fr.clean_of_bytes he.outNoWrap fun i hi ↦
    ⟨he.out i hi, he.outOwn _ ⟨_, List.mem_singleton_self _, inRange_of_lt _ hi⟩, fun h ↦ ?_⟩
  have hnw := he.outNoWrap
  have hap := he.outStack
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [h3] at hap
  change InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + ownFrame)) (c.S + ownFrame + 8)
    (reg c.m0 .rdi + BitVec.ofNat 64 i) at h
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega)] at h
  omega

theorem out_frame : Apart c.base (frameSize + 8) c.out 16 := by
  show Apart c.base (frameSize + 8) (reg c.m0 .rdi) 16
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hF : ownFrame = 128 := rfl
  have hap := he.outStack
  unfold Apart at hap ⊢
  rw [h3] at hap
  rw [h4]
  simp only [frameSize] at *
  omega

theorem pred_clean : Clean c c.pr predBytes := Entry.clean_of_area he.predArea

theorem low_clean : Clean c (addrOf ownLowLabel) 4 := Entry.clean_of_area he.low

/-- A GOT slot of the runtime is clean. -/
theorem got_clean {l : Label} (hl : l ∈ runtimeSyms) : Clean c (gotAddr l) 8 :=
  Fr.Ok.got_clean (f := c.fr) he.rt hl

/-- The runtime at the entry. -/
theorem rtNow : RtNow c c.σ [] c.m0 := ⟨Fr.Ok.rtNow (f := c.fr) he.rt, rfl⟩

/-! ## Calls from the frame's base -/

/-- A heapish byte is not on the call's stack or its return address. -/
theorem not_scratchRet_of_heapish {a : BitVec 64} (h : Heapish c a) : ¬scratchRet c.m0 (c.S + ownFrame) a :=
  Fr.Ok.not_scratchRet_of_heapish (f := c.fr) he.rt h

/-- The callee's stack is in the function's stack. -/
theorem scratch_sub {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratchRet d c.S a) : scratchRet c.m0 (c.S + ownFrame) a := Fr.Ok.scratch_sub (f := c.fr) he.rt hd h

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre_call {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) (hd : rspOf d = c.base) (hk : Kept c.m0.dmem d.dmem) :
    RtPre c.rt c.S σ' d := Fr.Ok.rtPre_call (f := c.fr) he.rt hrt.toRtNow hd (Kept.toRel hk)

/-- A byte of a clean region is not on the callee's stack below the frame. -/
theorem not_scratch_clean {d : MachineData} (hd : rspOf d = c.base) {b : BitVec 64} {n : Nat}
    (hc : Clean c b n) {i : Nat} (hi : i < n) : ¬scratch d c.S (b + BitVec.ofNat 64 i) :=
  Fr.Ok.not_scratch_clean (f := c.fr) he.rt hd hc hi

/-- The frame's bytes are safe. -/
theorem safe_frame {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {i : Nat}
    (hi : i < frameSize + 8) : ByteSafe σ' (c.base + BitVec.ofNat 64 i) :=
  Fr.Ok.safe_frame (f := c.fr) he.rt hown hi

/-- The result's bytes are safe. -/
theorem safe_out {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p) {i : Nat} (hi : i < 16) :
    ByteSafe σ' (c.out + BitVec.ofNat 64 i) :=
  ⟨Fr.not_own_clean hown he.out_clean hi, fun ⟨l, hl, j, hj, he'⟩ ↦
    he.outGot l hl j hj (he' ▸ inRange_of_lt _ hi)⟩

end Entry

/-! ## The runtime -/

/-- **The runtime after writes it allows** (`Fr.RtNow.keep`). -/
theorem RtNow.keep {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}
    (h : RtNow c σ' bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ByteSafe σ' a) (hRm : ∀ a, R a → (d.dmem.get? a).isSome) :
    RtNow c σ' bl d' := ⟨h.toRtNow.keep hs hk hR hRm, h.list⟩

/-- **The runtime after no new block**: the live blocks unchanged. -/
theorem RtNow.same {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hk : Kept c.m0.dmem d1.dmem)
    {S : Nat} (hpost : RtPost c.rt S σ' σ'' (fun _ ↦ False) d1 d2) (hlive : σ''.live = σ'.live)
    (hh : HoleKept d1 d2) : RtNow c σ'' bl d2 :=
  ⟨hrt.toRtNow.same (Kept.toRel hk) hpost hlive hh, hlive.trans hrt.list⟩

/-- **After an allocation**: `malloc` from `d1` handed out `p`, `n` bytes, and took the runtime
from `σ'` to `σ''`; `RtNow` with the block live. -/
theorem RtNow.alloc (he : Entry c) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1)
    (hk : Kept c.m0.dmem d1.dmem) (hpost : RtPost c.rt c.S σ' σ'' (fun _ ↦ False) d1 d2)
    {p : BitVec 64} {n : Nat} (hH : Handed c.S σ' σ'' (fun _ ↦ False) d1 d2 p n)
    (hlive : σ''.live = (p, n) :: σ'.live) (hh : HoleKept d1 d2) :
    RtNow c σ'' ((p, n) :: bl) d2 :=
  ⟨hrt.toRtNow.alloc he.rt (Kept.toRel hk) hpost hH hlive hh, by rw [hlive, hrt.list]; rfl⟩

/-- **A call into the runtime is a `CallEff`** that releases nothing: from `d1` (RSP the frame's base, `RtNow`), its
return with `G` given, `G` heapish; the caller's regions mapped and none of their bytes the
runtime's, on the callee's stack or in `G`. -/
theorem callEff_rt (he : Entry c) {σ' σ'' : RtState} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} (hrt : RtNow c σ' bl d1) (hd : rspOf d1 = c.base)
    (hk0 : Kept c.m0.dmem d1.dmem) {G R : BitVec 64 → Prop} (hG : ∀ a, G a → Heapish c a)
    (hpost : RtPostRel c.rt c.S σ' σ'' G R d1 d2) (hk : Kept d1.dmem d2.dmem)
    {E : Env} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬σ'.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 c.S (b + BitVec.ofNat 64 i) ∧
        ¬G (b + BitVec.ofNat 64 i)) :
    CallEff E (Out c) c.m0 B g' p clim (rtFoot c σ' d1 G) d1 d2 :=
  have h := Fr.callEff_rt (f := c.fr) (B := B) (g' := g') (p := p) (clim := clim) he.rt hrt.toRtNow hd (Kept.toRel hk0) hG
    ⟨⟨hpost.1.1, fun p _ hp ↦ hk p hp⟩, hpost.2⟩ hmapped happ
  ⟨h.frame, h.rc, h.apart, hk, h.saved⟩

end

end ProverX64V3Clmul.Execute.SegRun.Own
