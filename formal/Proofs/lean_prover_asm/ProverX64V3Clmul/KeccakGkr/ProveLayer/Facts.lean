module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Cuts
public import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees

/-!
# `prove_layer`'s call and its entry facts (x86-64)

A call of `prove_layer` (`LCall`): the runtime, the stack `N`, the runtime's state, the dispatch's
parameters and lines, the read bytes `Rd`, the model's witness and claim, the claim's, the
scratch's blocks, the transcript, the entry state. `LEntry` is `ProveLayerPre` for it (the
witness's 88 bytes read bytes among its facts, `WitObj`, amendment A8).

- `Out`, the outer memory of `At2`: the runtime's, the stack below the frame's `48` bytes (the local
  area and the callees' stacks), and the bytes the dispatches may write (`X.W` of the entry's
  lines, in the entry's memory).
- `Hl`, the frame's heap part: what `ProveLayerPost`'s `RtPost` lets the call write besides the
  stack: the result, the scratch's blocks, the transcript, its proof's block, `X.W`.
- `LocOk`, the local area's base: `16`-aligned, its offset `16` `32`-aligned, between `74536` and
  `74552` bytes below the entry's RSP.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt)
open ProverAsm.Statement (TablesAt tableRegions)
open ProverX64V3Clmul.KeccakGkr.Prove
open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (KeccakClaim)

@[expose] public section

/-- A call of `prove_layer`. -/
structure LCall where
  rt : Runtime
  N : Nat
  σ : RtState
  X : ProverX64V3Clmul.Mle.FillTab.Disp
  lines : Nat → BitVec 64 × Nat
  Rd : BitVec 64 → Prop
  w : ProverAsm.Model.KeccakGkr.Witness.WitnessM
  cl : KeccakClaim
  pb : BitVec 64 × Nat
  wb : BitVec 64 × Nat
  tb : BitVec 64 × Nat
  pdb : BitVec 64 × Nat
  sp : Sponge
  pf : List UInt8
  os : List (List UInt8)
  h : PsHeap
  m0 : MachineData

namespace LCall

/-- The result's address (RDI). -/
abbrev out (c : LCall) : BitVec 64 := reg c.m0 .rdi

/-- The transcript's address (RSI). -/
abbrev ps (c : LCall) : BitVec 64 := reg c.m0 .rsi

/-- The witness's address (RDX). -/
abbrev wit (c : LCall) : BitVec 64 := reg c.m0 .rdx

/-- The scratch's address (RCX). -/
abbrev scr (c : LCall) : BitVec 64 := reg c.m0 .rcx

/-- The claim's address (R9). -/
abbrev ca (c : LCall) : BitVec 64 := reg c.m0 .r9

/-- The regions `ProveLayerPre` states the call touches. -/
def rs (c : LCall) : List Region :=
  (c.out, 456) :: (c.scr, 48) :: (c.ca, 456) :: scratchBlocks c.tb c.pdb ++ claimBlocks c.pb c.wb

/-- The frame's region's base (ghost `17`): `48` below the entry's RSP. -/
abbrev base (c : LCall) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 48

/-- The call's stack's lowest byte. -/
abbrev lo (c : LCall) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 c.N

end LCall

/-- **The witness's 88 bytes** (amendment A8, `ProveLayerPre`'s third fact): read bytes, data
memory, not wrapping. -/
def WitObj (c : LCall) : Prop :=
  NoWrap c.wit 88 ∧ ∀ i < 88, c.Rd (c.wit + BitVec.ofNat 64 i) ∧
    (c.m0.dmem.get? (c.wit + BitVec.ofNat 64 i)).isSome

/-- **The entry's facts**: `ProveLayerPre`. -/
abbrev LEntry [Kraken.Labels] (c : LCall) : Prop :=
  ProveLayerPre c.rt c.N c.σ c.X c.lines c.Rd c.w c.cl c.pb c.wb c.tb c.pdb c.sp c.pf c.os c.h c.m0

/-- **The outer memory**: the runtime's, the `N - 48` bytes of stack below the frame's region, the
bytes the dispatches may write. -/
def Out [Kraken.Labels] (c : LCall) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange c.lo (c.N - 48) a ∨ c.X.W c.lines c.m0.dmem a

/-- **The frame's heap part**: `ProveLayerPost`'s writes besides the stack. -/
def Hl [Kraken.Labels] (c : LCall) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ p ↦
  InRange c.out 456 p ∨ InRegions (scratchBlocks c.tb c.pdb) p ∨ InRange c.ps psSize p ∨
    InRegions (c.h.proof.block 1) p ∨ c.X.W c.lines c.m0.dmem p

/-- **The local area's base** `l`: `16`-aligned, `l + 16` `32`-aligned, its `74480` bytes below
the frame's `56` with at most `16` bytes between. -/
def LocOk (c : LCall) (l : BitVec 64) : Prop :=
  l.toNat % 16 = 0 ∧ (l.toNat + 16) % 32 = 0 ∧ l.toNat + 74536 ≤ (rspOf c.m0).toNat ∧
    (rspOf c.m0).toNat ≤ l.toNat + 74552

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : LCall) : Nat → BitVec 64 := entryG c.m0 48 elabs

end

/-! ## The entry's facts, by name -/

public section

variable [Kraken.Labels] {c : LCall}

namespace LEntry

variable (he : LEntry c)
include he

theorem tc : TCallPre c.rt c.N c.σ c.X c.lines c.ps c.sp c.pf c.os c.h c.rs c.m0 := he.1

theorem rt : RtPre c.rt c.N c.σ c.m0 := he.1.1

theorem df : c.m0.df = false := he.1.2.1

theorem rsp16 : (rspOf c.m0).toNat % 16 = 8 := he.1.2.2.1

theorem psAt : ProverStateAt c.σ c.m0.dmem c.ps c.sp c.pf c.os c.h := he.1.2.2.2.1

theorem rsOk : ∀ r ∈ c.rs, NoWrap r.1 r.2 ∧ Mapped c.m0.dmem r.1 r.2 := he.1.2.2.2.2.2.1

theorem rsApart : c.rs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) := he.1.2.2.2.2.2.2.1

theorem rsOff : ∀ p, InRegions c.rs p → ¬scratchRet c.m0 c.N p ∧
    ¬InRange ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize p ∧
    ¬InRange c.ps psSize p ∧ ¬InRegions c.h.blocks p ∧ ¬c.σ.own p ∧ GotApart p 1 :=
  he.1.2.2.2.2.2.2.2.1

theorem psOff : ∀ p, InRange c.ps psSize p ∨ InRegions c.h.blocks p → ¬scratchRet c.m0 c.N p ∧
    ¬InRange ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize p :=
  he.1.2.2.2.2.2.2.2.2.1

theorem psNoWrap : NoWrap c.ps psSize := he.1.2.2.2.2.2.2.2.2.2.2.1

theorem rcPsOff : ∀ p, InRange ProverAsm.Statement.TranscriptTier.rcAddr
    ProverAsm.Statement.TranscriptTier.rcSize p ∨ InRange c.ps psSize p →
    ¬scratchRet c.m0 c.N p ∧ ¬c.σ.own p := he.1.2.2.2.2.2.2.2.2.2.2.2.1

theorem psGot : GotApart c.ps psSize := he.1.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem disp : ProverX64V3Clmul.Mle.FillTab.DispAt c.X c.σ c.lines c.m0.dmem :=
  he.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem shared : ∀ q, scratchRet c.m0 c.N q ∨
    InRange ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize q ∨
    InRange c.ps psSize q ∨ InRegions c.rs q ∨ InRegions c.h.blocks q →
    ¬c.X.Shared c.lines c.m0.dmem q := he.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem witAt : WitnessMAt c.Rd c.m0.dmem c.wit c.w := he.2.1

theorem rd : ∀ p, c.Rd p → ¬c.σ.own p ∧ ¬scratchRet c.m0 c.N p ∧ ¬InRegions c.rs p ∧
    ¬InRange c.ps psSize p ∧ ¬InRegions c.h.blocks p ∧ ¬c.X.Shared c.lines c.m0.dmem p ∧
    GotApart p 1 := he.2.2.2.1

theorem step : (reg c.m0 .r8).toNat < c.w.shape.depth := he.2.2.2.2.1

theorem scratchAt : ScratchAt c.m0.dmem c.scr c.tb c.pdb := he.2.2.2.2.2.2.1

theorem claimAt : ClaimAt (fun _ ↦ True) c.m0.dmem c.ca c.pb c.wb c.cl := he.2.2.2.2.2.2.2.1

theorem live : ∀ b ∈ scratchBlocks c.tb c.pdb ++ claimBlocks c.pb c.wb, b ∈ c.σ.live :=
  he.2.2.2.2.2.2.2.2.1

theorem valid : c.w.shape.Valid := he.2.2.2.2.2.2.2.2.2.1

theorem sized : ScratchSized c.w.shape c.tb c.pdb := he.2.2.2.2.2.2.2.2.2.2.1

theorem pads : PadsOk c.m0.dmem c.w c.pdb := he.2.2.2.2.2.2.2.2.2.2.2.1

theorem claimShape : ClaimShape c.w.shape c.cl := he.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem tables : TablesAt c.m0 c.N ProverAsm.Statement.KeccakGkr.proveLayerTables :=
  he.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem tablesRd : ∀ p, InRegions (tableRegions ProverAsm.Statement.KeccakGkr.proveLayerTables) p →
    c.Rd p := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem vts : ∀ v ∈ ProverAsm.Statement.KeccakGkr.proveLayerVtables, ProveVt c.Rd c.m0.dmem v.1 v.2 :=
  he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem frame : proveLayerFrame ≤ c.N := he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem witObj : WitObj c := he.2.2.1

/-- The stack: `N` bytes below RSP, mapped, apart from the runtime's memory. -/
theorem stack : StackOk c.m0 c.N := he.rt.1

/-- The call's stack's bounds. -/
theorem rsp_toNat : c.N ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    c.lo.toNat = (rspOf c.m0).toNat - c.N ∧ c.base.toNat = (rspOf c.m0).toNat - 48 ∧
    74552 + 32768 ≤ c.N := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hN := he.frame
  have hP : proveLayerFrame = 74552 + 32768 := rfl
  refine ⟨h1, h2, ?_, ?_, by omega⟩
  · show (rspOf c.m0 - BitVec.ofNat 64 c.N).toNat = _
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · show (rspOf c.m0 - BitVec.ofNat 64 48).toNat = _
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]

/-- A byte of the call's stack, by its address. -/
theorem stack_iff {p : BitVec 64} : scratchRet c.m0 c.N p ↔
    c.lo.toNat ≤ p.toNat ∧ p.toNat < c.lo.toNat + (c.N + 8) := by
  obtain ⟨h1, h2, h3, -⟩ := he.rsp_toNat
  exact inRange_iff (x := c.lo) (by omega)

/-- A byte on the call's stack is data memory. -/
theorem stack_mapped {p : BitVec 64} (hp : scratchRet c.m0 c.N p) : (c.m0.dmem.get? p).isSome := by
  unfold scratchRet InRange at hp
  have := he.stack.2.2 _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- A byte below the frame's region, outer memory, is on the call's stack below the frame. -/
theorem out_stack {p : BitVec 64} (h : InRange c.lo (c.N - 48) p) :
    scratchRet c.m0 c.N p ∧ p.toNat < c.base.toNat := by
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  rw [inRange_iff (by omega)] at h
  rw [he.stack_iff]
  omega

/-- A byte of the stack at or above the frame's region's base is not outer memory. -/
theorem notOut_stack {p : BitVec 64} (hp : scratchRet c.m0 c.N p) (hb : c.base.toNat ≤ p.toNat) :
    ¬Out c p := by
  rintro (h | h | h)
  · exact he.rt.2.2.2.1 p hp h
  · exact absurd (he.out_stack h).2 (by omega)
  · exact he.shared p (.inl hp) (.inl h)

/-- A byte off the stack, not the runtime's and not shared, is not outer memory. -/
theorem notOut_of {p : BitVec 64} (hp : ¬scratchRet c.m0 c.N p) (ho : ¬c.σ.own p)
    (hx : ¬c.X.Shared c.lines c.m0.dmem p) : ¬Out c p := by
  rintro (h | h | h)
  · exact ho h
  · exact hp (he.out_stack h).1
  · exact hx (.inl h)

/-- A read byte is not outer memory. -/
theorem notOut_rd {p : BitVec 64} (hp : c.Rd p) : ¬Out c p :=
  he.notOut_of (he.rd p hp).2.1 (he.rd p hp).1 (he.rd p hp).2.2.2.2.2.1

/-- A byte of the regions `ProveLayerPre` names is not outer memory. -/
theorem notOut_rs {p : BitVec 64} (hp : InRegions c.rs p) : ¬Out c p :=
  he.notOut_of (he.rsOff p hp).1 (he.rsOff p hp).2.2.2.2.1
    (he.shared p (.inr (.inr (.inr (.inl hp)))))

/-- A byte of the transcript is not outer memory. -/
theorem notOut_ps {p : BitVec 64} (hp : InRange c.ps psSize p) : ¬Out c p :=
  he.notOut_of (he.psOff p (.inl hp)).1 (he.rcPsOff p (.inr hp)).2
    (he.shared p (.inr (.inr (.inl hp))))

end LEntry

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
