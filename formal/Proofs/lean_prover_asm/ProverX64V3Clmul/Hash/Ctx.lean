module

public import ProverX64V3Clmul.Hash.Cuts
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# The links' `reserve_rehash`, x86v3clmul: the call and its entry facts

A call of the links' `reserve_rehash` (`Ctx`): the runtime, the callees' stack `S`, the runtime's
state, the old table (its `ctrl` and values) and the map it holds, the entry state. The function's
stack is `S + 112` (`Ctx.n`).

Its outer memory `Out`: the runtime's memory, the `S` bytes below the frame its callees use, and
the old table's block, which `memmove` (in place) and `free` (after a resize) write and which every
window into the old table lies in. `Heapish` is what an allocator may hand out. `Entry` is
`TablePre` by name; `Clean` a region the function touches as it was at the entry: not wrapping,
data memory, none of its bytes outer memory. The frame, the header, the GOT slots and the pool are
clean (`Entry.frame_clean`, ...), and the old block is apart from them.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The links' table: `u32` keys, the 28 bytes after the key the value. -/
abbrev Tab := RawTable UInt32 (Vector UInt8 28)

/-- A call of the links' `reserve_rehash`. -/
structure Ctx where
  rt : Runtime
  S : Nat
  σ : RtState
  ctrl : BitVec 64
  t : Tab
  mp : UInt32 → Option (Vector UInt8 28)
  m0 : MachineData

namespace Ctx

/-- The call's stack: the callees' and the function's own. -/
abbrev n (c : Ctx) : Nat := c.S + frameSize

/-- The header's address. -/
abbrev hdr (c : Ctx) : BitVec 64 := reg c.m0 .rdi

/-- The frame's base, `frameSize` below the entry's RSP. -/
abbrev base (c : Ctx) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The old table's block (none for the empty table). -/
abbrev blk (c : Ctx) : List Region := block 32 c.ctrl c.t.mask

/-- The callees' stack below the frame. -/
abbrev low (c : Ctx) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 c.n

end Ctx

/-- The pool's address. -/
abbrev poolAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! linksPoolLabel).toBitVec

/-- The function's outer memory: the runtime's, the callees' stack below the frame, the old block. -/
def Out (c : Ctx) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange c.low c.S a ∨ InRegions c.blk a

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
def Heapish (c : Ctx) (a : BitVec 64) : Prop := c.σ.own a ∨ Unm c.m0 a

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of
its bytes outer memory. -/
def Clean (c : Ctx) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- **The entry's facts**, `TablePre` by name. -/
structure Entry [Kraken.Labels] (c : Ctx) : Prop where
  df : c.m0.df = false
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ c.m0.dmem
  scr : ∀ p, scratchRet c.m0 c.n p → ¬c.σ.own p
  got : GotSlots c.σ c.m0.dmem
  gotOff : GotOffStack c.m0 c.n
  tab : RawTableAt 32 enc32 c.m0.dmem c.hdr c.ctrl c.t
  rep : c.t.Rep foldHash32 c.mp
  live : BlocksLive c.σ c.m0.dmem c.blk
  pools : PoolsAt c.m0.dmem linksPools
  disj : Disjoint ((c.hdr, 32) :: stackRegion c.m0 c.n :: regions 32 c.ctrl c.t.mask ++
    poolRegions linksPools)
  own : NotOwned c.σ ((c.hdr, 32) :: poolRegions linksPools)
  hdrGot : GotApart c.hdr 32

theorem Entry.of [Kraken.Labels] {c : Ctx}
    (h : TablePre 32 (bytesE enc32) foldHash32 linksPools (fun _ ↦ True) c.rt c.n c.σ c.ctrl c.t c.mp c.m0) :
    Entry c :=
  let ⟨hdf, ⟨hs, hi, hl, hscr, hgot, hgo⟩, htab, hrep, hlive, hpool, hdisj, hown, hhg, _⟩ := h
  ⟨hdf, hs, hi, hl, hscr, hgot, hgo, htab.toAt, hrep, hlive, hpool, hdisj, hown, hhg⟩

end

end ProverX64V3Clmul.Hash
