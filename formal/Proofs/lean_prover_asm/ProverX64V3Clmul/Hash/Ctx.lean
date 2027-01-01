module

public import ProverX64V3Clmul.Hash.Cuts
public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the call and its entry facts

`Copy.Ok`: what the proof asks of a copy: its entries are `esz` bytes, the code's hash of the
key among the first `ksz` is the entry's, and its code's multiples of `esz` are that.

A call of the copy (`Ctx`): the run (`RunCfg`) and its runtime, the callees' stack `S`, the runtime's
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

/-- The scan's bucket, `R8 + tzcnt EBP`. -/
abbrev scanB (r8 bp : BitVec 64) : BitVec 64 := r8 + (((bp.setWidth 32).ctz).setWidth 64)

/-- **The bytes that a call on the table at RDI takes** beside its stack and its block, which is live: the header, the pools; nothing it may write is frozen. -/
structure TblIn [Kraken.Labels] (E : RunCfg) (σ : RtState) (S size : Nat) (pools : List (Label × List UInt8)) (ctrl : BitVec 64) (mask : Nat)
    (m : MachineData) : Prop where
  hdr : ∀ d q, InRange (reg m .rdi) 32 q → E.Rd d q ∧ E.Wr d q
  pools : ∀ d q, InRegions (poolRegions pools) q → E.Rd d q
  thaw : Thaw E σ S m fun q ↦ InRange (reg m .rdi) 32 q ∨ InRegions (block size ctrl mask) q

/-- **What the proof asks of a copy.** -/
structure Copy.Ok (C : Copy) : Prop where
  len : ∀ k x, (C.enc k x).length = C.esz
  hash_lt : ∀ k, C.hash k < 2 ^ 64
  hashE : ∀ [Kraken.Labels] (env : Env) (k : C.K) (x : C.V), BytesAt env.mem0 (env.base 5) (C.enc k x) →
    (C.hashS.eval env).toNat = C.hash k
  k2 : C.ksz ≤ 16
  e16 : C.esz % 16 = 0
  e1 : 16 ≤ C.esz
  e2 : C.esz ≤ 64
  mul : ∀ [Kraken.Labels] (env : Env) (x : Sym),
    (C.mulS x).eval env = BitVec.ofNat 64 C.esz * x.eval env
  mulV : ∀ x i, C.mulS x ≠ .var i
  keyA : ∀ [Kraken.Labels] (env : Env) (x y : Sym),
    (C.keyA x y).eval env = env.vars 21 - BitVec.ofNat 64 C.esz * scanB (x.eval env) (y.eval env)
  offS : ∀ [Kraken.Labels] (env : Env),
    C.offS.eval env = BitVec.ofNat 64 (C.esz * ((env.vars 22).toNat + 1))
  endS : ∀ [Kraken.Labels] (env : Env) (x : Sym),
    (C.endS x).eval env = env.vars 21 - BitVec.ofNat 64 C.esz * x.eval env
  pool : C.labsI.lookup C.pool = some 4

/-- The copy's tables. -/
abbrev Tab (C : Copy) := RawTable C.K C.V

/-- A call of the copy. -/
structure Ctx (C : Copy) where
  /-- The run. -/
  E : RunCfg
  S : Nat
  σ : RtState
  ctrl : BitVec 64
  t : Tab C
  mp : C.K → Option C.V
  m0 : MachineData
  /-- Where a run may stop. -/
  Stp : MachineState → Prop

namespace Ctx

variable {C : Copy}

/-- The run's runtime. -/
abbrev rt (c : Ctx C) : Runtime := c.E.rt

/-- The call's stack: the callees' and the function's own. -/
abbrev n (c : Ctx C) : Nat := c.S + frameSize

/-- The header's address. -/
abbrev hdr (c : Ctx C) : BitVec 64 := reg c.m0 .rdi

/-- The frame's base, `frameSize` below the entry's RSP. -/
abbrev base (c : Ctx C) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The old table's block (none for the empty table). -/
abbrev blk (c : Ctx C) : List Region := block C.esz c.ctrl c.t.mask

/-- The callees' stack below the frame. -/
abbrev low (c : Ctx C) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 c.n

end Ctx

variable {C : Copy}

/-- The pool's address. -/
abbrev poolAddr (C : Copy) [Kraken.Labels] : BitVec 64 := (Kraken.label! C.pool).toBitVec

/-- The function's outer memory: the runtime's, the callees' stack below the frame, the old block. -/
def Out (c : Ctx C) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange c.low c.S a ∨ InRegions c.blk a

/-- The bytes an allocator may hand out: the runtime's, or not data memory at the entry. -/
def Heapish (c : Ctx C) (a : BitVec 64) : Prop := c.σ.own a ∨ Unm c.m0 a

/-- What the call may write (`TablePost`). -/
abbrev Ctx.Foot (c : Ctx C) (a : BitVec 64) : Prop := CallW c.σ c.n c.m0 (fun q ↦ InRange c.hdr 32 q ∨ InRegions c.blk q) a

/-- A region the function may touch, as it was at the entry: not wrapping, data memory, none of
its bytes outer memory. -/
def Clean (c : Ctx C) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i)

/-- **The entry's facts**, `TablePre` by name. -/
structure Entry [Kraken.Labels] (c : Ctx C) : Prop where
  ok : C.Ok
  df : CallRule c.m0
  stack : StackOk c.m0 c.n
  inv : c.rt.Inv c.σ c.m0.dmem
  liveApart : LiveApart c.σ c.m0.dmem
  scr : ∀ p, scratchRet c.m0 c.n p → ¬c.σ.own p
  got : GotSlots c.σ c.m0.dmem
  gotOff : GotOffStack c.m0 c.n
  tab : RawTableAt C.esz C.enc c.m0.dmem c.hdr c.ctrl c.t
  rep : c.t.Rep C.hash c.mp
  live : BlocksLive c.σ c.m0.dmem c.blk
  pools : PoolsAt c.m0.dmem C.pools
  disj : Disjoint ((c.hdr, 32) :: stackRegion c.m0 c.n :: regions C.esz c.ctrl c.t.mask ++
    poolRegions C.pools)
  own : NotOwned c.σ ((c.hdr, 32) :: poolRegions C.pools)
  hdrGot : GotApart c.hdr 32
  /-- The run may use the call's stack and the header, and may read the pool. -/
  stk : c.E.OnStk c.n c.m0
  hdrE : ∀ d q, InRange c.hdr 32 q → c.E.Rd d q ∧ c.E.Wr d q
  poolE : ∀ d q, InRegions (poolRegions C.pools) q → c.E.Rd d q
  thaw : Thaw c.E c.σ c.n c.m0 fun q ↦ InRange c.hdr 32 q ∨ InRegions c.blk q

theorem Entry.of [Kraken.Labels] {c : Ctx C} (ok : C.Ok)
    (h : TablePre C.esz (bytesE C.enc) C.hash C.pools (fun _ ↦ True) c.rt c.n c.σ c.ctrl c.t c.mp c.m0)
    (stk : c.E.OnStk c.n c.m0) (hin : TblIn c.E c.σ c.n C.esz C.pools c.ctrl c.t.mask c.m0) : Entry c :=
  let ⟨hdf, ⟨hs, hi, hl, hscr, hgot, hgo⟩, htab, hrep, hlive, hpool, hdisj, hown, hhg, _⟩ := h
  ⟨ok, (by call_rule hdf.df), hs, hi, hl, hscr, hgot, hgo, htab.toAt, hrep, hlive, hpool, hdisj, hown, hhg, stk, hin.hdr, hin.pools, hin.thaw⟩

end

end ProverX64V3Clmul.Hash
