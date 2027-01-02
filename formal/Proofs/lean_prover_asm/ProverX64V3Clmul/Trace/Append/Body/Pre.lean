module

public import ProverX64V3Clmul.Trace.Append.CallPre

/-!
# What `RowSet::append`'s body takes at its entry (x86-64)

`RowSet::append` makes six dispatches in one call. `AppendPre` is what their proofs take, stated once at the function's
entry with the ghosts that the run fixes (`AGhost`): the frame, the `RowSet`, the pool, and per table its parts, its
chunks and the bytes it keeps (`TG`). A caller does not write it: `append_call_pre` (`OfCall`) gives it from
`AppendCallPre`.

The state at a cut of a table's tasks' loop is `TOut` (a part's head) or `TEnd` (the tasks built): the frame's words
(`TFrame`), the tasks so far (`DoneAt`) and what the loop keeps (`LoopRt`).

These are the definitions for ALL SIX tables. The modules `Tasks`, `Resize` and `Publish` have older ones for the `SET`
table alone, under the same names; hence the namespace `Body`. Two things differ, and the body's proofs need both:

- `low` ends at the frame's end, `F + 168`. The older one ends 8 bytes later, over the caller's RBX, which the body must
  find again at its end (`PSaved`);
- `LoopRt` says what the run did since the entry: which bytes the runtime may have taken or unmapped (`kept`, `ownL`,
  `growL`), that the threads are the same, and where memory changed. The pool's contract asks this at each dispatch
  (`CallSince`).
-/

namespace ProverX64V3Clmul.Trace.Append

namespace Tbl

open NativeRustcX64

@[expose] public section

/-- A part's head, as a directive of the table's tasks' loop. (The `XOR` table's loop starts with the function's prologue.) -/
def iOut : Tbl → Nat
  | xor => 30 | _ => 17

/-- The tasks' end, the resize's first directive. -/
def iEnd : Tbl → Nat
  | xor => 67 | mul => 56 | kec => 57 | _ => 55

/-- The register that holds a part's entry at its head. -/
def rPart : Tbl → Reg64
  | xor => .rsi | _ => .r14

end

end Tbl

namespace Body

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-! ## The frame -/

/-- The frame's 168 bytes, a call's return slot at `F - 8` and the `S` bytes of stack below it. -/
def low (F : BitVec 64) (S : Nat) : BitVec 64 → Prop := InRange (F - BitVec.ofNat 64 (S + 8)) (S + 176)

/-- The entry's saved registers and its return address, from `F + 168` to `F + 224`. -/
def upper (F : BitVec 64) : BitVec 64 → Prop := InRange (slot F 168) 56

/-- The entry's callee-saved registers and return address, in the frame of memory `d`. -/
structure PSaved (F : BitVec 64) (m : MachineData) (d : DataMem) : Prop where
  rbx : WordAt d (slot F 168) 8 (reg m .rbx).toNat
  r12 : WordAt d (slot F 176) 8 (reg m .r12).toNat
  r13 : WordAt d (slot F 184) 8 (reg m .r13).toNat
  r14 : WordAt d (slot F 192) 8 (reg m .r14).toNat
  r15 : WordAt d (slot F 200) 8 (reg m .r15).toNat
  rbp : WordAt d (slot F 208) 8 (reg m .rbp).toNat
  ret : ∀ i < 8, d.get? (slot F 216 + BitVec.ofNat 64 i) = m.dmem.get? (slot F 216 + BitVec.ofNat 64 i)

/-- The frame's words that the later tables read: the parts at `F + 88`, their count at `F + 152`. -/
structure PWords (F : BitVec 64) (Q : Parts) (d : DataMem) : Prop where
  pp : WordAt d (slot F 88) 8 Q.pp.toNat
  P : WordAt d (slot F 152) 8 Q.P

/-- The frame's words at a cut of table `t`'s tasks' loop: RSP `F`, the direction flag clear, the tasks' `Vec` (`h`, `n`
tasks), `end`, the parts' end, the word `tls` at `F + 8` (`IN_TASK`'s address once the `XOR` table's publication has
stored it) and the `RowSet` `sf`; the parts and their count, which the later tables read. -/
structure TFrame (t : Tbl) (Q : Parts) (F tls sf : BitVec 64) (h : VecHdr) (n endv : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  cap : WordAt m.dmem (slot F 56) 8 h.cap.toNat
  ptr : WordAt m.dmem (slot F 64) 8 h.ptr.toNat
  wn : WordAt m.dmem (slot F 72) 8 n
  wend : WordAt m.dmem (slot F 16) 8 endv
  last : WordAt m.dmem (slot F 128) 8 (Q.ent Q.P).toNat
  wtls : WordAt m.dmem (slot F 8) 8 tls.toNat
  wsf : WordAt m.dmem (slot F 80) 8 sf.toNat
  le : n ≤ h.cap.toNat
  wpp : t ≠ .kec → WordAt m.dmem (slot F 88) 8 Q.pp.toNat
  wP : WordAt m.dmem (slot F 152) 8 Q.P

section
variable [Kraken.Labels]

/-- **What a tasks' loop keeps**, the runtime at `σ`, the tasks' `Vec` `h` (of 32-byte tasks), memory `d`: the runtime's
state; the tasks' block live and below `2^63` bytes; the frame and the stack below it (`low`) data memory that the runtime
does not own, in no live block; the bytes `K` as at the entry `m0`, not the runtime's and not in the tasks' block; the
bytes `Z` in no live block; the blocks `B` live.

Against the runtime at the loop's start `σL` (its live blocks apart and mapped at `m0`): only bytes that it owned may be
unmapped since the entry (`grow_one`'s `realloc` can unmap a block that it gives back, and the loop gives back only its own blocks); its
live blocks are live; the runtime owns only bytes that it owned or that were unmapped, and a new block and the tasks' block
are made of such bytes; the threads are the same. Against the memory `dS` at the loop's start: memory has changed only in
`low`, in the runtime's bytes and in bytes that were unmapped. -/
structure LoopRt (rt : Runtime) (S : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (σ : RtState) (h : VecHdr) (d : DataMem) : Prop where
  rt : RtAt rt σ d
  live : BlocksLive σ d (h.block 32)
  cap : 32 * h.cap.toNat < 2 ^ 63
  lowOk : ∀ q, low F S q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions (h.block 32) q
  keep : ∀ q, K q → d.get? q = m0.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InRegions (h.block 32) q
  kept : KeptOff σL.own m0.dmem d
  lowLive : ∀ q, low F S q → ¬ InLive σ q
  zLive : ∀ q, Z q → ¬ InLive σ q
  bLive : ∀ b ∈ B, b ∈ σ.live
  laL : LiveApart σL m0.dmem
  liveL : ∀ b ∈ σL.live, b ∈ σ.live
  ownL : ∀ q, σ.own q → σL.own q ∨ (m0.dmem.get? q).isNone
  growL : ∀ b ∈ σ.live, b ∉ σL.live → ∀ q, InRange b.1 b.2 q → σL.own q ∨ (m0.dmem.get? q).isNone
  freshT : ∀ q, InRegions (h.block 32) q → σL.own q ∨ (m0.dmem.get? q).isNone
  threads : SameThreads σL σ
  same : SameOutside dS d (fun q ↦ low F S q ∨ σL.own q ∨ (m0.dmem.get? q).isNone)

/-! ## What the tables' proofs take at the entry -/

/-- **A tasks' loop's hypotheses** about the entry `m0`, the table's `Rows` at `fo` of a `RowSet`: the frame's place, the
runtime's GOT slots off the frame and the stack below it, the parts in memory and fitting, their bytes among the kept bytes
`K`, which are data memory and off the frame; the bytes `Z` and the blocks `B`'s bytes (each block nonempty) kept. This is the form for all six tables; `Trace.Append.THyp` is the `SET` table's. -/
structure THyp (fo S : Nat) (m0 : MachineData) (F : BitVec 64) (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat))
    (Q : Parts) (start : Nat) : Prop where
  frame : FrameFit S F
  got : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 176)
  parts : PartsAt fo Q m0.dmem
  fit : PartsFit fo Q start
  keepParts : ∀ q, PartsBytes fo Q q → K q
  keepLow : ∀ q, K q → ¬ low F S q
  keepMapped : ∀ q, K q → (m0.dmem.get? q).isSome
  zKeep : ∀ q, Z q → K q
  bKeep : ∀ b ∈ B, 0 < b.2 ∧ ∀ i < b.2, K (b.1 + BitVec.ofNat 64 i)

/-- **A resize's hypotheses**: table `tb`'s chunks at the entry `m0`, its header at `hb`: its `Vec` `hc0` holding `c0` chunk
`Vec`s, chunk `c` at `cp0 c`, no more than `start`'s rows fill; the header not wrapping around, off the runtime's GOT slots
and off the bytes `Kr` that the resize keeps; the header and `Kr` among the bytes `Z` in no live block, the buffer and the
chunks among the blocks `B` that stay live. -/
structure RTab (tb : Tbl) (m0 : MachineData) (Kr Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (start : Nat)
    (hb : BitVec 64) (c0 : Nat) (cp0 : Nat → BitVec 64) (hc0 : VecHdr) : Prop where
  vec : RawVecAt m0.dmem hb hc0
  len : WordAt m0.dmem (hb + 16#64) 8 c0
  c0cap : c0 ≤ hc0.cap.toNat
  cap63 : 24 * hc0.cap.toNat < 2 ^ 63
  ptrs : ∀ c < c0, WordAt m0.dmem (centry hc0.ptr c + 8#64) 8 (cp0 c).toNat
  chunkNe : ∀ c < c0, (cp0 c, tb.cb) ≠ (hc0.ptr, 24 * hc0.cap.toNat)
  chunkInj : ∀ c c', c < c0 → c' < c0 → c ≠ c' → cp0 c ≠ cp0 c'
  c0le : c0 ≤ chunksOf start
  gotHdr : GotApart hb 24
  hdrNw : NoWrap hb 24
  keepHdr : ∀ q, Kr q → ¬ hdr hb q
  zHdr : ∀ q, hdr hb q → Z q
  zKr : ∀ q, Kr q → Z q
  bBuf : ∀ b ∈ hc0.block 24, b ∈ B
  bChunks : ∀ c < c0, (cp0 c, tb.cb) ∈ B

omit [Kraken.Labels] in
/-- A block that is neither the table's chunks' buffer nor one of its `c0` chunks. -/
def OtherBlk (tb : Tbl) (hc0 : VecHdr) (c0 : Nat) (cp0 : Nat → BitVec 64) (b : BitVec 64 × Nat) : Prop :=
  b ∉ hc0.block 24 ∧ ∀ c < c0, b ≠ (cp0 c, tb.cb)

omit [Kraken.Labels] in
/-- **The job's sources at the entry** `m0`: chunk `c` of part `p` holding its rows at `src p c`, each row read as `SrcRow`
with the bytes `bytes`; its `Vec`'s words, its rows and its part's offsets in blocks of `B`, none of them the table's chunks'
buffer or one of its chunks (`OtherBlk`). The last is Rust's ownership: `RowSet::append` takes `&mut self` and the parts as
`&RowSet`s. The machine's state cannot tell two live blocks' owners apart, so it is stated. -/
structure JobSrc (tb : Tbl) (m0 : MachineData) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (hc0 : VecHdr)
    (c0 : Nat) (cp0 : Nat → BitVec 64) (src : Nat → Nat → BitVec 64) (bytes : Nat → Nat → UInt8) : Prop where
  srcW : ∀ p < Q.P, ∀ c < Q.nc p, WordAt m0.dmem (Q.vec p c + 8#64) 8 (src p c).toNat
  rows : ∀ p < Q.P, ∀ c < Q.nc p, ∀ j < Q.cl p c, SrcRow tb.kind Q start src bytes m0.dmem p c j
  vecB : ∀ p < Q.P, ∀ c < Q.nc p, ∃ b ∈ B, InBlock b (Q.vec p c + 8#64) 16 ∧ OtherBlk tb hc0 c0 cp0 b
  srcB : ∀ p < Q.P, ∀ c < Q.nc p, ∃ b ∈ B, InBlock b (src p c) (tb.kind.size * Q.cl p c) ∧ OtherBlk tb hc0 c0 cp0 b
  offsB : ∀ p < Q.P, ∀ c < Q.nc p, ∃ b ∈ B, InBlock b (Q.op p) (4 * Q.ol p) ∧ OtherBlk tb hc0 c0 cp0 b

/-- **A publication's hypotheses** about the entry's memory `d`, with the bytes `K` that the resize keeps and the pool's
bytes `Kp`: `F` 16-byte aligned, the futex wake's and `drain`'s stacks within `S`, `num_threads()` a word; the dispatching
thread (`PubPre`), its bytes in `K`, and for two threads or more the pool (`PoolPre`), its memory in `Kp`; the vtable's
`call` slot holding the trampoline, in `K`, off `IN_TASK` and the pool. The pool's memory is in live blocks, its own, so the
resize does not keep it as it keeps `K` (in no live block); the dispatch keeps it.
This is the form for all six tables; `Trace.Append.PubEntry` is the `SET` table's. -/
structure PubEntry (t : Tbl) (S Sw Sd : Nat) (F it cell : BitVec 64) (T w0 : Nat) (σ0 : RtState)
    (K Kp : BitVec 64 → Prop) (d : DataMem) : Prop where
  align : F.toNat % 16 = 0
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  tlt : T < 2 ^ 64
  pub : PubPre T it cell w0 σ0 d
  pubK : ∀ q, PubBytes it cell q → K q
  vt : WordAt d (t.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! t.kind.trampoline).toBitVec.toNat
  vtNw : NoWrap t.vt (vtableCall + 8)
  vtK : ∀ i < 8, K (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  vtIt : ∀ i < 8, ¬ InRange it 1 (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  pool : 2 ≤ T → ∃ p wp, PoolPre p wp T it cell σ0 d ∧ (∀ q, PoolMem p wp T d q → Kp q) ∧
    ∀ i < 8, ¬ PoolMem p wp T d (t.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- What the `XOR` table's call of `__tls_get_addr` takes at the entry's memory `d`: `IN_TASK`'s `tls_index`'s 16 bytes data
memory that does not wrap around, its offset word `0`, and among the bytes `K` that the resize keeps. -/
structure XTls (K : BitVec 64 → Prop) (d : DataMem) : Prop where
  mapped : Mapped d (addrOf inTaskTlsld) 16
  noWrap : NoWrap (addrOf inTaskTlsld) 16
  off : WordAt d (addrOf inTaskTlsld + 8#64) 8 0
  keep : ∀ i < 16, K (addrOf inTaskTlsld + BitVec.ofNat 64 i)

omit [Kraken.Labels] in
/-- The `XOR` table's length in the `RowSet` `sf`. -/
def xorLen (sf : BitVec 64) : BitVec 64 := sf + BitVec.ofNat 64 (Tbl.xor.H + 24)

omit [Kraken.Labels] in
/-- The word that the stack holds at `F + 8` at the entry `m`. -/
def tls0 (F : BitVec 64) (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (wordOf m.dmem (slot F 8) 8)

/-- **What the prologue reads at the entry** `m`, the frame `F` (RSP `F + 216`), the runtime at `σ`: `self` `sf` in RDI, the
parts in RSI and RDX, the direction flag clear; the `XOR` table's length `start`; the frame through the return address and
the length data memory that does not wrap, apart; the runtime's precondition for a call with `S` bytes below `F - 8`; the
stack in no live block; the kept bytes `K` off the stack, not the runtime's; the bytes `Z` in no live block; the blocks `B`
live. -/
structure ProHyp (rt : Runtime) (S : Nat) (σ : RtState) (F sf : BitVec 64) (Q : Parts) (start : Nat)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rsp : reg m .rsp = slot F 216
  rdi : reg m .rdi = sf
  rsi : reg m .rsi = Q.pp
  rdx : reg m .rdx = BitVec.ofNat 64 Q.P
  df : m.df = false
  len : WordAt m.dmem (xorLen sf) 8 start
  P64 : Q.P < 2 ^ 64
  frameNw : (F - 8#64).toNat + 232 ≤ 2 ^ 64
  frameLo : S + 8 ≤ F.toNat
  lenNw : (xorLen sf).toNat + 8 ≤ 2 ^ 64
  apart : Apart (F - 8#64) 232 (xorLen sf) 8
  pre : RtPre rt (S + 224) σ m
  stackLive : ∀ q, scratchRet m (S + 224) q → ¬ InLive σ q
  keep : ∀ q, K q → ¬ InRange (F - 8#64) 232 q ∧ ¬ σ.own q
  zLive : ∀ q, Z q → ¬ InLive σ q
  bLive : ∀ b ∈ B, b ∈ σ.live

end

/-! ## The cuts of a tasks' loop -/

section
variable [Host]

/-- **Part `p`'s head** in table `t`'s tasks' loop (`Tbl.iOut`), the table's code at `k`: the frame's words, the tasks of
the parts before `p`, and what the loop keeps. This is the form for all six tables;
`Trace.Append.TOut` is the `SET` table's. -/
def TOut (t : Tbl) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (tls sf : BitVec 64) (p : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + t.iOut) ∧ p < Q.P ∧ ∃ σ h, LoopRt rt S m0 σL dS F K Z B σ h st.data.dmem ∧
    TFrame t Q F tls sf h (Q.idx p 0) (start + Q.rowsBefore p 0) st.data ∧ reg st.data .rax = h.ptr ∧
    reg st.data .rbp = BitVec.ofNat 64 (Q.idx p 0) ∧ reg st.data t.rPart = Q.ent p ∧
    DoneAt st.data.dmem h.ptr Q start p 0

/-- **The tasks built** (`Tbl.iEnd`). This is the form for all six tables; `Trace.Append.TEnd` is the `SET` table's. -/
def TEnd (t : Tbl) (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (tls sf : BitVec 64)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + t.iEnd) ∧ ∃ σ h, LoopRt rt S m0 σL dS F K Z B σ h st.data.dmem ∧
    TFrame t Q F tls sf h (Q.idx Q.P 0) (start + Q.rowsBefore Q.P 0) st.data ∧
    DoneAt st.data.dmem h.ptr Q start Q.P 0

end

/-! ## The run's ghosts -/

/-- **One table's ghosts**, fixed at the function's entry: its parts `Q` and old length `start`; its chunks' `Vec` `hc0`
holding `c0` chunks at `cp0`; its parts' sources `src` and rows' bytes `bytes`; the bytes its dispatch keeps `K`, of them
those in no live block `Z` and those the resize keeps `Kr`; the blocks it keeps live `B`; the bytes its hypotheses read
`FP`. -/
structure TG where
  Q : Parts
  start : Nat
  c0 : Nat
  cp0 : Nat → BitVec 64
  hc0 : VecHdr
  src : Nat → Nat → BitVec 64
  bytes : Nat → Nat → UInt8
  K : BitVec 64 → Prop
  Z : BitVec 64 → Prop
  Kr : BitVec 64 → Prop
  B : List (BitVec 64 × Nat)
  FP : BitVec 64 → Prop

/-- **The run's ghosts**: the runtime at the entry `σ0`; the frame `F` (RSP `F + 216` at the entry); the `RowSet` `sf`; the
block of thread-local storage `tbk`; `WORKER_ID`'s cell; `T` threads, this one `w0`; the pool at `p`, its workers at `wp`;
the workers' blocks of thread-local storage `tbs`, `SCRATCH` at `@DTPOFF` `off`, their lines at the entry `lines0`; each
table's ghosts `g`. -/
structure AGhost where
  σ0 : RtState
  F : BitVec 64
  sf : BitVec 64
  tbk : BitVec 64
  cell : BitVec 64
  T : Nat
  w0 : Nat
  p : BitVec 64
  wp : BitVec 64
  tbs : Nat → BitVec 64
  off : Nat
  lines0 : Nat → BitVec 64 × Nat
  g : Tbl → TG

namespace AGhost

variable (A : AGhost)

/-- `IN_TASK`'s address. -/
abbrev it [Kraken.Labels] : BitVec 64 := A.tbk + addrOf inTaskDtpoffLabel

/-- The parts, as the `XOR` table's (every table's share the parts' array and count). -/
abbrev Q0 : Parts := (A.g .xor).Q

/-- What table `tb`'s dispatch keeps: its bytes and the later tables'. -/
def Kd (tb : Tbl) (q : BitVec 64) : Prop := ∃ t, tb.idx ≤ t.idx ∧ (A.g t).K q

/-- Of them, those in no live block. -/
def Zd (tb : Tbl) (q : BitVec 64) : Prop := ∃ t, tb.idx ≤ t.idx ∧ (A.g t).Z q

/-- Of them, those the resize keeps. -/
def Krd (tb : Tbl) (q : BitVec 64) : Prop := ∃ t, tb.idx ≤ t.idx ∧ (A.g t).Kr q

/-- The blocks table `tb`'s dispatch keeps live: its and the later tables'. -/
def Bd (tb : Tbl) : List (BitVec 64 × Nat) :=
  (Tbl.all.filter fun t ↦ tb.idx ≤ t.idx).flatMap fun t ↦ (A.g t).B

/-- With two threads or more, the pool's memory in memory `d`. -/
def PoolQ (d : DataMem) (q : BitVec 64) : Prop := 2 ≤ A.T ∧ PoolMem A.p A.wp A.T d q

/-- A block live at the entry that the run keeps live: of one byte at least, none of the tables' old chunks' buffers and
none of the workers' lines at the entry. -/
def KeepBlk (b : BitVec 64 × Nat) : Prop :=
  0 < b.2 ∧ (∀ tb, b ∉ (A.g tb).hc0.block 24) ∧ (2 ≤ A.T → ∀ i < A.T, b ≠ lineBlock (A.lines0 i))

end AGhost

/-- The bytes table `tb`'s run writes that a later table may not hold: its `RowSet` words (the chunks' `Vec` and the
length), its chunks' old buffer and its old chunks. -/
def TG.Wr (tb : Tbl) (sf : BitVec 64) (g : TG) (q : BitVec 64) : Prop :=
  InRange (sf + BitVec.ofNat 64 tb.H) 32 q ∨ InRegions (g.hc0.block 24) q ∨ ∃ c < g.c0, InRange (g.cp0 c) tb.cb q

section
variable [Kraken.Labels]

/-- A byte of a worker's scratch (its cell or its lines), after `n` tables: off the frame, the stack below it and the saved
registers' words, off the later tables' kept bytes, the pool's memory at the entry `m0`, `IN_TASK` and the runtime's GOT
slots. -/
def LineOff (S n : Nat) (A : AGhost) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ low A.F S q ∧ ¬ upper A.F q ∧ (∀ t, n ≤ t.idx → ¬ (A.g t).K q) ∧ ¬ PoolMem A.p A.wp A.T m0.dmem q ∧
    ¬ InRange A.it 1 q ∧ GotApart q 1

/-- **`RowSet::append`'s precondition for its body** at its entry `m0`, with the ghosts `A`: what the prologue reads
(`ProHyp`); each table's dispatch's hypotheses (`THyp`, `RTab`, `JobSrc`, `PubEntry`; `XTls` for `XOR`), each keeping its
bytes and the later tables'; the tables' parts one array; the pool at `p` (`PoolPre`), its memory kept by every table's
dispatch (not by its resize: it is in live blocks), off the vtables' slots, each byte of it in a block live at the entry
that the run keeps live (`KeepBlk`) and that no table keeps live (`poolLive`: the pool's own heap blocks); each table's
footprint `FP` holding what its hypotheses read, among its kept bytes and, for each earlier table's dispatch, among those
its resize keeps or in a block it keeps live, off what the earlier tables write (`TG.Wr`), `IN_TASK`, the pool and the
runtime's GOT slots; each table's `Rows` in no live block, not wrapping around; the workers' scratches (`LineOff`); each
table's rows after the append below `2^62` (`rows`); no byte of one table's `Rows`, old chunks' buffer or old chunks
another table's (`wrApart`). -/
structure AppendPre (rt : Runtime) (S Sw Sd : Nat) (A : AGhost) (m0 : MachineData) : Prop where
  pro : ProHyp rt S A.σ0 A.F A.sf A.Q0 (A.g .xor).start (A.Kd .xor) (A.Zd .xor) (A.Bd .xor) m0
  thyp : ∀ tb, THyp tb.H S m0 A.F (A.Kd tb) (A.Zd tb) (A.Bd tb) (A.g tb).Q (A.g tb).start
  rtab : ∀ tb, RTab tb m0 (A.Krd tb) (A.Zd tb) (A.Bd tb) (A.g tb).start (A.sf + BitVec.ofNat 64 tb.H)
    (A.g tb).c0 (A.g tb).cp0 (A.g tb).hc0
  job : ∀ tb, JobSrc tb m0 (A.Bd tb) (A.g tb).Q (A.g tb).start (A.g tb).hc0 (A.g tb).c0 (A.g tb).cp0
    (A.g tb).src (A.g tb).bytes
  pub : ∀ tb, PubEntry tb S Sw Sd A.F A.it A.cell A.T A.w0 A.σ0 (A.Krd tb) (A.PoolQ m0.dmem) m0.dmem
  xtls : XTls (A.Krd .xor) m0.dmem
  pp : ∀ tb, (A.g tb).Q.pp = A.Q0.pp
  P : ∀ tb, (A.g tb).Q.P = A.Q0.P
  pool : 2 ≤ A.T → PoolPre A.p A.wp A.T A.it A.cell A.σ0 m0.dmem
  poolK : 2 ≤ A.T → ∀ tb q, PoolMem A.p A.wp A.T m0.dmem q → A.Kd tb q
  poolVt : 2 ≤ A.T → ∀ tb : Tbl, ∀ i < 8, ¬ PoolMem A.p A.wp A.T m0.dmem
    (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  poolLive : 2 ≤ A.T → ∀ q, PoolMem A.p A.wp A.T m0.dmem q →
    ∃ b ∈ A.σ0.live, InRange b.1 b.2 q ∧ A.KeepBlk b ∧ ∀ tb, b ∉ (A.g tb).B
  fpParts : ∀ tb q, PartsBytes tb.H (A.g tb).Q q → (A.g tb).FP q
  fpHdr : ∀ tb q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q → (A.g tb).FP q
  fpPtrs : ∀ tb, ∀ c < (A.g tb).c0, ∀ i < 8,
    (A.g tb).FP (centry (A.g tb).hc0.ptr c + 8#64 + BitVec.ofNat 64 i)
  fpSrc : ∀ tb q, SrcBytes tb.kind (A.g tb).Q (A.g tb).src q → (A.g tb).FP q
  fpPub : ∀ tb q, Statics q ∨ InRange A.cell 8 q → (A.g tb).FP q
  fpVt : ∀ tb : Tbl, ∀ i < 8, (A.g tb).FP (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  len : ∀ tb, WordAt m0.dmem (A.sf + BitVec.ofNat 64 (tb.H + 24)) 8 (A.g tb).start
  lenNw : ∀ tb : Tbl, NoWrap (A.sf + BitVec.ofNat 64 (tb.H + 24)) 8
  fpK : ∀ tb q, (A.g tb).FP q → (A.g tb).K q
  fpKr : ∀ tb t q, tb.idx < t.idx → (A.g t).FP q → A.Krd tb q ∨ ∃ b ∈ A.Bd tb, InRange b.1 b.2 q
  fpWr : ∀ tb t q, tb.idx < t.idx → (A.g t).FP q → ¬ (A.g tb).Wr tb A.sf q
  fpIt : ∀ tb q, (A.g tb).FP q → ¬ InRange A.it 1 q
  fpPool : 2 ≤ A.T → ∀ tb q, (A.g tb).FP q → ¬ PoolMem A.p A.wp A.T m0.dmem q
  gotFP : ∀ tb q, (A.g tb).FP q → GotApart q 1
  zRows : ∀ tb q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q → (A.g tb).Z q
  sfNw : ∀ tb : Tbl, A.sf.toNat + tb.H + 32 ≤ 2 ^ 64
  scratch : 2 ≤ A.T → TlsScratch A.σ0 A.T A.tbs A.off A.lines0 m0.dmem ∧
    ∀ i < A.T, ∀ q, InScratch (scratchCell (A.tbs i) A.off) (A.lines0 i) q → LineOff S 0 A m0 q
  rows : ∀ tb, (A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0 < 2 ^ 62
  kBuf : ∀ tb t q, tb.idx < t.idx → (A.g t).K q → ¬ InRegions ((A.g tb).hc0.block 24) q
  wrApart : ∀ tb t q, tb ≠ t → (A.g tb).Wr tb A.sf q → ¬ (A.g t).Wr t A.sf q

end

end

end Body

end ProverX64V3Clmul.Trace.Append
