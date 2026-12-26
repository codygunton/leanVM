module

public import ProverX64V3Clmul.Trace.Append.Epilogue
public import ProverX64V3Clmul.Trace.Append.XorDispatch
public import ProverAsm.Runtime.ThereOf

/-!
# `RowSet::append`'s precondition and what links its tables (x86-64)

The six tables' dispatches take hypotheses about their entry (`THyp`, `RTab`, `JobSrc`, `PubEntry`).
`RowSet::append` makes one call, so they all follow from one precondition at the function's entry
(`AppendPre`), stated with the ghosts the function's run fixes (`AGhost`): the frame, the `RowSet`,
`IN_TASK`, the pool, and per table its parts, chunks and the bytes it keeps (`TG`).

Each table's hypotheses read memory at its dispatch's entry, after the tables before it ran. What
carries them there is `Link`: after `n` tables, memory still holds the later tables' footprints
(`TG.FP`) as at the entry, the runtime owns none of their kept bytes and hands none of their
unshared bytes out, their blocks are live, the pool is between two dispatches, the frame's words
the later tables read and the entry's saved registers are in place.

A table's dispatch is run with the canonical ghosts `AGhost.dg`: it keeps its own bytes and the
later tables' (`AGhost.Kd`, ...), so what it keeps carries the later tables' footprints across it.

- `BJoin`: at a table's join's end, `between_spec`'s hypotheses (`BHyp`) and the link.
- `HJoinX`, `HJoin`: from a dispatch's end to its join's end, the statements the join files prove.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

namespace Tbl

@[expose] public section

/-- The table's step from its join to the next table (`KECCAK`'s none: its tail is the function's). -/
def bt : Tbl → BTab
  | xor => xorBT | mul => mulBT | set => setBT | deref => derefBT | jump => jumpBT | kec => setBT

/-- Where the table's join ends (`.LBB507_311` for `SET`, `.LBB507_634` for `KECCAK`). -/
def jOff : Tbl → Nat
  | xor => b119Offset | mul => b250Offset | set => b381Offset | deref => b511Offset | jump => b641Offset
  | kec => b773Offset

theorem bt_ok : ∀ tb : Tbl, tb ≠ kec → tb.bt.Ok
  | xor, _ => xorBT_ok | mul, _ => mulBT_ok | set, _ => setBT_ok | deref, _ => derefBT_ok
  | jump, _ => jumpBT_ok | kec, h => absurd rfl h

theorem bt_H : ∀ tb : Tbl, tb ≠ kec → tb.bt.H = tb.H
  | xor, _ => rfl | mul, _ => rfl | set, _ => rfl | deref, _ => rfl | jump, _ => rfl | kec, h => absurd rfl h

theorem bt_off : ∀ tb : Tbl, tb ≠ kec → tb.bt.off = tb.jOff
  | xor, _ => rfl | mul, _ => rfl | set, _ => rfl | deref, _ => rfl | jump, _ => rfl | kec, h => absurd rfl h

end

end Tbl

@[expose] public section

/-- A table's dispatch's ghosts: what `TableDispatch` quantifies over. -/
structure DGhost where
  m0 : MachineData
  F : BitVec 64
  K : BitVec 64 → Prop
  Z : BitVec 64 → Prop
  Kr : BitVec 64 → Prop
  B : List (BitVec 64 × Nat)
  Q : Parts
  start : Nat
  tls : BitVec 64
  sf : BitVec 64
  c0 : Nat
  cp0 : Nat → BitVec 64
  hc0 : VecHdr
  src : Nat → Nat → BitVec 64
  bytes : Nat → Nat → UInt8
  cell : BitVec 64
  T : Nat
  w0 : Nat
  σE : RtState
  Kp : BitVec 64 → Prop

/-- A table's place in the order `RowSet::append` dispatches them. -/
def Tbl.idx : Tbl → Nat
  | .xor => 0 | .mul => 1 | .set => 2 | .deref => 3 | .jump => 4 | .kec => 5

/-- The table dispatched after `tb` (`KECCAK`'s none: its tail is the function's). -/
def Tbl.next : Tbl → Tbl
  | .xor => .mul | .mul => .set | .set => .deref | .deref => .jump | .jump => .kec | .kec => .kec

theorem Tbl.idx_next : ∀ tb : Tbl, tb ≠ .kec → tb.next.idx = tb.idx + 1
  | .xor, _ | .mul, _ | .set, _ | .deref, _ | .jump, _ => rfl
  | .kec, h => absurd rfl h

theorem Tbl.idx_inj : ∀ {tb t : Tbl}, tb.idx = t.idx → tb = t := by
  intro tb t h; cases tb <;> cases t <;> first | rfl | exact absurd h (by decide)

/-- The six tables, in order. -/
def Tbl.all : List Tbl := [.xor, .mul, .set, .deref, .jump, .kec]

/-- **One table's ghosts**, fixed at the function's entry: its parts `Q` and old length `start`; its
chunks' `Vec` `hc0` holding `c0` chunks at `cp0`; its parts' sources `src` and rows' bytes `bytes`;
the bytes its dispatch keeps `K`, of them those in no live block `Z` and those the resize keeps
`Kr`; the blocks it keeps live `B`; the bytes its hypotheses read `FP`. -/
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

/-- **The run's ghosts**: the runtime at the entry `σ0`; the frame `F` (RSP `F + 216` at the entry);
the `RowSet` `sf`; the TLS block `tbk` (`IN_TASK` at `xorIt tbk`); `WORKER_ID`'s cell; `T` threads,
this one `w0`; the pool at `p`, its workers at `wp`; the workers' blocks of thread-local storage
`tbs`, `SCRATCH` at `@DTPOFF` `off`, their lines at the entry `lines0`; the regions `rs` that the call
writes or gives back, the pool's bytes off them (`AppendPre.entry`); each table's ghosts `g`. -/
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
  rs : List (BitVec 64 × Nat)
  g : Tbl → TG

namespace AGhost

variable (A : AGhost)

/-- `IN_TASK`'s address. -/
abbrev it [Kraken.Labels] : BitVec 64 := xorIt A.tbk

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

/-- **The pool's memory in the entry's terms**, at any point of the call: its memory at the entry `d`,
or a byte of the record of a worker that may start during the call. All of it is in live blocks of the
pool's own. -/
def PoolR (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem A.p A.wp A.T d q ∨ ∃ i, 0 < i ∧ i < A.T ∧ InRange (A.σ0.thr i) threadBytes q

/-- **What the pool's threads may write during the call**: the pool's memory at the entry `d`, and
what a worker that starts late writes (`LateMem`). -/
def PoolX [Kraken.Labels] (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem A.p A.wp A.T d q ∨ LateMem A.σ0 A.T A.tbs q

variable {A} in
theorem PoolR.toX [Kraken.Labels] {d : DataMem} {q : BitVec 64} (h : A.PoolR d q) : A.PoolX d q :=
  h.imp_right fun ⟨i, h0, hi, h⟩ ↦ .inl (.inl ⟨i, h0, hi, .inl h⟩)

/-- **Table `tb`'s dispatch's ghosts**, its entry `m`. -/
def dg [Kraken.Labels] (tb : Tbl) (m : MachineData) : DGhost where
  m0 := m
  F := A.F
  K := A.Kd tb
  Z := A.Zd tb
  Kr := A.Krd tb
  B := A.Bd tb
  Q := (A.g tb).Q
  start := (A.g tb).start
  tls := A.it
  sf := A.sf
  c0 := (A.g tb).c0
  cp0 := (A.g tb).cp0
  hc0 := (A.g tb).hc0
  src := (A.g tb).src
  bytes := (A.g tb).bytes
  cell := A.cell
  T := A.T
  w0 := A.w0
  σE := A.σ0
  Kp := A.PoolQ m.dmem

end AGhost

/-- The bytes table `tb`'s run writes that a later table may not hold: its `RowSet` words (the
chunks' `Vec` and the length), its chunks' old buffer and its old chunks. -/
def TG.Wr (tb : Tbl) (sf : BitVec 64) (g : TG) (q : BitVec 64) : Prop :=
  InRange (sf + BitVec.ofNat 64 tb.H) 32 q ∨ InRegions (g.hc0.block 24) q ∨
    ∃ c < g.c0, InRange (g.cp0 c) tb.tab.cb q

/-! ## What the run appends

Row `i` of a table is its `i % 2^14`-th in chunk `i / 2^14`. The run appends the rows `start` to `E`,
row `i` with the bytes `TG.bytes i`: which claim wrote it, and in what order, is not said. -/

/-- The table's rows after the append. -/
def TG.E (g : TG) : Nat := g.start + g.Q.rowsBefore g.Q.P 0

/-- **A table's own bytes**, its chunks' `Vec` `hc`, `C` chunks at `cp`: its `RowSet` words, the
chunks' buffer, the chunks. At the entry's values they are `TG.Wr`. -/
def Tbl.Own (tb : Tbl) (sf : BitVec 64) (hc : VecHdr) (cp : Nat → BitVec 64) (C : Nat)
    (q : BitVec 64) : Prop :=
  InRange (sf + BitVec.ofNat 64 tb.H) 32 q ∨ InRegions (hc.block 24) q ∨ ∃ c < C, InRange (cp c) tb.tab.cb q

/-- **A table after its append, but its lengths and the appended rows**, in memory `d`, from the
entry's memory `d0`: its chunks' `Vec` `hc` with the chunks its rows fill, chunk `c` at `cp c`, the old
ones where they were; a new chunk's capacity `2^14`; an old chunk's capacity and pointer the entry's,
and its length when the append does not reach it (`c < start / 2^14`); the old chunks' bytes the
entry's, but the appended rows'. -/
structure TabHdr (tb : Tbl) (sf : BitVec 64) (g : TG) (d0 : DataMem) (hc : VecHdr)
    (cp : Nat → BitVec 64) (d : DataMem) : Prop where
  vec : RawVecAt d (sf + BitVec.ofNat 64 tb.H) hc
  nch : WordAt d (sf + BitVec.ofNat 64 tb.H + 16#64) 8 (chunksOf g.E)
  capC : chunksOf g.E ≤ hc.cap.toNat
  cap63 : 24 * hc.cap.toNat < 2 ^ 63
  old : ∀ c < g.c0, cp c = g.cp0 c
  ptrs : ∀ c < chunksOf g.E, WordAt d (centry hc.ptr c + 8#64) 8 (cp c).toNat
  caps : ∀ c, g.c0 ≤ c → c < chunksOf g.E → WordAt d (centry hc.ptr c) 8 16384
  ents : ∀ c < g.c0, ∀ i < 24, (i < 16 ∨ c < g.start / 16384) →
    d.get? (centry hc.ptr c + BitVec.ofNat 64 i) = d0.get? (centry g.hc0.ptr c + BitVec.ofNat 64 i)
  oldRows : ∀ c < g.c0, ∀ q, InRange (cp c) tb.tab.cb q →
    (∀ i, g.start ≤ i → i < g.E → ¬ rowReg tb.kind cp i q) → d.get? q = d0.get? q

/-- **The appended rows**: row `i` from `start` to `E` holds its bytes. -/
def TabRows (tb : Tbl) (g : TG) (cp : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ i, g.start ≤ i → i < g.E → ∀ b < tb.kind.size,
    d.get? (rowAddr tb.kind cp i + BitVec.ofNat 64 b) = some (g.bytes i b)

/-- **The lengths after the append**: the table's `E`; of each chunk from `start / 2^14` on, its rows
below `E`. -/
def TabLen (tb : Tbl) (sf : BitVec 64) (g : TG) (hc : VecHdr) (d : DataMem) : Prop :=
  WordAt d (sf + BitVec.ofNat 64 (tb.H + 24)) 8 g.E ∧
    ∀ c, g.start / 16384 ≤ c → c < chunksOf g.E → WordAt d (centry hc.ptr c + 16#64) 8 (clen g.E c)

section
variable [Kraken.Labels]

/-- **A byte no table's run writes but as its own**, the runtime at `σ`, memory `d`: data memory, not
the runtime's; off the frame and the stack below it, `IN_TASK`, what the pool's threads write (`PoolX`) and
the workers' lines. -/
structure AOff (S : Nat) (A : AGhost) (m0 : MachineData) (σ : RtState) (d : DataMem) (q : BitVec 64) :
    Prop where
  own : ¬ σ.own q
  mapped : (d.get? q).isSome
  low : ¬ low A.F S q
  it : ¬ InRange A.it 1 q
  pool : 2 ≤ A.T → ¬ A.PoolX m0.dmem q
  lines : 2 ≤ A.T → ∀ lines, TlsScratch σ A.T A.tbs A.off lines d → ∀ i < A.T,
    ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q

/-- A byte of a worker's scratch (its cell or its lines), after `n` tables: off the frame, the stack
below it and the saved registers' words, off the later tables' kept bytes, the pool's memory at the
entry `m0`, `IN_TASK` and the runtime's GOT slots. -/
def LineOff (S n : Nat) (A : AGhost) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ low A.F S q ∧ ¬ upper A.F q ∧ (∀ t, n ≤ t.idx → ¬ (A.g t).K q) ∧ ¬ A.PoolX m0.dmem q ∧
    ¬ InRange A.it 1 q ∧ GotApart q 1

/-- **The bytes `RowSet::append` writes for its caller**, from its entry `m0`: each table's `RowSet`
words, old chunks' buffer and old chunks (`TG.Wr`), with two threads or more the pool's memory, what a
worker that starts late writes (`PoolX`) and the workers' scratches at the entry. -/
def AppW (A : AGhost) (m0 : MachineData) (q : BitVec 64) : Prop :=
  (∃ tb, (A.g tb).Wr tb A.sf q) ∨ (2 ≤ A.T ∧ A.PoolX m0.dmem q) ∨
    (2 ≤ A.T ∧ ∃ i < A.T, InScratch (scratchCell (A.tbs i) A.off) (A.lines0 i) q)

/-- What the run may have changed so far, from the entry `m0`: the runtime's memory and the
unmapped, the call's stack, `AppW`, `IN_TASK` (set during a dispatch, clear between two). -/
def AppMay (S : Nat) (A : AGhost) (m0 : MachineData) (q : BitVec 64) : Prop :=
  A.σ0.own q ∨ (m0.dmem.get? q).isNone ∨ scratch m0 (S + 224) q ∨ AppW A m0 q ∨ InRange A.it 1 q

/-- A byte the runtime may hand out during the run, from the entry `m0`: the runtime's, unmapped,
or in a worker's lines at the entry (which a pass may free). -/
def AGhost.Fresh (A : AGhost) (m0 : MachineData) (q : BitVec 64) : Prop :=
  A.σ0.own q ∨ (m0.dmem.get? q).isNone ∨
    (2 ≤ A.T ∧ ∃ i < A.T, InRange (lineBlock (A.lines0 i)).1 (lineBlock (A.lines0 i)).2 q)

/-- A byte the runtime may own after `n` tables, from the entry `m0`: one it may hand out
(`AGhost.Fresh`), or one of the first `n` tables' old chunks' buffers (the resize's `realloc` gives a
moved buffer back). -/
def AGhost.FreshN (A : AGhost) (n : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  A.Fresh m0 q ∨ ∃ t : Tbl, t.idx < n ∧ InRegions ((A.g t).hc0.block 24) q

/-- A block live at the entry that the run keeps live: of one byte at least, none of the tables' old
chunks' buffers and none of the workers' lines at the entry. -/
def AGhost.KeepBlk (A : AGhost) (b : BitVec 64 × Nat) : Prop :=
  0 < b.2 ∧ (∀ tb, b ∉ (A.g tb).hc0.block 24) ∧ (2 ≤ A.T → ∀ i < A.T, b ≠ lineBlock (A.lines0 i))

/-- **Table `tb` after its append, but its lengths and the appended rows** (`TabHdr`), the runtime at
`σ`, memory `d`: its buffer and its chunks live blocks, the chunks apart from the buffer and from each
other, its `RowSet` words in no live block; its bytes ones it held at the entry or that the runtime
may have handed out since (`AGhost.FreshN`), none a later table's run writes but as its own (`AOff`),
none a later table's at the entry. -/
structure TabSt (S : Nat) (tb : Tbl) (A : AGhost) (m0 : MachineData) (hc : VecHdr)
    (cp : Nat → BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  hdr : TabHdr tb A.sf (A.g tb) m0.dmem hc cp d
  live : ∀ b ∈ hc.block 24, b ∈ σ.live
  chunks : ∀ c < chunksOf (A.g tb).E, (cp c, tb.tab.cb) ∈ σ.live
  sep : ∀ c < chunksOf (A.g tb).E, ∀ q, InRange (cp c) tb.tab.cb q → ¬ InRegions (hc.block 24) q ∧
    ∀ c' < chunksOf (A.g tb).E, c' ≠ c → ¬ InRange (cp c') tb.tab.cb q
  hdrN : ∀ q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q → ¬ InLive σ q
  src : ∀ q, tb.Own A.sf hc cp (chunksOf (A.g tb).E) q → (A.g tb).Wr tb A.sf q ∨ A.FreshN (tb.idx + 1) m0 q
  off : ∀ q, tb.Own A.sf hc cp (chunksOf (A.g tb).E) q → AOff S A m0 σ d q
  later : ∀ t, tb.idx < t.idx → ∀ q, tb.Own A.sf hc cp (chunksOf (A.g tb).E) q → ¬ (A.g t).Wr t A.sf q

/-- **What table `tb`'s run keeps**, from its start (the runtime at `σL`, memory `dS`) to `σ`, `d`,
where its step's context is `X`: the context's chunks' pointer and count, rows' end and old length
the table's; a byte off what it writes (`AOff`) and none of the table's at the entry (`TG.Wr`) as at
the start, still such a byte, none of the table's now nor of the blocks the step frees; a live block
with such a byte still live; such a byte in no live block still in none. The blocks the step frees
hold none of the table's bytes. -/
structure TabStep (S : Nat) (tb : Tbl) (A : AGhost) (m0 : MachineData) (σL : RtState) (dS : DataMem)
    (X : BCtx) (hc : VecHdr) (cp : Nat → BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  ctx : X.cp = hc.ptr ∧ X.C = chunksOf (A.g tb).E ∧ X.E = (A.g tb).E ∧ X.start = (A.g tb).start
  freed : ∀ q, X.Freed q → ¬ tb.Own A.sf hc cp (chunksOf (A.g tb).E) q
  keep : ∀ q, AOff S A m0 σL dS q → ¬ (A.g tb).Wr tb A.sf q → d.get? q = dS.get? q ∧ AOff S A m0 σ d q ∧
    ¬ tb.Own A.sf hc cp (chunksOf (A.g tb).E) q ∧ ¬ X.Freed q
  keepL : ∀ b ∈ σL.live, ∀ q, InRange b.1 b.2 q → AOff S A m0 σL dS q → ¬ (A.g tb).Wr tb A.sf q → b ∈ σ.live
  keepN : ∀ q, AOff S A m0 σL dS q → ¬ (A.g tb).Wr tb A.sf q → ¬ InLive σL q → ¬ InLive σ q

/-- **The tables from the `n`-th on, untouched**: their bytes at the entry as then, none the run
writes but as its own. -/
def Todo (S n : Nat) (A : AGhost) (m0 : MachineData) (σ : RtState) (d : DataMem) : Prop :=
  ∀ t : Tbl, n ≤ t.idx → ∀ q, (A.g t).Wr t A.sf q → d.get? q = m0.dmem.get? q ∧ AOff S A m0 σ d q

/-- **What `RowSet::append` has appended after `n` tables**, the runtime at `σ`, memory `d`: each of
the first `n` tables with a chunks' `Vec` and chunks (`TabSt`), the rows appended (`TabRows`) and the
lengths (`TabLen`), no byte in two of them. After the last table (`n = 6`) this is every table's. -/
def Appended (S n : Nat) (A : AGhost) (m0 : MachineData) (σ : RtState) (d : DataMem) : Prop :=
  ∃ (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64),
    (∀ t : Tbl, t.idx < n → TabSt S t A m0 (hc t) (cp t) σ d ∧ TabRows t (A.g t) (cp t) d ∧
      TabLen t A.sf (A.g t) (hc t) d) ∧
    ∀ t t' : Tbl, t.idx < t'.idx → t'.idx < n → ∀ q,
      t.Own A.sf (hc t) (cp t) (chunksOf (A.g t).E) q →
      ¬ t'.Own A.sf (hc t') (cp t') (chunksOf (A.g t').E) q

/-- **The workers' scratches** after `n` tables, the runtime at `σ`, memory `d`: in place with some
lines (`TlsScratch`), each scratch's bytes `LineOff`, its lines' bytes ones the runtime may have handed
out (`AGhost.FreshN`). -/
def Scratches (S n : Nat) (A : AGhost) (m0 : MachineData) (σ : RtState) (d : DataMem) : Prop :=
  2 ≤ A.T → ∃ lines, TlsScratch σ A.T A.tbs A.off lines d ∧
    (∀ i < A.T, ∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q → LineOff S n A m0 q) ∧
    ∀ i < A.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → A.FreshN n m0 q

/-- **`RowSet::append`'s precondition** at its entry `m0`, with the ghosts `A`: what the prologue
reads (`ProHyp`); each table's dispatch's hypotheses (`THyp`, `RTab`, `JobSrc`, `PubEntry`; `XTls`
for `XOR`), each keeping its bytes and the later tables' (`AGhost.dg`); the tables' parts one array;
with two threads the pool ready and its bytes and its threads' apart from all that the call writes or
gives back (`EntryOk` for the regions `rs`, which hold what the tables write, `TG.Wr`), `IN_TASK`'s block
of thread-local storage worker 0's; the pool's memory (`PoolR`) kept by every table's dispatch (not by
its resize: it is in live blocks), what its threads write apart from the vtables' slots, each byte
of its memory in a block live at the entry that the run keeps live (`KeepBlk`) and that no table keeps live
(`poolLive`: the pool's own heap blocks, `PoolLive`); each
table's footprint `FP` holding what its hypotheses read (the parts' words, the table's `RowSet` words
and its length `start`, its chunks' pointers, the sources, the statics, `WORKER_ID`'s cell, its
vtable's slot), among its kept bytes and, for each earlier table's dispatch, among those its resize
keeps or in a block it keeps live (not the table's own: its chunks' header is in neither), apart from
what the earlier tables write (`TG.Wr`), from `IN_TASK`, from the pool and from the runtime's GOT
slots; each table's `Rows` (its chunks' `Vec` and length) in no live block, not wrapping around; the
workers' scratches (`Scratches`); each table's rows after the append below `2^62` (`rows`); no byte of
one table's `Rows`, old chunks' buffer or old chunks another table's (`wrApart`). -/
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
  entry : 2 ≤ A.T → ∀ tb : Tbl, EntryOk rt (S + 224) A.σ0 A.T A.p A.wp A.cell ⟨A.tbs, A.off, A.lines0⟩ A.rs
    tb.vt m0
  tb0 : 2 ≤ A.T → A.tbs 0 = A.tbk
  rsWr : ∀ tb q, (A.g tb).Wr tb A.sf q → InRegions A.rs q
  rsBuf : ∀ tb, ∀ b ∈ (A.g tb).hc0.block 24, b ∈ A.rs
  poolK : 2 ≤ A.T → ∀ tb q, A.PoolR m0.dmem q → A.Kd tb q
  poolVt : 2 ≤ A.T → ∀ tb : Tbl, ∀ i < 8, ¬ A.PoolX m0.dmem
    (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  poolLive : 2 ≤ A.T → ∀ q, A.PoolR m0.dmem q →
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
  fpPool : 2 ≤ A.T → ∀ tb q, (A.g tb).FP q → ¬ A.PoolX m0.dmem q
  gotFP : ∀ tb q, (A.g tb).FP q → GotApart q 1
  zRows : ∀ tb q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q → (A.g tb).Z q
  sfNw : ∀ tb : Tbl, A.sf.toNat + tb.H + 32 ≤ 2 ^ 64
  scratch : 2 ≤ A.T → ∀ i < A.T, ∀ q, InScratch (scratchCell (A.tbs i) A.off) (A.lines0 i) q → LineOff S 0 A m0 q
  rows : ∀ tb, (A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0 < 2 ^ 62
  kBuf : ∀ tb t q, tb.idx < t.idx → (A.g t).K q → ¬ InRegions ((A.g tb).hc0.block 24) q
  wrApart : ∀ tb t q, tb ≠ t → (A.g tb).Wr tb A.sf q → ¬ (A.g t).Wr t A.sf q

omit [Kraken.Labels] in
/-- `Pool::entry` stays closed where memory keeps the `Pool`. -/
theorem closed_of_agree {p : BitVec 64} {d d' : DataMem}
    (h : ∃ v, entryClosed ≤ v ∧ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v)
    (hag : ∀ q, InRange p poolBytes q → d'.get? q = d.get? q) :
    ∃ v, entryClosed ≤ v ∧ WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 v :=
  h.imp fun _ hv ↦ ⟨hv.1, hv.2.of_agree fun i hi ↦ hag _ (by
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 (by have : poolEntry + 8 ≤ poolBytes := by decide
                           omega) (by decide))⟩

/-- **After `n` tables**, the runtime at `σ`, memory `d`, from the entry `m0`: data memory kept; the
later tables' footprints as at the entry, their kept bytes not the runtime's, their bytes in no live
block still in none, their blocks live; the frame and the stack below it (`low`) and the saved
registers' words (`upper`) neither the runtime's nor in a live block; the pool between two
dispatches and its entry closed, a worker started since the entry with the record the runtime names
(`Woken`), worker 0's entry as at the entry; the entry's saved registers and return address in
the frame (`PSaved`); the frame's words the later tables read: the parts at `F + 88` (`KECCAK`'s
dispatch reuses the word), their end at `F + 128`, their count at `F + 152`; the workers' scratches
(`Scratches`); memory changed only where the run may (`AppMay`); the runtime owning only bytes it may
have handed out or taken back (`AGhost.FreshN`); the blocks live at the entry that the run keeps
(`KeepBlk`) live, and those live since made of such bytes; the threads as at the entry. -/
structure Link (rt : Runtime) (S n : Nat) (A : AGhost) (m0 : MachineData) (σ : RtState) (d : DataMem) :
    Prop where
  kept : Kept m0.dmem d
  fp : ∀ tb, n ≤ tb.idx → ∀ q, (A.g tb).FP q → d.get? q = m0.dmem.get? q
  own : ∀ tb, n ≤ tb.idx → ∀ q, (A.g tb).K q → ¬ σ.own q
  zLive : ∀ tb, n ≤ tb.idx → ∀ q, (A.g tb).Z q → ¬ InLive σ q
  bLive : ∀ tb, n ≤ tb.idx → ∀ b ∈ (A.g tb).B, b ∈ σ.live
  frame : ∀ q, low A.F S q ∨ upper A.F q → ¬ σ.own q ∧ ¬ InLive σ q
  pool : 2 ≤ A.T → PoolAt A.p A.wp A.T d
  closed : 2 ≤ A.T → ∃ v, entryClosed ≤ v ∧ WordAt d (A.p + BitVec.ofNat 64 poolEntry) 8 v
  thr : SameThreads A.σ0 σ
  woken : 2 ≤ A.T → ProverAsm.Runtime.Woken A.T A.wp A.σ0.thr m0.dmem d
  arr0 : 2 ≤ A.T → ∀ q, InRange A.wp workerBytes q → d.get? q = m0.dmem.get? q
  saved : PSaved A.F m0 d
  wpp : n ≤ Tbl.kec.idx → WordAt d (slot A.F 88) 8 A.Q0.pp.toNat
  wlast : n ≤ Tbl.kec.idx → WordAt d (slot A.F 128) 8 (A.Q0.ent A.Q0.P).toNat
  wP : WordAt d (slot A.F 152) 8 A.Q0.P
  scratch : Scratches S n A m0 σ d
  same : SameOutside m0.dmem d (AppMay S A m0)
  ownSub : ∀ q, σ.own q → A.FreshN n m0 q
  liveKeep : ∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ.live
  liveNew : ∀ b ∈ σ.live, b ∉ A.σ0.live → ∀ q, InRange b.1 b.2 q → A.FreshN n m0 q

end

section
variable [Host]

/-- **At table `tb`'s join's end** (`Tbl.jOff`): `between_spec`'s hypotheses (`BHyp`) for the
table's `Rows`, the frame `A.F`, the `RowSet` `A.sf`, `IN_TASK` at `A.it`; the link after the table;
the bytes the step writes but `IN_TASK` and those it frees off the saved registers' words, none of the
later tables' footprints nor the pool's memory, in no worker's scratch; the bytes it writes ones the
run may write (`AppMay`), those it
frees bytes the runtime may have handed out (`AGhost.FreshN`); the table with its chunks and the rows
appended (`TabSt`, `TabRows`), and what its run kept since its start, the runtime at `σL`, memory `dS`
(`TabStep`). -/
def BJoin (tb : Tbl) (K0 : Nat) (rt : Runtime) (S : Nat) (A : AGhost) (m0 : MachineData) (σL : RtState)
    (dS : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (K0 + tb.jOff) ∧ ∃ σ X, X.H = tb.H ∧ X.F = A.F ∧ X.sf = A.sf ∧ X.tls = A.it ∧
    BHyp rt S σ X st.data ∧ Link rt S (tb.idx + 1) A m0 σ st.data.dmem ∧
    (∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → ¬ upper A.F q ∧
      ((∀ t, tb.idx < t.idx → ¬ (A.g t).FP q) ∧ (2 ≤ A.T → ¬ A.PoolX m0.dmem q)) ∧
      (2 ≤ A.T → ∀ lines, TlsScratch σ A.T A.tbs A.off lines st.data.dmem → ∀ i < A.T,
        ¬ InScratch (scratchCell (A.tbs i) A.off) (lines i) q)) ∧
    (∀ q, X.W q → AppMay S A m0 q) ∧ (∀ q, X.Freed q → A.FreshN (tb.idx + 1) m0 q) ∧
    ∃ hc cp, TabSt S tb A m0 hc cp σ st.data.dmem ∧ TabRows tb (A.g tb) cp st.data.dmem ∧
      TabStep S tb A m0 σL dS X hc cp σ st.data.dmem

/-- **At a table's dispatch's entry** (`TEntry`, the runtime at `σL`), with `TableDispatch`'s
hypotheses about the entry `g.m0`: the pool's memory `g.Kp` kept by the dispatch, live at `σL` and in
none of its blocks. -/
def DEntry (tb : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (g : DGhost) (σL : RtState)
    (st : MachineState) : Prop :=
  THyp tb.H S g.m0 g.F g.K g.Z g.B g.Q g.start ∧
    RTab tb g.m0 g.Kr g.Z g.B g.start (g.sf + BitVec.ofNat 64 tb.H) g.c0 g.cp0 g.hc0 ∧
    JobSrc tb g.m0 g.B g.Q g.start g.hc0 g.c0 g.cp0 g.src g.bytes ∧
    PubEntry tb S Sw Sd g.F g.tls g.cell g.T g.w0 g.σE g.Kr g.Kp g.m0.dmem ∧
    (∀ q, g.Kp q → g.K q ∧ InLive σL q ∧ ∀ b ∈ g.B, ¬ InRange b.1 b.2 q) ∧
    TEntry tb (K0 + tb.tOff) rt S g.m0 σL g.F g.K g.Z g.B g.Q g.start g.tls g.sf st

/-- **The `XOR` table's dispatch's end to its join's end**, under `RowSet::append`'s precondition,
from the prologue's end (memory `dS`, mapped where the entry is, the runtime's GOT slots in place)
with the link before the first table and the tables' bytes the entry's (`Todo`). -/
def HJoinX (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (A : AGhost) (m0 : MachineData) : Prop :=
  AppendPre rt S Sw Sd A m0 → ∀ (dS : DataMem) st, Link rt S 0 A m0 A.σ0 dS →
    (2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → m0.dmem.get? q = dS.get? q) →
    (∀ q, (dS.get? q).isSome ↔ (m0.dmem.get? q).isSome) → GotSlots A.σ0 dS → Todo S 0 A m0 A.σ0 dS →
    XEnd K0 rt S Sw Sd m0 A.σ0 dS A.F (A.Kd .xor) (A.Zd .xor) (A.Krd .xor) (A.Bd .xor) A.Q0 (A.g .xor).start
      (ProHyp.tls0 A.F m0) A.sf A.tbk (A.g .xor).c0 (A.g .xor).cp0 (A.g .xor).hc0 (A.g .xor).src
      (A.g .xor).bytes A.cell A.T A.w0 st →
    Eventually (step1 Host.exe) (fun st' ↦ BJoin .xor K0 rt S A m0 A.σ0 dS st' ∨ AtStop st') st

/-- **Table `tb`'s dispatch's end to its join's end** (`drain`'s run and the join, or the inline
path), under `RowSet::append`'s precondition, from the dispatch's entry `st0` with the link before
the table (the runtime at `σ`), its and the later tables' bytes the entry's (`Todo`) and the canonical
ghosts (`AGhost.dg`). -/
def HJoin (tb : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (A : AGhost) (m0 : MachineData) : Prop :=
  AppendPre rt S Sw Sd A m0 → ∀ (σ : RtState) (st0 st : MachineState),
    Link rt S tb.idx A m0 σ st0.data.dmem → Todo S tb.idx A m0 σ st0.data.dmem →
    DEntry tb K0 rt S Sw Sd (A.dg tb st0.data) σ st0 →
    (let g := A.dg tb st0.data;
      DEnd tb K0 rt S Sw Sd g.m0 σ st0.data.dmem g.F g.K g.Z g.Kr g.B g.Q g.start g.tls g.sf g.c0 g.cp0 g.hc0
        g.src g.bytes
        g.cell g.T g.w0 st) →
    Eventually (step1 Host.exe) (fun st' ↦ BJoin tb K0 rt S A m0 σ st0.data.dmem st' ∨ AtStop st') st

end

end

end ProverX64V3Clmul.Trace.Append
