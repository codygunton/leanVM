module

public import ProverX64V3Clmul.Runtime.RealRun.Idle
public import ProverX64V3Clmul.Runtime.RealRun.Rows.AppendKit

/-!
# The states between the tables of `RowSet::append`, with their ghosts read from the record (C6.05 to C6.08)

`AtStart`, `AtCopied`, `SetStartAt` and `NextAt` speak of runtime states, kept bytes and blocks that the walk chooses. A recorded call has a value for each:

- **The runtime's states** `σL`, `σT`, `σF`, `σ`: `Stop.σP` at the stop of the same point, with the other threads' stacks as the runtime's memory (`Stop.quiet`), since a worker that goes to sleep writes its
  stack. `C.σ` is the same choice at the entry, in `AppendCallPre` too. The lines `l` are `Stop.scratches.lines` there.
- **The earlier memories** `dS`, `dT`, `m0`: the memory at the first arrival at the loop's start, at the loop's end, and at the table's entry, which are stops of the same call.
- **The tasks' `Vec`, the chunks' `Vec` and the chunks' pointers**: the words in the frame and in the `RowSet`.
- **The kept bytes and blocks** `K`, `Z`, `B` (`Krd`, `Kd`, `Zd`, `Bd`): lists of regions that hold them (`krR`, `kdR`, `fixedR`, `bdR`).

A later stop is read without the kernel's own writes since the entry (`Stop.keepRseq`).

Each predicate is a list of named parts, so that a failure names the clause. Three facts are used more than once:

- a live block of a later stop that is not live earlier is made of the runtime's or unmapped bytes (`newsB`); as the live blocks of one stop are pairwise apart and the earlier ones are still live, it shares no
  byte with them;
- `ownB`: the later runtime owns only the earlier one's regions and what was unmapped; `goneB`: which blocks are live no more;
- `sameB`: memory outside the runtime's regions, the live blocks and the threads' variables are the same bytes, but in the regions named.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Append

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Trace ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The blocks sorted by address. -/
def sortB (l : List Blk) : List Blk := l.mergeSort fun a b ↦ decide (a.1.toNat ≤ b.1.toNat)

/-- Each block of `l` is one of `L`, which is sorted. -/
def subB (l L : List Blk) : Bool := (goneOf (sortB l) L).isEmpty

/-- The blocks live at `s` and not at `t`. -/
def goneB (s t : Stop) : List Blk := goneOf (liveL s) (liveL t)

def upTo (n : Nat) : List Tbl := Tbl.all.filter fun t ↦ decide (t.idx < n)
def fromT (n : Nat) : List Tbl := Tbl.all.filter fun t ↦ decide (n ≤ t.idx)

/-- The frame and the stack below it (`low`). -/
def lowR (s : Stop) : Blk := (Fr s - BitVec.ofNat 64 (libStackW2 - 224 + 8), libStackW2 - 224 + 184)

/-- The `Vec` of tasks in the frame. -/
def tasksHdr (s t : Stop) : VecHdr := ⟨BitVec.ofNat 64 (wordVal t (slotA s 56) 8), BitVec.ofNat 64 (wordVal t (slotA s 64) 8)⟩

def rowsE (s : Stop) (tb : Tbl) : Nat := st0 s tb + rowsAll s tb

section
variable [Kraken.Labels]

/-- The fixed bytes but the `RowSet` words. -/
def constR (s : Stop) : List Blk := Tbl.all.map vtSlot ++ staticsR ++ [(s.workerIdCell, 8), tlsR]

/-- `Krd tb`, but `IN_TASK`'s byte. -/
def krR (s : Stop) (tb : Tbl) : List Blk := (fromT (tb.idx + 1)).map (fun t ↦ (hA s t, 32)) ++ constR s

/-- `Kd tb` for the first table. -/
def kdR (s : Stop) : List Blk := fixedR s ++ sfBlks s ++ Bp s ++ poolRanges s

/-- `Bd tb`. -/
def bdR (s : Stop) (tb : Tbl) : List Blk := (fromT tb.idx).flatMap (sfBlk s) ++ Bp s

/-! ## From one stop to a later one -/

/-- The regions are not the runtime's at the later stop `t`, in no live block, and data memory. -/
def idleAt (R : Rec) (t : Stop) (rs : List Blk) : Bool :=
  rs.all (fun r ↦ mappedAtB t r.1 r.2 && offOwnB R t r) && sepB rs (liveL t)

def sameAll (s t : Stop) (rs : List Blk) : Bool := rs.all fun r ↦ sameBytesB s t r.1 r.2

/-- The runtime's regions of `t` are the runtime's or unmapped at `s0`, and the threads' variables have not moved. -/
def ownB (R : Rec) (s0 t : Stop) : Bool := (t.ownRanges R).all (runtimeOrFreshB R s0) && s0.tlsRanges.all t.tlsRanges.contains

/-- The blocks that are new since `s0` are of the runtime's or unmapped bytes. -/
def newsB (R : Rec) (s0 t : Stop) : Bool := let l := goneOf (liveL t) (liveL s0); l.all (runtimeOrFreshB R s0) && sepB l s0.tlsRanges

/-- What is mapped at `s0` outside the runtime's regions is mapped at `t`. -/
def keptB' (R : Rec) (s0 t : Stop) : Bool :=
  let own := s0.ownRanges R
  (s0.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); own.contains r || mappedAtB t r.1 r.2) && t.tlsRanges.all fun r ↦ mappedAtB t r.1 r.2

/-- Outside the runtime's regions at `s0`, in the blocks live there but `but`, and in the threads' variables, `t` has the bytes of `a`, but in the regions `free`. -/
def sameB (R : Rec) (s0 a t : Stop) (free but : List Blk) : Bool :=
  let own := s0.ownRanges R; let but := setOf but
  (s0.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); own.contains r || sameOffB a t free r.1 r.2) &&
    (liveL s0).all (fun b ↦ but.contains (keyOf b) || sameOffB a t free b.1 b.2) && s0.tlsRanges.all fun r ↦ sameOffB a t free r.1 r.2

def threadsB (s0 t : Stop) : Bool :=
  t.threads.map (·.fsBase) == s0.threads.map (·.fsBase) && decide (t.threadCount = s0.threadCount ∧ t.pool = s0.pool ∧ t.workers = s0.workers) &&
    (List.range s0.threadCount).all fun i ↦ t.started i == s0.started i && (!t.started i || t.threadRec i == s0.threadRec i)

/-- **`LoopRt rt S m0 σL dS F K Z B σ h d`**: `s` the entry, `m0` the stop of `m0` and `σL`, `a` that of `dS`, `t` the cut. -/
def loopParts (R : Rec) (s m0 a t : Stop) (K Z B : List Blk) : Parts :=
  let h := tasksHdr s t; let blk := h.block 32
  [("rt", fun _ ↦ rtPreB R t 8), ("live", fun _ ↦ subB blk (liveL t)), ("cap", fun _ ↦ decide (32 * h.cap.toNat < 2 ^ 63)), ("lowOk, lowLive", fun _ ↦ idleAt R t [lowR s]),
    ("keep: the same bytes", fun _ ↦ sameAll m0 t K), ("keep: not the runtime's", fun _ ↦ K.all (offOwnB R t)), ("keep: off the tasks", fun _ ↦ sepB K blk), ("kept", fun _ ↦ keptB' R m0 t),
    ("zLive", fun _ ↦ sepB Z (liveL t)), ("bLive", fun _ ↦ subB B (liveL t)), ("laL", fun _ ↦ rtPreB R m0 8), ("liveL", fun _ ↦ (goneB m0 t).isEmpty), ("ownL", fun _ ↦ ownB R m0 t), ("growL", fun _ ↦ newsB R m0 t),
    ("freshT", fun _ ↦ !blk.any (liveL m0).contains), ("threads", fun _ ↦ threadsB m0 t), ("same", fun _ ↦ sameB R m0 a t [lowR s] [])]

/-! ## `AtStart` (C6.05) -/

def atStartParts (R : Rec) (s t : Stop) : Parts :=
  ("TOut's frame words and registers", fun _ ↦ tOutFrame s t) :: loopParts R s s t t (kdR s) (fixedR s) (bdR s .xor)

/-! ## `AtCopied` (C6.06) -/

/-- The chunks' `Vec` of table `tb` at `t`, and chunk `c`'s pointer. -/
def hdrAt (s t : Stop) (tb : Tbl) : VecHdr := hdrOf t (hA s tb)
def cpAt (s t : Stop) (tb : Tbl) : Array (BitVec 64) :=
  let p := (hdrAt s t tb).ptr; ((List.range (chunksOf (rowsE s tb))).map fun c ↦ wb t (centry p c + 8#64)).toArray

/-- The entries of the old chunks in the buffer: `len` tells for which chunks the length is compared. -/
def entsB (s0 s t : Stop) (tb : Tbl) (len : Nat → Bool) : Bool :=
  let p := (hdrAt s t tb).ptr; let p0 := (hc0 s tb).ptr
  (List.range (c0 s tb)).all fun c ↦ (List.range (if len c then 3 else 2)).all fun i ↦ let o := BitVec.ofNat 64 (8 * i)
    mappedAtB s0 (centry p0 c + o) 8 && wordAtB t (centry p c + o) 8 (wordVal s0 (centry p0 c + o) 8)

/-- **`Copied`**: `a` the loop's start (`dS`), `b` the loop's end (`σT`, `dT`), `t` the cut. -/
def copiedParts (R : Rec) (s a b t : Stop) : Parts :=
  let tb := Tbl.xor; let hv := tasksHdr s t; let hc := hdrAt s t tb; let cp := (cpAt s t tb).toList; let n := chunksOf (rowsE s tb); let old := (hc0 s tb).block 24; let K := krR s tb ++ [(itA s, 1)]
  let hb : Blk := (hA s tb, 24); let buf := hc.block 24; let dst : List Blk := if n = 0 then [] else [(t.reg .rax, 8 * n)]
  [("start", fun _ ↦ sameOutsideFast s a (sameR s))] ++ (loopParts R s s a b (kdR s) (fixedR s) (bdR s tb)).map (fun p ↦ ("loop, " ++ p.1, p.2)) ++
  [("rsz.rs: rt", fun _ ↦ rtPreB R t 8), ("rsz.rs: lowOk", fun _ ↦ idleAt R t [lowR s]), ("rsz.rs: hdrOk", fun _ ↦ idleAt R t [hb]), ("rsz.rs: keep", fun _ ↦ sameAll s t K && idleAt R t K),
    ("rsz.frame", fun _ ↦ sameBytesB b t (Fr s) 168), ("rsz.len, capC, cap63", fun _ ↦ wordAtB t (hA s tb + 16#64) 8 n && decide (n ≤ hc.cap.toNat ∧ 24 * hc.cap.toNat < 2 ^ 63)),
    ("rsz.live, chunks", fun _ ↦ subB (buf ++ cp.map fun p ↦ (p, tb.cb)) (liveL t)), ("rsz.old", fun _ ↦ (List.range (c0 s tb)).all fun c ↦ decide (cp[c]? = some (cp0 s tb c))),
    ("rsz.fresh", fun _ ↦ (List.range n).all fun c ↦ decide (c < c0 s tb) || (wordAtB t (centry hc.ptr c) 8 16384 && wordAtB t (centry hc.ptr c + 16#64) 8 0)),
    ("rsz.blk", fun _ ↦ (goneB b t).all old.contains), ("rsz.fixed: the buffer is no other old block", fun _ ↦ buf.all fun x ↦ old.contains x || !(liveL b).contains x),
    ("rsz.new", fun _ ↦ let l := setOf (liveL b); (cp.drop (c0 s tb)).all fun p ↦ !l.contains (keyOf (p, tb.cb))), ("rsz.ownR", fun _ ↦ ownB R b t), ("rsz.growR", fun _ ↦ newsB R b t),
    ("rsz.fixed, same", fun _ ↦ sameB R b b t [lowR s, hb] old), ("rsz.sep", fun _ ↦ disjointB (buf ++ cp.map fun p ↦ (p, tb.cb))), ("rsz.ents", fun _ ↦ entsB b s t tb fun _ ↦ true), ("rsz.kept", fun _ ↦ keptB' R b t),
    ("rsz.threads", fun _ ↦ threadsB b t), ("rsz.bufAl", fun _ ↦ decide (hc.cap = (hc0 s tb).cap ∧ hc.ptr = (hc0 s tb).ptr ∨ hc.ptr ≠ 0 ∧ hc.ptr.toNat % 8 = 0)),
    ("rsz.newAl", fun _ ↦ (cp.drop (c0 s tb)).all fun p ↦ decide (p ≠ 0 ∧ p.toNat % 16 = 0)), ("dst.live", fun _ ↦ subB dst (liveL t)),
    ("dst.off, noChunk, fresh", fun _ ↦ dst.all (fun x ↦ !buf.contains x && !(liveL b).contains x) && sepB dst (cp.map fun p ↦ (p, tb.cb))),
    ("dst.copied", fun _ ↦ (List.range n).all fun c ↦ wordAtB t (t.reg .rax + BitVec.ofNat 64 (8 * c)) 8 ((cp[c]?).getD 0).toNat),
    ("frame, tasks, saved, rax, r13", fun _ ↦ copiedB s t), ("tlive", fun _ ↦ subB (hv.block 32) (liveL t))]

/-! ## The first tables done (`OutAtOff`) -/

/-- The bytes of a block, by one look for its region. -/
def getB (s : Stop) (a : BitVec 64) (n : Nat) : Option (Nat → UInt8) := (wholeOf s.dataRegions a.toNat n).map fun g i ↦ g.get (a.toNat - g.base + i)

/-- `TabOut.rows`: row `j` of chunk `c` of part `p` is row `start + rowsBefore p c + j` of the table at `t`, its `bytecode_read` increased by its pc's offset. -/
def rowsB (s t : Stop) (tb : Tbl) (cp : Array (BitVec 64)) : Bool :=
  let k := tb.kind; let dst := cp.map fun p ↦ getB t p tb.cb
  partsAll s fun p ↦ match getB s (opP s p) (4 * olP s p) with
    | none => decide (ncP s tb p = 0)
    | some off => (List.range (ncP s tb p)).all fun c ↦
      let i0 := st0 s tb + rowsBeforeP s tb p c; let n := clP s tb p c
      match getB s (srcP s tb p c) (k.size * n) with
      | none => decide (n = 0)
      | some src => allBelow (fun j ↦
        let i := i0 + j; let a := k.size * j
        match dst[i / 16384]? with
        | some (some d) =>
          let b := k.size * (i % 16384); let w := fun (f : Nat → UInt8) (o : Nat) ↦ (f o).toNat + 256 * (f (o + 1)).toNat + 65536 * (f (o + 2)).toNat + 16777216 * (f (o + 3)).toNat
          allBelow (fun x ↦ (decide (k.brOff ≤ x) && decide (x < k.brOff + 4)) || src (a + x) == d (b + x)) k.size &&
            decide (w d (b + k.brOff) = (w src (a + k.brOff) + w off (4 * w src (a + k.pcOff))) % 2 ^ 32)
        | _ => false) n

/-- The bytes of chunk `c` that hold rows from `start` on. -/
def newRows (s : Stop) (tb : Tbl) (c : Nat) (p : BitVec 64) : List Blk :=
  let lo := max (st0 s tb) (16384 * c); let hi := min (rowsE s tb) (16384 * (c + 1))
  if lo < hi then [(p + BitVec.ofNat 64 (tb.kind.size * (lo - 16384 * c)), tb.kind.size * (hi - lo))] else []

/-- **`TabFinSep tb n`** at `t`. -/
def tabParts (R : Rec) (s t : Stop) (n : Nat) (tb : Tbl) : Parts :=
  let E := rowsE s tb; let m := chunksOf E; let hc := hdrAt s t tb; let cpA := cpAt s t tb; let cp := cpA.toList; let blks := hc.block 24 ++ cp.map fun p ↦ (p, tb.cb); let live0 := setOf (liveL s)
  let lines := (lineRanges s).filter fun b ↦ decide (0 < b.2); let sf := sfBlks s
  [("cnt, len, cap", fun _ ↦ wordAtB t (hA s tb + 16#64) 8 m && wordAtB t (hA s tb + 24#64) 8 E && decide (m ≤ hc.cap.toNat ∧ 24 * hc.cap.toNat < 2 ^ 63 ∧ c0 s tb ≤ m)),
    ("old", fun _ ↦ (List.range (c0 s tb)).all fun c ↦ decide (cp[c]? = some (cp0 s tb c))),
    ("lens", fun _ ↦ (List.range m).all fun c ↦ decide (c < st0 s tb / 16384) || wordAtB t (centry hc.ptr c + 16#64) 8 (min 16384 (E - 16384 * c))),
    ("caps", fun _ ↦ (List.range m).all fun c ↦ decide (c < c0 s tb) || wordAtB t (centry hc.ptr c) 8 16384), ("ents", fun _ ↦ entsB s s t tb fun c ↦ decide (c < st0 s tb / 16384)),
    ("rows", fun _ ↦ rowsB s t tb cpA), ("kept", fun _ ↦ (cp.take (c0 s tb)).zipIdx.all fun x ↦ sameOffB s t (newRows s tb x.2 x.1) x.1 tb.cb),
    ("wrap, sep, bufSep", fun _ ↦ sepSelfB blks), ("bufAl, newAl", fun _ ↦ decide (hc.cap = (hc0 s tb).cap ∧ hc.ptr = (hc0 s tb).ptr ∨ hc.ptr ≠ 0 ∧ hc.ptr.toNat % 8 = 0) && (cp.drop (c0 s tb)).all fun p ↦ decide (p ≠ 0 ∧ p.toNat % 8 = 0)),
    ("hdr", fun _ ↦ idleAt R t [(hA s tb, 32)]), ("live", fun _ ↦ subB blks (liveL t)), ("other: not Foreign", fun _ ↦ blks.all fun b ↦ !live0.contains (keyOf b) || sf.contains b || (decide (2 ≤ s.threadCount) && lines.contains b)),
    ("other: none of a later table", fun _ ↦ let l := (fromT n).flatMap (sfBlk s); blks.all fun b ↦ !l.contains b), ("loose", fun _ ↦ blks.all fun b ↦ !live0.contains (keyOf b) || sf.contains b || lines.contains b),
    ("lines", fun _ ↦ decide (s.threadCount < 2) || (lineRanges t).all fun l ↦ decide (l.2 = 0) || !blks.contains l)]

/-- **`OutAtOff n S C m σ d`** at `t`. -/
def outParts (R : Rec) (s t : Stop) (n : Nat) : Parts :=
  let lines := (lineRanges s).filter fun b ↦ decide (0 < b.2); let sf := sfBlks s; let mine := sf ++ if 2 ≤ s.threadCount then lines else []; let late := if 2 ≤ s.threadCount then lateRanges R s else []
  let hdrs := Tbl.all.map fun tb ↦ (hA s tb, 32); let mineS := setOf mine; let outs := (liveL s).filter fun b ↦ !mineS.contains (keyOf b)
  [("saved", fun _ ↦ pSavedB s t && idleAt R t [(slotA s 168, 56)]), ("idle: the same bytes", fun _ ↦ sameB R s s t (stk s :: (itA s, 1) :: hdrs ++ late) (liveL s)), ("idle: not the runtime's", fun _ ↦ ownB R s t),
    ("idle: in no live block", fun _ ↦ newsB R s t), ("outside: live", fun _ ↦ (goneB s t).all mine.contains),
    ("outside: the same bytes", fun _ ↦ let free := poolRanges s ++ late; outs.all fun b ↦ sameOffB s t free b.1 b.2), ("outside: lines", fun _ ↦ decide (s.threadCount < 2) || (lineRanges t).all fun l ↦ decide (l.2 = 0) || !outs.contains l),
    ("threads", fun _ ↦ threadsB s t)] ++
  (upTo n).flatMap (fun tb ↦ (tabParts R s t n tb).map fun p ↦ (s!"table {tb.idx}, {p.1}", p.2)) ++
  [("fin: no block in two tables", fun _ ↦ sepSelfB ((upTo n).flatMap fun tb ↦ (hdrAt s t tb).block 24 ++ (cpAt s t tb).toList.map fun p ↦ (p, tb.cb)))]

/-- **`PoolWayNew rt C m σ l d ∧ LinesOff C l tb`** at `t`, `l` its lines. -/
def wayParts (R : Rec) (s t : Stop) (tb : Tbl) : Parts :=
  let lines0 := lineRanges s; let regs := regsR s
  if s.threadCount < 2 then [] else
  [("since.own", fun _ ↦ ownB R s t), ("since.kept", fun _ ↦ keptB' R s t), ("live", fun _ ↦ (goneB s t).all fun b ↦ lines0.contains b || regs.contains b), ("new", fun _ ↦ newsB R s t), ("since.threads, started, workers, len", fun _ ↦
      threadsB s t && wordAtB t (s.pool + BitVec.ofNat 64 poolWorkers) 8 s.workers.toNat && wordAtB t (s.pool + BitVec.ofNat 64 poolWorkersLen) 8 s.threadCount),
    ("since.lines", fun _ ↦ (lineRanges t).all fun l ↦ decide (l.2 = 0) || lines0.contains l || regs.contains l || (!(liveL s).contains l && (liveL t).contains l)),
    ("stat", fun _ ↦ sameAll s t (Tbl.all.map vtSlot ++ staticsR ++ [(s.workerIdCell, 8)])), ("ro", fun _ ↦ sameAll s t threadRoRanges), ("rt", fun _ ↦ rtPreB R t 8), ("tls", fun _ ↦ tlsScratchB R t),
    ("LinesOff", fun _ ↦ let l := (fromT tb.idx).flatMap (sfBlk s) ++ Bp s; (lineRanges t).all fun x ↦ decide (x.2 = 0) || !l.contains x)]

/-! ## `SetStartAt` (C6.07) -/

/-- `PartsBytes` of table `tb`. -/
def partsR (s : Stop) (tb : Tbl) : List Blk :=
  (List.range (nP s)).flatMap fun p ↦ [(entA s p, 24), (rsP s p + BitVec.ofNat 64 (tb.H + 8), 16)] ++ (List.range (ncP s tb p)).map fun c ↦ (vecP s tb p c + 16#64, 8)

/-- `THyp` of table `tb` at `m0`. -/
def hypParts (s m0 : Stop) (tb : Tbl) : Parts :=
  let F := Fr s; let K := partsR s tb
  [("frame", fun _ ↦ decide (libStackW2 - 224 + 8 ≤ F.toNat ∧ F.toNat + 176 ≤ 2 ^ 64)), ("got", fun _ ↦ gotApartB (lowR s).1 (libStackW2 - 224 + 176)), ("parts", fun _ ↦ sameAll s m0 K),
    ("fit", fun _ ↦ noWrapB (pp s) (24 * nP s + 8) && partsAll s (fun p ↦ noWrapB (rsP s p + BitVec.ofNat 64 (tb.H + 8)) 16 && noWrapB (cpP s tb p) (24 * ncP s tb p + 8)) && decide (32 * chunksAll s tb < 2 ^ 62 ∧ rowsE s tb < 2 ^ 64)),
    ("keepLow", fun _ ↦ sepB K [lowR s])]

/-- **`TabGap tb S C m m0 σL K`**, `K` the bytes `Krd tb` but `IN_TASK`; `d` the stop of `m0` and `σL`. -/
def gapParts (R : Rec) (s d : Stop) (tb : Tbl) : Parts :=
  let K := krR s tb; let buf := (hc0 s tb).block 24; let chunks := (List.range (c0 s tb)).map fun c ↦ (cp0 s tb c, tb.cb); let later := (fromT (tb.idx + 1)).flatMap (sfBlk s)
  [("hdrOff", fun _ ↦ idleAt R d [(hA s tb, 32)]), ("buf, bufLive, chunks", fun _ ↦ subB (buf ++ chunks) (liveL d)), ("buf, chunksM", fun _ ↦ sameAll s d (buf ++ chunks)), ("keep", fun _ ↦ sameAll s d K && idleAt R d K),
    ("keepLow, keepHdr", fun _ ↦ sepB K [lowR s, (hA s tb, 24)]), ("parts", fun _ ↦ subB (Bp s) (liveL d) && sameAll s d (Bp s)), ("itOff", fun _ ↦ sepB [(itA s, 1)] (liveL d)),
    ("later", fun _ ↦ subB later (liveL d) && sameAll s d later)] ++ (outParts R s d tb.idx).map fun p ↦ ("saved, " ++ p.1, p.2)

/-! ## `NextAt` (C6.08) -/

/-- **`TabIn tb rt S C m σF d`** at `t`. -/
def tabInParts (R : Rec) (s t : Stop) (tb : Tbl) : Parts :=
  let K := krR s tb; let later := (fromT (tb.idx + 1)).flatMap (sfBlk s) ++ Bp s
  [("rs.rt", fun _ ↦ rtPreB R t 8), ("rs.lowOk, hdrOk", fun _ ↦ idleAt R t [lowR s, (hA s tb, 24)]), ("kr", fun _ ↦ sameAll s t K && idleAt R t K), ("later", fun _ ↦ subB later (liveL t) && sameAll s t later),
    ("it0, the frame's words", fun _ ↦ nextB s t), ("itOwn, itLive", fun _ ↦ idleAt R t [(itA s, 1)])] ++ (outParts R s t (tb.idx + 1)).map fun p ↦ ("saved, " ++ p.1, p.2)

def freeParts (s t : Stop) : Parts :=
  if s.threadCount < 2 then [] else [("free: the lock", fun _ ↦ lockFreeB s t), ("closed", fun _ ↦ entryClosedB s t), ("result", fun _ ↦ resultFreeB s t)]

end

/-! ## The premises -/

/-- A premise by its parts, on the entry and later stops of its call: each with the other threads' stacks as the runtime's. Where only the kernel's writes or the idle pool's make it false, the answer says so (`offIdle`). -/
def partsP (ids : List String) (key : String) (f : ∀ [Kraken.Labels], Rec → List Stop → Parts) (ghosts : String := "") : Premise :=
  { name := key, stops := ids, proved := false, check := fun c ↦
      c.onHost fun h ↦ offIdle (fun late ↦
      let rec go : List String → List Stop → Verdict × String
        | [], l => c.onHost fun h ↦ letI : Host := h
          let l := l.reverse
          if !(l.head?.map sane).getD false then (.fails "a count passes the bound", ghosts) else
          let bad := (f c.rcd l).filterMap fun p ↦ if p.2 () then none else some p.1
          (verdictOf bad.isEmpty (", ".intercalate bad), ghosts)
        | i :: is, l => c.at i fun s ↦ go is ((match l.getLast? with | none => s | some e => late s e).quiet :: l)
      go ids []) h }

def ghostText : String := "σ: Stop.σP of each stop, the other threads' stacks the runtime's; K, Z, B: the regions of AppendState.lean"

def atStartP (e t : String) : Premise :=
  partsP [e, t] "AtStart.Or" (fun R l ↦ match l with | [s, t] => atStartParts R s t | _ => [("stops", fun _ ↦ false)]) ("TOut at part 0; " ++ ghostText)

def atCopiedP (e a b t : String) : Premise :=
  partsP [e, a, b, t] "AtCopied" (fun R l ↦ match l with | [s, a, b, t] => copiedParts R s a b t | _ => [("stops", fun _ ↦ false)])
    ("dS: the memory at the XOR loop's start; σT, dT: at its end; hc, cp: the RowSet's words; dp: RAX; " ++ ghostText)

def setStartPs (e d t : String) : List Premise := [
  partsP [e, d] "SetStartAt.THyp" (fun _ l ↦ match l with | [s, d] => hypParts s d .set | _ => [("stops", fun _ ↦ false)]) "K: PartsBytes",
  partsP [e, d, t] "SetStartAt.Or" (fun R l ↦ match l with
    | [s, d, t] => ("TOut's frame words and registers", fun _ ↦ setOutB s t) :: loopParts R s d d t (partsR s .set) [] []
    | _ => [("stops", fun _ ↦ false)]) ("TOut at part 0; d: the state at the SET table's entry; " ++ ghostText),
  partsP [e, d] "SetStartAt.forall" (fun _ l ↦ match l with | [s, d] => [("the SET table's words", fun _ ↦ sameBytesB s d (hA s .set) 32)] | _ => [("stops", fun _ ↦ false)]),
  partsP [e, d] "SetStartAt.WordAt" (fun _ l ↦ match l with | [s, d] => [("F + 8", fun _ ↦ wordAtB d (slotA s 8) 8 (itA s).toNat)] | _ => [("stops", fun _ ↦ false)]),
  partsP [e, d] "SetStartAt.WordAt#2" (fun _ l ↦ match l with | [s, d] => [("IN_TASK", fun _ ↦ wordAtB d (itA s) 1 0)] | _ => [("stops", fun _ ↦ false)]),
  partsP [e, d] "SetStartAt.not_own" (fun R l ↦ match l with | [s, d] => [("IN_TASK", fun _ ↦ offOwnB R d (itA s, 1))] | _ => [("stops", fun _ ↦ false)]),
  partsP [e, d] "SetStartAt.TabGap" (fun R l ↦ match l with | [s, d] => gapParts R s d .set | _ => [("stops", fun _ ↦ false)]) ghostText,
  partsP [e, d] "SetStartAt.forall#2" (fun R l ↦ match l with | [s, d] => wayParts R s d .set | _ => [("stops", fun _ ↦ false)]) ("l: the lines at the SET table's entry; " ++ ghostText),
  partsP [e, d] "forall" (fun _ l ↦ match l with | [s, d] => freeParts s d | _ => [("stops", fun _ ↦ false)]) ]

def nextPs (e t : String) : List Premise := [
  partsP [e, t] "NextAt.tin" (fun R l ↦ match l with | [s, t] => tabInParts R s t .deref | _ => [("stops", fun _ ↦ false)]) ghostText,
  partsP [e, t] "NextAt.way" (fun R l ↦ match l with | [s, t] => wayParts R s t .jump ++ freeParts s t | _ => [("stops", fun _ ↦ false)]) ("l: the lines there; " ++ ghostText),
  twoP e t "NextAt.pc" (fun _ _ _ ↦ true) "the stop is at this directive, by its request",
  twoP e t "NextAt.rsp" (fun _ s t ↦ decide (t.reg .rsp = Fr s)),
  twoP e t "NextAt.df" (fun _ _ t ↦ dfB t),
  twoP e t "NextAt.rbx" (fun _ s t ↦ decide (t.reg .rbx = sf s)),
  twoP e t "NextAt.r14" (fun _ s t ↦ decide (t.reg .r14 = pp s)) ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Append
