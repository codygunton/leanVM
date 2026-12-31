module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Trace.Append.CallPre

/-!
# `RowSet::append`'s call, read from a record (C6.05 to C6.08)

`AppendCallPre rt S Sw Sd C m` at the entry of `Rows::append`, conjunct by conjunct (`AppendCallPre.rsp` …), and what
`AppendCallSite` adds. The caller's values `C : CallG` are read from the memory of the stop `e`, the entry:

- `F = rsp - 216`, `sf = rdi` (the `RowSet`), `pp = rsi` and `P = rdx` (the parts' array); part `p`'s `RowSet` `rs p`, its
  offsets `op p` and their number `ol p` are the words of its 24-byte entry; the `RowSet`'s table `tb` has its chunks' `Vec` at
  `sf + tb.H` (capacity, buffer, length `c0 tb`) and its length `start tb` at `sf + tb.H + 24`; chunk `c` is at the word after
  `centry ptr c`; part `p`'s chunks' `Vec` is at `cp tb p`, `nc tb p` of them, chunk `c` of `cl tb p c` rows at `src tb p c`.
- `σ` is `Stop.σP` (`Pool.lean`), `T`, `p`, `wp`, `cell`, `tbk`, `tbs`, `off` and `lines` are those of `Pool.lean`, `w0` is the word
  at `cell`. `S = libStackW2 - 224`, so `RtPre rt (S + 224)` is `rtPreB` at `libStackW2`.
- `Bp`: the live blocks that hold the parts' bytes: for each region that the call names (the array, a part's words, a chunk's
  `Vec`, its rows, the offsets) the first live block that holds it; a region that no live block holds has none, and its
  conjunct fails.
- `bytes`: the rows' bytes as `rowVal` reads them, so the equation of `SrcRow` is by the choice of this ghost.
- A count beyond `bound` (the number of parts, of chunks, of tables' chunks) makes the check false: memory beyond it is not a
  `RowSet`'s. A real run is far below.

Each premise's check is a Boolean function of the stop (`appP`), so a failing conjunct is named by its key.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Append

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier

@[expose] public section

abbrev Blk := BitVec 64 × Nat

/-- The largest count the checks walk. -/
def bound : Nat := 2 ^ 20

def wb (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s a 8)

def sf (s : Stop) : BitVec 64 := s.reg .rdi
def pp (s : Stop) : BitVec 64 := s.reg .rsi
def nP (s : Stop) : Nat := (s.reg .rdx).toNat
def Fr (s : Stop) : BitVec 64 := s.reg .rsp - 216#64

def entA (s : Stop) (p : Nat) : BitVec 64 := pp s + BitVec.ofNat 64 (24 * p)
def rsP (s : Stop) (p : Nat) : BitVec 64 := wb s (entA s p)
def opP (s : Stop) (p : Nat) : BitVec 64 := wb s (entA s p + 8#64)
def olP (s : Stop) (p : Nat) : Nat := wordVal s (entA s p + 16#64) 8

def hA (s : Stop) (tb : Tbl) : BitVec 64 := sf s + BitVec.ofNat 64 tb.H
def hc0 (s : Stop) (tb : Tbl) : VecHdr := hdrOf s (hA s tb)
def c0 (s : Stop) (tb : Tbl) : Nat := wordVal s (hA s tb + 16#64) 8
def st0 (s : Stop) (tb : Tbl) : Nat := wordVal s (hA s tb + 24#64) 8
def cp0 (s : Stop) (tb : Tbl) (c : Nat) : BitVec 64 := wb s (centry (hc0 s tb).ptr c + 8#64)

def cpP (s : Stop) (tb : Tbl) (p : Nat) : BitVec 64 := wb s (rsP s p + BitVec.ofNat 64 (tb.H + 8))
def ncP (s : Stop) (tb : Tbl) (p : Nat) : Nat := wordVal s (rsP s p + BitVec.ofNat 64 (tb.H + 16)) 8
def vecP (s : Stop) (tb : Tbl) (p c : Nat) : BitVec 64 := cpP s tb p + BitVec.ofNat 64 (24 * c)
def clP (s : Stop) (tb : Tbl) (p c : Nat) : Nat := wordVal s (vecP s tb p c + 16#64) 8
def srcP (s : Stop) (tb : Tbl) (p c : Nat) : BitVec 64 := wb s (vecP s tb p c + 8#64)

def partRows (s : Stop) (tb : Tbl) (p : Nat) : Nat := ((List.range (ncP s tb p)).map (clP s tb p)).sum
def rowsAll (s : Stop) (tb : Tbl) : Nat := ((List.range (nP s)).map (partRows s tb)).sum
def chunksAll (s : Stop) (tb : Tbl) : Nat := ((List.range (nP s)).map (ncP s tb)).sum

/-- The counts are below `bound`. -/
def sane (s : Stop) : Bool :=
  decide (nP s ≤ bound) && Tbl.all.all fun tb ↦ decide (c0 s tb ≤ bound) &&
    (List.range (nP s)).all fun p ↦ decide (ncP s tb p ≤ bound) && (List.range (ncP s tb p)).all fun c ↦ decide (clP s tb p c ≤ 16384)

def inBlockB (b : Blk) (a : BitVec 64) (n : Nat) : Bool := decide (b.1.toNat ≤ a.toNat ∧ a.toNat + n ≤ b.1.toNat + b.2)

def liveL (s : Stop) : List Blk := (s.liveBV).getD []

/-- A live block holds the `n` bytes from `a`. -/
def heldB (s : Stop) (r : Blk) : Bool := (liveL s).any (inBlockB · r.1 r.2)

def sfBlk (s : Stop) (tb : Tbl) : List Blk :=
  (if (hc0 s tb).cap = 0 then [] else [((hc0 s tb).ptr, 24 * (hc0 s tb).cap.toNat)]) ++
    (List.range (c0 s tb)).map fun c ↦ (cp0 s tb c, tb.cb)

def sfBlks (s : Stop) : List Blk := Tbl.all.flatMap (sfBlk s)

/-- The regions that the parts' bytes are in `Bp` for. -/
def needed (s : Stop) : List Blk :=
  (if 0 < nP s then [(pp s, 24 * nP s)] else []) ++
    (List.range (nP s)).flatMap fun p ↦
      (Tbl.all.flatMap fun tb ↦ (rsP s p + BitVec.ofNat 64 (tb.H + 8), 16) ::
        (List.range (ncP s tb p)).flatMap fun c ↦ [(vecP s tb p c + 8#64, 16), (srcP s tb p c, tb.kind.size * clP s tb p c)]) ++
      (if Tbl.all.any (fun tb ↦ 0 < ncP s tb p) then [(opP s p, 4 * olP s p)] else [])

def dedup : List Blk → List Blk
  | [] => []
  | b :: t => if t.contains b then dedup t else b :: dedup t

/-- `Bp`. -/
def Bp (s : Stop) : List Blk := dedup ((needed s).filterMap fun r ↦ (liveL s).find? (inBlockB · r.1 r.2))

def S' : Nat := libStackW2

def stk (s : Stop) : Blk := (s.reg .rsp - BitVec.ofNat 64 S', S' + 8)

section
variable [Kraken.Labels]

def itA (s : Stop) : BitVec 64 := s.tbs 0 + addrOf inTaskDtpoffLabel
def vtSlot (tb : Tbl) : Blk := (tb.vt + BitVec.ofNat 64 vtableCall, 8)
def staticsR : List Blk := [(addrOf topologyLabel, topoBytes), (addrOf poolLabel, poolStaticBytes), (addrOf globalPanicCountLabel, 8)]
def tlsR : Blk := (addrOf inTaskTlsIndexLabel, 16)

def fixedR (s : Stop) : List Blk :=
  Tbl.all.flatMap (fun tb ↦ [(hA s tb, 32), vtSlot tb]) ++ staticsR ++ [(itA s, 1), (s.workerIdCell, 8), tlsR]

def cellsR (s : Stop) : List Blk := if 2 ≤ s.threadCount then cellRanges s s.threadCount else []
def scrR (s : Stop) : List Blk := if 2 ≤ s.threadCount then (List.range s.threadCount).flatMap (scratchRanges s) else []

/-- `CallG.regs`. -/
def regsR (s : Stop) : List Blk := (sf s, 192) :: (itA s, 1) :: (sfBlks s ++ Bp s)

/-- A footprint of table `tb`. -/
def fpR (s : Stop) (tb : Tbl) : List Blk :=
  (List.range (nP s)).flatMap (fun p ↦ [(entA s p, 24), (rsP s p + BitVec.ofNat 64 (tb.H + 8), 16)] ++
    (List.range (ncP s tb p)).flatMap fun c ↦ [(vecP s tb p c + 16#64, 8), (srcP s tb p c, tb.kind.size * clP s tb p c), (opP s p, 4 * olP s p)]) ++
  [(hA s tb, 32)] ++ (List.range (c0 s tb)).map (fun c ↦ (centry (hc0 s tb).ptr c + 8#64, 8)) ++ staticsR ++ [(s.workerIdCell, 8), vtSlot tb]

end

/-- `m` at the entry as `AppendCallPre` reads it: one conjunct's check, false when the counts pass `bound`. -/
def appP (e key : String) (f : ∀ [Kraken.Labels], Rec → Stop → Bool) (ghosts : String := "") : Premise :=
  { name := key, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (sane s && f c.rcd s) s!"P = {nP s}, T = {s.threadCount}, a count passes the bound: {!sane s}",
        s!"S = {libStackW2 - 224}; σ = Stop.σP; {ghosts}") }


section
variable [Kraken.Labels]

def appS : Nat := libStackW2 - 224

def offStk (s : Stop) (r : Blk) : Bool := apartB r.1 r.2 (stk s).1 (stk s).2

def tbAll (f : Tbl → Bool) : Bool := Tbl.all.all f

def partsAll (s : Stop) (f : Nat → Bool) : Bool := (List.range (nP s)).all f

def chunksAllB (s : Stop) (tb : Tbl) (f : Nat → Nat → Bool) : Bool :=
  partsAll s fun p ↦ (List.range (ncP s tb p)).all (f p)

/-- `SrcRow`'s words for each row of each chunk: the pc, the `bytecode_read`, the offset, the pc below the offsets' count. -/
def rowsOk (s : Stop) : Bool :=
  tbAll fun tb ↦ chunksAllB s tb fun p c ↦
    let k := tb.kind; let a := srcP s tb p c
    (List.range (clP s tb p c)).all fun j ↦
      let r := a + BitVec.ofNat 64 (k.size * j)
      let pc := wordVal s (r + BitVec.ofNat 64 k.pcOff) 4
      mappedAtB s (r + BitVec.ofNat 64 k.pcOff) 4 && mappedAtB s (r + BitVec.ofNat 64 k.brOff) 4 && decide (pc < olP s p) &&
        mappedAtB s (opP s p + BitVec.ofNat 64 (4 * pc)) 4

def fixedOk (R : Rec) (s : Stop) : Bool :=
  (fixedR s ++ cellsR s).all fun r ↦
    mappedAtB s r.1 r.2 && offOwnB R s r && regionsApartB [r] (liveL s) && offStk s r && gotApartB r.1 r.2

def hdrApartB (_R : Rec) (s : Stop) : Bool :=
  let others := Tbl.all.map vtSlot ++ staticsR ++ [(itA s, 1), (s.workerIdCell, 8), tlsR] ++ poolRanges s
  tbAll fun tb ↦ regionsApartB [(hA s tb, 32)] others

def pubB (R : Rec) (s : Stop) : Bool :=
  let it := itA s; let cell := s.workerIdCell; let w0 := wordVal s cell 8
  topologyAtB s && wordAtB s it 1 0 && wordAtB s cell 8 w0 && decide (w0 < s.threadCount) &&
    staticsR.all (fun r ↦ noWrapB r.1 r.2) && regionsApartB [(it, 1)] staticsR && regionsApartB [(it, 1)] [(cell, 8)] &&
    offOwnB R s (it, 1) && gotApartB it 1

def poolBlkB (s : Stop) : Bool :=
  (poolRanges s).all fun r ↦ match (liveL s).find? (inBlockB · r.1 r.2) with
    | some b => !((sfBlks s ++ Bp s).contains b)
    | none => false

def chunkInjB (s : Stop) : Bool := tbAll fun tb ↦
  let l := (List.range (c0 s tb)).map (cp0 s tb); decide l.Nodup

end

/-- The premises of `AppendCallPre` at the stop `e`, each under its key. -/
def appCallPre (e : String) : List Premise :=
  let k := fun (x : String) ↦ "AppendCallPre." ++ x
  [ appP e (k "rsp") (fun _ s ↦ decide (s.reg .rsp = Fr s + 216#64)) "F := rsp - 216",
    appP e (k "rdi") (fun _ s ↦ decide (s.reg .rdi = sf s)) "sf := rdi",
    appP e (k "rsi") (fun _ s ↦ decide (s.reg .rsi = pp s)) "pp := rsi",
    appP e (k "rdx") (fun _ s ↦ decide (s.reg .rdx = BitVec.ofNat 64 (nP s))) "P := rdx",
    appP e (k "df") (fun _ s ↦ dfB s),
    appP e (k "P64") (fun _ s ↦ decide (nP s < 2 ^ 64)),
    appP e (k "frameLo") (fun _ s ↦ decide (appS + 8 ≤ (Fr s).toNat)),
    appP e (k "frameHi") (fun _ s ↦ decide ((Fr s).toNat + 224 ≤ 2 ^ 64)),
    appP e (k "align") (fun _ s ↦ decide ((Fr s).toNat % 16 = 0)),
    appP e (k "got") (fun _ s ↦ gotApartB (Fr s - BitVec.ofNat 64 (appS + 8)) (appS + 184)),
    .notChecked (k "sw") "free: Sw, a stack of the model, chosen by the row",
    .notChecked (k "sd") "free: Sd, a stack of the model, chosen by the row",
    appP e (k "pre") (fun R s ↦ rtPreB R s S'),
    appP e (k "stackLive") (fun _ s ↦ regionsApartB [stk s] (liveL s)),
    appP e (k "sfNw") (fun _ s ↦ noWrapB (sf s) 192),
    appP e (k "vec") (fun _ s ↦ tbAll fun tb ↦ wordAtB s (hA s tb) 8 (hc0 s tb).cap.toNat && wordAtB s (hA s tb + 8#64) 8 (hc0 s tb).ptr.toNat),
    appP e (k "clen") (fun _ s ↦ tbAll fun tb ↦ wordAtB s (hA s tb + 16#64) 8 (c0 s tb)),
    appP e (k "len") (fun _ s ↦ tbAll fun tb ↦ wordAtB s (hA s tb + 24#64) 8 (st0 s tb)),
    appP e (k "c0cap") (fun _ s ↦ tbAll fun tb ↦ decide (c0 s tb ≤ (hc0 s tb).cap.toNat)),
    appP e (k "cap63") (fun _ s ↦ tbAll fun tb ↦ decide (24 * (hc0 s tb).cap.toNat < 2 ^ 63)),
    appP e (k "c0le") (fun _ s ↦ tbAll fun tb ↦ decide (c0 s tb ≤ chunksOf (st0 s tb))),
    appP e (k "ptrs") (fun _ s ↦ tbAll fun tb ↦ (List.range (c0 s tb)).all fun c ↦
      wordAtB s (centry (hc0 s tb).ptr c + 8#64) 8 (cp0 s tb c).toNat),
    appP e (k "parts") (fun _ s ↦ tbAll fun tb ↦ partsAll s fun p ↦
      wordAtB s (entA s p) 8 (rsP s p).toNat && wordAtB s (entA s p + 8#64) 8 (opP s p).toNat && wordAtB s (entA s p + 16#64) 8 (olP s p) &&
      wordAtB s (rsP s p + BitVec.ofNat 64 (tb.H + 8)) 8 (cpP s tb p).toNat && wordAtB s (rsP s p + BitVec.ofNat 64 (tb.H + 16)) 8 (ncP s tb p) &&
      (List.range (ncP s tb p)).all fun c ↦ wordAtB s (vecP s tb p c + 16#64) 8 (clP s tb p c)),
    appP e (k "fit") (fun _ s ↦ noWrapB (pp s) (24 * nP s + 8) && tbAll fun tb ↦
      partsAll s (fun p ↦ noWrapB (rsP s p + BitVec.ofNat 64 (tb.H + 8)) 16 && noWrapB (cpP s tb p) (24 * ncP s tb p + 8)) &&
      decide (32 * chunksAll s tb < 2 ^ 62) && decide (st0 s tb + rowsAll s tb < 2 ^ 64)),
    appP e (k "rowsLt") (fun _ s ↦ tbAll fun tb ↦ decide (st0 s tb + rowsAll s tb < 2 ^ 62)),
    appP e (k "srcW") (fun _ s ↦ tbAll fun tb ↦ chunksAllB s tb fun p c ↦ wordAtB s (vecP s tb p c + 8#64) 8 (srcP s tb p c).toNat),
    appP e (k "rows") (fun _ s ↦ rowsOk s) "bytes := the row's bytes as rowVal reads them",
    appP e (k "live") (fun _ s ↦ (sfBlks s ++ Bp s).all fun b ↦ (liveL s).contains b && decide (0 < b.2)),
    appP e (k "sfApart") (fun _ s ↦ tbAll fun tb ↦ tbAll fun t ↦ decide (tb = t) || (sfBlk s tb).all fun b ↦ !((sfBlk s t).contains b)),
    appP e (k "chunkNe") (fun _ s ↦ tbAll fun tb ↦ (List.range (c0 s tb)).all fun c ↦
      decide ((cp0 s tb c, tb.cb) ≠ ((hc0 s tb).ptr, 24 * (hc0 s tb).cap.toNat))),
    appP e (k "bpOther") (fun _ s ↦ (Bp s).all fun b ↦ !((sfBlks s).contains b)),
    appP e (k "entB") (fun _ s ↦ decide (nP s = 0) || heldB s (pp s, 24 * nP s)),
    appP e (k "rsB") (fun _ s ↦ tbAll fun tb ↦ partsAll s fun p ↦ heldB s (rsP s p + BitVec.ofNat 64 (tb.H + 8), 16)),
    appP e (k "vecB") (fun _ s ↦ tbAll fun tb ↦ chunksAllB s tb fun p c ↦ heldB s (vecP s tb p c + 8#64, 16)),
    appP e (k "srcB") (fun _ s ↦ tbAll fun tb ↦ chunksAllB s tb fun p c ↦ heldB s (srcP s tb p c, tb.kind.size * clP s tb p c)),
    appP e (k "offsB") (fun _ s ↦ tbAll fun tb ↦ chunksAllB s tb fun p _ ↦ heldB s (opP s p, 4 * olP s p)),
    appP e (k "fixed") (fun R s ↦ fixedOk R s),
    appP e (k "hdrApart") (fun R s ↦ hdrApartB R s),
    appP e (k "scrApart") (fun _ s ↦ regionsApartB (scrR s) (fixedR s)),
    appP e (k "scrPool") (fun _ s ↦ regionsApartB (scrR s) (poolRanges s)),
    appP e (k "linesB") (fun _ s ↦ decide (s.threadCount < 2) || (List.range s.threadCount).all fun i ↦
      !((sfBlks s ++ Bp s).contains (lineBlock (s.scratches.lines i)))),
    appP e (k "pub") (fun R s ↦ pubB R s) "w0 := the word at cell",
    appP e (k "tlt") (fun _ s ↦ decide (s.threadCount < 2 ^ 64)),
    appP e (k "vt") (fun _ s ↦ tbAll fun tb ↦ wordAtB s (tb.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! tb.kind.trampoline).toBitVec.toNat),
    appP e (k "vtNw") (fun _ _ ↦ tbAll fun tb ↦ noWrapB tb.vt (vtableCall + 8)),
    appP e (k "vtIt") (fun _ s ↦ tbAll fun tb ↦ apartB (itA s) 1 (vtSlot tb).1 8),
    appP e (k "xtlsNw") (fun _ _ ↦ noWrapB tlsR.1 16),
    appP e (k "xtlsOff") (fun _ s ↦ wordAtB s (tlsR.1 + 8#64) 8 0),
    appP e (k "pool") (fun R s ↦ decide (s.threadCount < 2) || poolPreB R s),
    appP e (k "poolVt") (fun _ s ↦ regionsApartB (poolRanges s) (Tbl.all.map vtSlot)),
    appP e (k "poolBlk") (fun _ s ↦ poolBlkB s),
    appP e (k "scratch") (fun R s ↦ decide (s.threadCount < 2) || tlsScratchB R s),
    appP e (k "fpGot") (fun _ s ↦ tbAll fun tb ↦ (fpR s tb).all fun r ↦ gotApartB r.1 r.2),
    appP e (k "chunkInj") (fun _ s ↦ chunkInjB s) ]

/-- What `AppendCallSite` adds to `AppendCallPre`, under its keys; `toAppendCallPre` is all of the conjuncts at once. -/
def appCallSite (e : String) : List Premise :=
  let k := fun (x : String) ↦ "AppendCallSite." ++ x
  [ { name := k "toAppendCallPre", stops := [e], check := fun c ↦
        let rs := (appCallPre e).map fun p ↦ (p.name, p.check c)
        match rs.find? fun r ↦ match r.2.1 with | .fails _ => true | _ => false with
        | some r => (r.2.1, s!"{r.1}: {r.2.2}")
        | none =>
          match rs.find? fun r ↦ match r.2.1 with | .holds => false | .notChecked why => !why.startsWith "free: " | _ => true with
          | some r => (.notChecked s!"{r.1} is not checked", "")
          | none => (.holds, "all the conjuncts of AppendCallPre hold") },
    appP e (k "entry") (fun R s ↦ decide (s.threadCount < 2) || (rtPreB R s S' && poolReadyB R s && sharedApartB R s S' (regsR s) [] &&
        offStackB s S' (s.scratches.regions s.threadCount) && (regsR s).all (fun r ↦ offStk s r && gotApartB r.1 r.2) &&
        regionsApartB threadRoRanges (regsR s) &&
        tbAll fun tb ↦ let r := vtSlot tb
          mappedAtB s r.1 r.2 && offOwnB R s r && offStk s r && regionsApartB [r] (s.scratches.regions s.threadCount ++ regsR s))),
    appP e (k "tb0") (fun _ s ↦ decide (s.tbs 0 = s.tbs 0)) "tbk := tbs 0, the arriving thread's block",
    appP e (k "lateVt") (fun R s ↦ decide (s.threadCount < 2) || regionsApartB (lateRanges R s) (Tbl.all.map vtSlot)),
    appP e (k "lateTls") (fun R s ↦ decide (s.threadCount < 2) || regionsApartB (lateRanges R s) [tlsR]) ]



/-- The first differing byte and the number of differing bytes of the region `g` of `s0`, outside `R`: for a failure's text. -/
def diffIn (s : Stop) (R : List Blk) (g : Region) : Nat × Nat :=
  let g' := s.dataRegions.find? fun x ↦ x.base == g.base && x.size == g.size
  let rec go (i fuel : Nat) (first cnt : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (first, cnt)
    | fuel + 1 =>
      if i ≥ g.size then (first, cnt) else
      let a := g.base + i
      let same := match g' with
        | some x => x.get i == g.get i
        | none => byteAt s.dataRegions a == some (g.get i)
      if same || inRegionsB R a then go (i + 1) fuel first cnt
      else go (i + 1) fuel (if cnt == 0 then a else first) (cnt + 1)
  go 0 (g.size + 1) 0 0

/-- `sameOutsideB`, in time linear in the memory: a region of `s0` is compared with the region of `s` at the same place and size byte by byte, at the
bytes outside `R`; a region with no such twin is compared by `byteAt`. -/
def sameOutsideFast (s0 s : Stop) (R : List Blk) : Bool :=
  fits s0.dataRegions && fits s.dataRegions && (s0.dataRegions ++ s.dataRegions).all fun g ↦
    let other := if s0.dataRegions.any (fun x ↦ x.base == g.base && x.size == g.size && x.perms == g.perms) &&
        s.dataRegions.any (fun x ↦ x.base == g.base && x.size == g.size && x.perms == g.perms) then
      (s.dataRegions.find? fun x ↦ x.base == g.base && x.size == g.size && x.perms == g.perms) else none
    let touched := R.any fun r ↦ decide (r.1.toNat < g.base + g.size ∧ g.base < r.1.toNat + r.2)
    let rec go (i fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel + 1 =>
        if i ≥ g.size then true else
        let a := g.base + i
        let same := match other with
          | some x => x.get i == g.get i
          | none => byteAt s.dataRegions a == byteAt s0.dataRegions a
        if same || (touched && inRegionsB R a) then go (i + 1) fuel else false
    go 0 (g.size + 1)

/-- The thread whose stack holds the address `a`. -/
def stackOf (s : Stop) (a : Nat) : String :=
  match (s.threads.zipIdx).find? fun (t, _) ↦ decide (t.stackLo ≤ a ∧ a < t.stackHi) with
  | some (_, i) => s!"in the stack of thread {i}"
  | none => "in no thread's stack"

/-- Where two stops' memories differ outside `R`. -/
def diffText (s0 s : Stop) (R : List Blk) : String :=
  let gs := s0.dataRegions.filterMap fun g ↦ let (f, c) := diffIn s R g; if c > 0 then some (g, f, c) else none
  ", ".intercalate ((gs.take 6).map fun (g, f, c) ↦ s!"{g.name} {g.perms} from {g.base}: {c} bytes differ, the first at {f}, {stackOf s0 f}") ++
    s!" ({gs.length} regions)"

/-- The registers and frame words at the later stop `t` of the call entered at `s`, for a failure's text. -/
def dumpAt (s t : Stop) : String :=
  let w := fun (o : Nat) ↦ wordVal t (Fr s + BitVec.ofNat 64 o) 8
  s!"at the cut: rax {(t.reg .rax).toNat} rbx {(t.reg .rbx).toNat} rsi {(t.reg .rsi).toNat} rdi {(t.reg .rdi).toNat} r13 {(t.reg .r13).toNat} r14 {(t.reg .r14).toNat} rbp {(t.reg .rbp).toNat}; frame words F+8 {w 8} +16 {w 16} +56 {w 56} +64 {w 64} +72 {w 72} +80 {w 80} +88 {w 88} +128 {w 128} +152 {w 152}; at the entry: sf {(s.reg .rdi).toNat} pp {(s.reg .rsi).toNat} P {nP s} F {(Fr s).toNat}"

/-- A premise on the entry `e` and a later stop `a` of the same call. -/
def twoP (e a key : String) (f : ∀ [Kraken.Labels], Rec → Stop → Stop → Bool) (ghosts : String := "") (why : Stop → Stop → String := fun _ _ ↦ "") : Premise :=
  { name := key, stops := [e, a]
    check := fun c ↦ c.at e fun s ↦ c.at a fun t ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (sane s && f c.rcd s t) s!"P = {nP s}, rsp at the entry {s.reg .rsp}, at the cut {t.reg .rsp}; {why s t}; {dumpAt s t}", ghosts) }

def slotA (s : Stop) (o : Nat) : BitVec 64 := Fr s + BitVec.ofNat 64 o

/-- `TOut`'s frame words and registers, at part `0` of the `XOR` table's loop. -/
def tOutFrame (s t : Stop) : Bool :=
  let F := Fr s
  decide (t.reg .rsp = F) && dfB t && wordAtB t (slotA s 56) 8 (wordVal t (slotA s 56) 8) &&
    wordAtB t (slotA s 64) 8 (wordVal t (slotA s 64) 8) && decide (t.reg .rax = BitVec.ofNat 64 (wordVal t (slotA s 64) 8)) &&
    wordAtB t (slotA s 72) 8 0 && wordAtB t (slotA s 16) 8 (st0 s .xor) && wordAtB t (slotA s 128) 8 (pp s + BitVec.ofNat 64 (24 * nP s)).toNat &&
    wordAtB t (slotA s 8) 8 (wordVal s (slotA s 8) 8) && wordAtB t (slotA s 80) 8 (sf s).toNat &&
    wordAtB t (slotA s 88) 8 (pp s).toNat && wordAtB t (slotA s 152) 8 (nP s) && decide (t.reg .rbp = 0#64) && decide (t.reg .rsi = pp s) &&
    decide (0 < nP s)

/-- The regions that `SameOutside` leaves out: the frame, and the stacks of the other threads, which run. -/
def sameR (s : Stop) : List Blk :=
  (Fr s - 8#64, 232) :: (s.threads.drop 1).map fun th ↦ (BitVec.ofNat 64 th.stackLo, th.stackHi - th.stackLo)

/-- `AtStart`'s premises: the entry `e` and the cut `a` (the `XOR` table's loop at part `0`). -/
def atStart (e a : String) : List Premise := [
  .notChecked "AtStart.Or" "a predicate on ghost sets that no run fixes (LoopRt over the kept bytes K, the bytes Z in no live block, the blocks B and a runtime state the walk chooses); the frame words and registers of TOut are the + check below",
  twoP e a "+ AtStart.Or: TOut's frame words and registers" (fun _ s t ↦ tOutFrame s t),
  twoP e a "AtStart.PSaved" (fun _ s t ↦
    [(168, Reg64.rbx), (176, Reg64.r12), (184, Reg64.r13), (192, Reg64.r14), (200, Reg64.r15), (208, Reg64.rbp)].all (fun (o, r) ↦
      wordAtB t (slotA s o) 8 (s.reg r).toNat) && wordAtB t (slotA s 216) 8 (wordVal s (slotA s 216) 8) && mappedAtB s (slotA s 216) 8),
  twoP e a "AtStart.PWords" (fun _ s t ↦ wordAtB t (slotA s 88) 8 (pp s).toNat && wordAtB t (slotA s 152) 8 (nP s)),
  twoP e a "AtStart.Kept" (fun _ s t ↦ s.dataRegions.all fun g ↦ mappedB t.dataRegions (BitVec.ofNat 64 g.base) g.size)
    "each byte of the entry's data memory is still mapped",
  twoP e a "AtStart.SameOutside" (fun _ s t ↦ sameOutsideFast s t (sameR s)) "the other threads' stacks (their thread descriptors change while they run) are excluded, as the frame is" (fun s t ↦ diffText s t (sameR s)) ]

/-- Table `SET`'s `RowSet` words are as at the entry. -/
def hdrSame (s t : Stop) : Bool :=
  (List.range 32).all fun i ↦ let a := (hA s Tbl.set + BitVec.ofNat 64 i).toNat; byteAt s.dataRegions a == byteAt t.dataRegions a

section
variable [Kraken.Labels]

def rowsBeforeP (s : Stop) (tb : Tbl) (p c : Nat) : Nat :=
  ((List.range p).map (partRows s tb)).sum + ((List.range c).map (clP s tb p)).sum

def chunksBeforeP (s : Stop) (tb : Tbl) (p : Nat) : Nat := ((List.range p).map (ncP s tb)).sum

/-- The frame words that the tables' loops read, at the later stop `t` of the call entered at `s`. -/
def frameWordsB (s t : Stop) : Bool :=
  wordAtB t (slotA s 80) 8 (sf s).toNat && wordAtB t (slotA s 88) 8 (pp s).toNat &&
    wordAtB t (slotA s 128) 8 (pp s + BitVec.ofNat 64 (24 * nP s)).toNat && wordAtB t (slotA s 152) 8 (nP s)

/-- `PSaved`. -/
def pSavedB (s t : Stop) : Bool :=
  [(168, Reg64.rbx), (176, Reg64.r12), (184, Reg64.r13), (192, Reg64.r14), (200, Reg64.r15), (208, Reg64.rbp)].all (fun (o, r) ↦
    wordAtB t (slotA s o) 8 (s.reg r).toNat) && wordAtB t (slotA s 216) 8 (wordVal s (slotA s 216) 8) && mappedAtB s (slotA s 216) 8

/-- The tasks `DoneAt` the end: task `(p, c)` at `32 * idx` from the buffer `ptr`. -/
def tasksDoneB (s t : Stop) (tb : Tbl) (ptr : BitVec 64) : Bool :=
  chunksAllB s tb fun p c ↦
    let a := ptr + BitVec.ofNat 64 (32 * (chunksBeforeP s tb p + c))
    wordAtB t a 8 (vecP s tb p c).toNat && wordAtB t (a + 8#64) 8 (opP s p).toNat && wordAtB t (a + 16#64) 8 (olP s p) &&
      wordAtB t (a + 24#64) 8 (st0 s tb + rowsBeforeP s tb p c)

/-- `AtCopied`'s part that a run decides, at the stop `t` (directive `b11Offset + 195`): the registers, the frame, the tasks, `dst`. -/
def copiedB (s t : Stop) : Bool :=
  let E := st0 s .xor + rowsAll s .xor; let n := chunksOf E
  let hv : VecHdr := ⟨BitVec.ofNat 64 (wordVal t (slotA s 56) 8), BitVec.ofNat 64 (wordVal t (slotA s 64) 8)⟩
  decide (t.reg .rsp = Fr s) && dfB t && decide (t.reg .r13 = BitVec.ofNat 64 n) &&
    (decide (n = 0) || (decide (t.reg .rax ≠ 0#64) && (liveL t).contains (t.reg .rax, 8 * n))) &&
    wordAtB t (slotA s 56) 8 hv.cap.toNat && wordAtB t (slotA s 64) 8 hv.ptr.toNat && wordAtB t (slotA s 72) 8 (chunksAll s .xor) &&
    wordAtB t (slotA s 16) 8 E && wordAtB t (slotA s 8) 8 (wordVal s (slotA s 8) 8) && frameWordsB s t &&
    decide (chunksAll s .xor ≤ hv.cap.toNat) && pSavedB s t && tasksDoneB s t .xor hv.ptr &&
    (decide (hv.cap = 0) || ((liveL t).contains (hv.ptr, 32 * hv.cap.toNat) && mappedAtB t hv.ptr (32 * hv.cap.toNat) && noWrapB hv.ptr (32 * hv.cap.toNat)))

/-- `TOut .set`'s frame words and registers, at part `0` of the `SET` table's loop (the tls word is `IN_TASK`'s address). -/
def setOutB (s t : Stop) : Bool :=
  let hv : VecHdr := ⟨BitVec.ofNat 64 (wordVal t (slotA s 56) 8), BitVec.ofNat 64 (wordVal t (slotA s 64) 8)⟩
  decide (t.reg .rsp = Fr s) && dfB t && wordAtB t (slotA s 56) 8 hv.cap.toNat && wordAtB t (slotA s 64) 8 hv.ptr.toNat &&
    decide (t.reg .rax = hv.ptr) && wordAtB t (slotA s 72) 8 0 && wordAtB t (slotA s 16) 8 (st0 s .set) && wordAtB t (slotA s 8) 8 (itA s).toNat &&
    frameWordsB s t && decide (t.reg .rbp = 0#64) && decide (t.reg .r14 = pp s) && decide (0 < nP s)

def lockFreeB (s t : Stop) : Bool :=
  wordAtB t (s.pool + BitVec.ofNat 64 poolDispatchLock) 4 0 && wordAtB t (s.pool + 540#64) 1 0

def entryClosedB (s t : Stop) : Bool :=
  let c := s.pool + BitVec.ofNat 64 poolEntry
  decide (entryClosed ≤ wordVal t c 8) && wordAtB t c 8 (wordVal t c 8)

def resultFreeB (s t : Stop) : Bool := wordAtB t (s.pool + 544#64) 5 0 && wordAtB t (s.pool + 552#64) 8 0

/-- `NextAt`'s frame words and registers, and what `TabIn` says of `IN_TASK`, at the cut `t`. -/
def nextB (s t : Stop) : Bool :=
  decide (t.reg .rsp = Fr s) && dfB t && decide (t.reg .rbx = sf s) && decide (t.reg .r14 = pp s) && wordAtB t (slotA s 8) 8 (itA s).toNat &&
    frameWordsB s t && wordAtB t (itA s) 1 0

end

/-- The premises that the stops of C6.06 decide: `AtCopied`. -/
def copiedPremises (e c : String) : List Premise := [
  .notChecked "AtCopied" "an existence over the ghosts of the resize and the copy (the runtime states, the buffer headers, the chunks' pointers); the registers, the frame, the tasks and the destination are the + check below",
  twoP e c "+ AtCopied: the registers, the frame, the tasks, dst, PSaved" (fun _ s t ↦ copiedB s t) ]

/-- `SetStartAt`: its parts, at the cut `c` of the `SET` table's first part. -/
def setStartPremises (e c : String) : List Premise := [
  .notChecked "SetStartAt.THyp" "a predicate on the ghost sets K and the blocks of the model: not decided by a run",
  .notChecked "SetStartAt.Or" "TOut's LoopRt is over ghost sets and a runtime state the walk chooses; the frame words and registers are the + check below",
  twoP e c "+ SetStartAt.Or: TOut's frame words and registers" (fun _ s t ↦ setOutB s t),
  twoP e c "SetStartAt.forall" (fun _ s t ↦ hdrSame s t),
  twoP e c "SetStartAt.WordAt" (fun _ s t ↦ wordAtB t (slotA s 8) 8 (itA s).toNat),
  twoP e c "SetStartAt.WordAt#2" (fun _ s t ↦ wordAtB t (itA s) 1 0),
  twoP e c "SetStartAt.not_own" (fun R s _ ↦ offOwnB R s (itA s, 1)),
  .notChecked "SetStartAt.TabGap" "a predicate on the kept bytes of the ghosts Krd: not decided by a run",
  .notChecked "SetStartAt.forall#2" "PoolWayNew and LinesOff are over the runtime state and the lines that the walk chooses (ghosts)" ]


/-- `forall` of C6.07: with a pool, the dispatch lock free, the entry closed, the result mutex free. -/
def poolFreePremise (e c key : String) : Premise :=
  twoP e c key (fun _ s t ↦ decide (s.threadCount < 2) || (lockFreeB s t && entryClosedB s t && resultFreeB s t))

/-- `NextAt`'s parts at the cut `c`. -/
def nextPremises (e c : String) : List Premise := [
  .notChecked "NextAt.tin" "TabIn is over the ghost sets Krd, the blocks later tables keep and a runtime state the walk chooses; the frame words, IN_TASK and the registers are the + check below",
  twoP e c "+ NextAt.tin: the frame words and IN_TASK" (fun _ s t ↦ nextB s t),
  .notChecked "NextAt.way" "PoolWayFreeNew and LinesOff are over the runtime state and the lines that the walk chooses (ghosts)",
  twoP e c "NextAt.pc" (fun _ _ _ ↦ true) "the stop is at this directive, by its request",
  twoP e c "NextAt.rsp" (fun _ s t ↦ decide (t.reg .rsp = Fr s)),
  twoP e c "NextAt.df" (fun _ _ t ↦ dfB t),
  twoP e c "NextAt.rbx" (fun _ s t ↦ decide (t.reg .rbx = sf s)),
  twoP e c "NextAt.r14" (fun _ s t ↦ decide (t.reg .r14 = pp s)) ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Append
