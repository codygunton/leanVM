module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.AppendState
public import ProverX64V3Clmul.Pool.FinishCall.CntPre
public import ProverX64V3Clmul.Execute.SegRun.Top.FinCut
public import Std.Data.HashMap

/-!
# `segments::finish`'s state, read from a record (C6.02 to C6.04, C6.09)

`F : FinG` at directive 3625 or 3847 of `segments::run`, where RSP is the frame's base `R`. Its values are words of the memory there:

- `sv`, `rs`, `rows`, `base`, `L`: the frame's words at 272, 120, 992, 24, 16; `tot`, `P` the words at `rs + 32`, `rs + 40`; `seg j`, `op j` the word at `32` of output `j`; the lanes `ln j`, `nl j` those at 568 and 576.
- `A`: the `RowSet` at `rows` and the outputs', as `srcOf` reads them. `Bs`: the live blocks that hold the parts' bytes.
- `fx k`: output `k`'s fixups decoded from its `Vec` at 320, each with its count's address and the delta of its cell in the overlay table at 408 (`segOf`); `sb`: what `SegFixupsReads` names.
- `σ`: `Stop.σP` with the other threads' stacks as the runtime's (`Stop.quiet`); `m0`: the stop with RSP at the entry's, `R + 2440`. The stacks: `c.S = 16384`, so `S = c.S + walkFrame` and `S0 = S + 2448`.

`PassW` is checked through a cover (`passCov`): every chunk of the outputs' rows and every buffer of counts; a fixup's count is inside its chunk by `CountAt`. A check through the cover asks more than the premise.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL sortB getB lowR staticsR tlsR vtSlot itA partsR)

@[expose] public section

/-! ## The values -/

def R (s : Stop) : BitVec 64 := s.reg .rsp
/-- A choice: a setup of the pool in the call needs more than `libStackW2`. -/
def cS : Nat := 16384
def S : Nat := cS + ProverX64V3Clmul.Execute.WalkMem.walkFrame
def S0 : Nat := S + 2448

def fw (s : Stop) (o : Nat) : BitVec 64 := R s + BitVec.ofNat 64 o
def sv (s : Stop) : BitVec 64 := wb s (fw s 272)
def rs (s : Stop) : BitVec 64 := wb s (fw s 120)
def rows (s : Stop) : BitVec 64 := wb s (fw s 992)
def base (s : Stop) : BitVec 64 := wb s (fw s 24)
def L (s : Stop) : Nat := wordVal s (fw s 16) 8
def h0 (s : Stop) : VecHdr := hdrOf s (sv s)
def len0 (s : Stop) : Nat := wordVal s (sv s + 16#64) 8
def tot (s : Stop) : BitVec 64 := wb s (rs s + 32#64)
def P (s : Stop) : Nat := wordVal s (rs s + 40#64) 8
def out (s : Stop) (j : Nat) : BitVec 64 := base s + BitVec.ofNat 64 (584 * j)
def seg (s : Stop) (j : Nat) : BitVec 64 := wb s (out s j + 32#64)
def ol (s : Stop) (j : Nat) : Nat := wordVal s (out s j + 40#64) 8
def ln (s : Stop) (j : Nat) : Blk := (wb s (out s j + 568#64), 200 * wordVal s (out s j + 576#64) 8)

def hA (s : Stop) (tb : Tbl) : BitVec 64 := rows s + BitVec.ofNat 64 tb.H
def hc0 (s : Stop) (tb : Tbl) : VecHdr := hdrOf s (hA s tb)
def c0 (s : Stop) (tb : Tbl) : Nat := wordVal s (hA s tb + 16#64) 8
def st (s : Stop) (tb : Tbl) : Nat := wordVal s (hA s tb + 24#64) 8
def cp0 (s : Stop) (tb : Tbl) (c : Nat) : BitVec 64 := wb s (centry (hc0 s tb).ptr c + 8#64)
def cpA (s : Stop) (tb : Tbl) (j : Nat) : BitVec 64 := out s j + 48#64 + BitVec.ofNat 64 (tb.H + 8)
def nc (s : Stop) (tb : Tbl) (j : Nat) : Nat := wordVal s (cpA s tb j + 8#64) 8
def vec (s : Stop) (tb : Tbl) (j c : Nat) : BitVec 64 := wb s (cpA s tb j) + BitVec.ofNat 64 (24 * c)

/-- A chunk of an output's rows: its table, its output, its `Vec`'s words (at `8`), its rows' address and number. -/
structure Chunk where
  tb : Tbl
  j : Nat
  ent : BitVec 64
  src : BitVec 64
  cl : Nat

def chunksOfOut (s : Stop) (tb : Tbl) (j : Nat) : List Chunk :=
  (List.range (nc s tb j)).map fun c ↦ let v := vec s tb j c; ⟨tb, j, v + 8#64, wb s (v + 8#64), wordVal s (v + 16#64) 8⟩

def chunks (s : Stop) : List Chunk := Tbl.all.flatMap fun tb ↦ (List.range (L s)).flatMap (chunksOfOut s tb)

def Chunk.rowsR (c : Chunk) : Blk := (c.src, c.tb.kind.size * c.cl)

def sane (s : Stop) : Bool :=
  decide (L s ≤ 4096 ∧ P s < 2 ^ 30 ∧ len0 s < 2 ^ 30) && Tbl.all.all fun tb ↦ decide (c0 s tb ≤ 2 ^ 16) &&
    (List.range (L s)).all fun j ↦ decide (nc s tb j ≤ 2 ^ 16 ∧ ol s j < 2 ^ 30) && (chunksOfOut s tb j).all fun c ↦ decide (c.cl ≤ 16384)

def sfBlk (s : Stop) (tb : Tbl) : List Blk := (hc0 s tb).block 24 ++ (List.range (c0 s tb)).map fun c ↦ (cp0 s tb c, tb.cb)
def sfBlks (s : Stop) : List Blk := Tbl.all.flatMap (sfBlk s)

/-- What `FinBlks` asks a block of `Bs` for. -/
def needed (s : Stop) (cs : List Chunk) : List Blk :=
  (List.range (L s)).flatMap (fun j ↦ Tbl.all.map fun tb ↦ (cpA s tb j, 16)) ++ cs.flatMap fun c ↦ [(c.ent, 16), c.rowsR, (seg s c.j, 4 * ol s c.j)]

def Bs (s : Stop) (cs : List Chunk) : List Blk := let a := s.liveArr; nubB ((needed s cs).filterMap (holderOf a))

def cntR (s : Stop) : List Blk := (tot s, 4 * P s) :: (List.range (L s)).map fun j ↦ (seg s j, 4 * P s)

/-- A cover of `PassW`. -/
def passCov (s : Stop) (cs : List Chunk) : List Blk := cs.map Chunk.rowsR ++ cntR s

/-! ## The fixups -/

def w4 (f : Nat → UInt8) (o : Nat) : Nat := (f o).toNat + 256 * (f (o + 1)).toNat + 65536 * (f (o + 2)).toNat + 16777216 * (f (o + 3)).toNat

/-- Output `o`'s fixups, decoded: the clauses of `SegFixupsAt` that fail, the counts with their deltas (`fx`), whether a count is off its row's pc, and the regions of `SegFixupsReads`. -/
structure SegB where
  bad : List String
  fx : Array (BitVec 64 × Nat)
  pcOk : Bool
  reads : List Blk

/-- The overlay table's map, a cell to its bucket and delta; the flag tells that no key is in two buckets. -/
def overlayOf (c b : Nat → UInt8) (mask : Nat) : Std.HashMap Nat (Nat × Nat) × Bool :=
  (List.range (mask + 16)).foldl (fun (m, ok) j ↦ if (c j).toNat < 0x80 then
    let i := j &&& mask; let o := 48 * (mask - i); let k := w4 b o
    match m[k]? with
    | some (i', _) => (m, ok && i' == i)
    | none => (m.insert k (i, w4 b (o + 44)), ok) else (m, ok)) (∅, true)

open ProverAsm.Model.Segments in
/-- `RawTable.Rep`'s `reach` for the key `k` in bucket `i`: a group of its probe sequence has it, and no group before has an `EMPTY` byte. -/
def reachB (c b : Nat → UInt8) (mask k : Nat) : Bool :=
  let h := foldHash k; let t := h2 h
  let rec go (n pos fuel : Nat) : Bool := match fuel with
    | 0 => false
    | fuel + 1 => (List.range 16).any (fun j ↦ c (pos + j) == t && w4 b (48 * (mask - ((pos + j) &&& mask))) == k) ||
        (!(List.range 16).any (fun j ↦ c (pos + j) == ctrlEmpty) && go (n + 1) ((pos + 16 * n + 16) &&& mask) fuel)
  go 0 (h &&& mask) (mask + 1)

/-- `FieldOk t field`, as a check. -/
def fieldOkB (t field : Nat) : Bool := decide (t = 2) || (if t = 5 then decide (field < 30) else decide (field < 3))

/-- The fixups of one output, decoded from its bytes `f` (`n` of 12), against the chunks' `tabs` and the overlay's map `m`: the counts' addresses with their deltas, whether no count is in a row's pc, and the number of fixups that do not decode. -/
def fixFold (tabs : Array (Array (Nat × Nat × BitVec 64))) (f : Nat → UInt8) (m : Std.HashMap Nat (Nat × Nat)) (n : Nat) : Array (BitVec 64 × Nat) × Bool × Nat :=
  (List.range n).foldl (fun (fx, pcOk, badF) i ↦
    let p := 12 * i; let row := w4 f p; let cell := w4 f (p + 4); let field := (f (p + 8)).toNat; let t := (f (p + 9)).toNat
    let off := countOff t field; let okF := fieldOkB t field
    match (tabs[t]?).bind (·[row / 2 ^ 14]?), m[cell]? with
    | some (dp, len, _), some (_, δ) =>
      if okF && decide (row % 2 ^ 14 < len) then
        let pc := if t = 5 then 160 else 0
        (fx.push (BitVec.ofNat 64 (dp + rowSize t * (row % 2 ^ 14) + off), δ), pcOk && (decide (off + 4 ≤ pc) || decide (pc + 4 ≤ off)), badF)
      else (fx, pcOk, badF + 1)
    | _, _ => (fx, pcOk, badF + 1)) ((#[] : Array (BitVec 64 × Nat)), true, 0)

/-- Output `j`'s chunks of rows, by table: the rows' address, their number and the `Vec`'s words. -/
def tabsOf (s : Stop) (j : Nat) : Array (Array (Nat × Nat × BitVec 64)) :=
  (Tbl.all.map fun tb ↦ ((chunksOfOut s tb j).map fun c ↦ (c.src.toNat, c.cl, c.ent)).toArray).toArray

/-- Output `j`'s fixups' number and its overlay's mask. -/
def segN (s : Stop) (j : Nat) : Nat := wordVal s (out s j + 328#64) 8
def segMask (s : Stop) (j : Nat) : Nat := wordVal s (out s j + 416#64) 8

def segWords (s : Stop) (j : Nat) : List Blk := [(out s j + 320#64, 16), (out s j + 408#64, 32)] ++ Tbl.all.map fun tb ↦ (cpA s tb j, 16)

/-- The bytes that output `j`'s decoding reads. -/
def segReads (s : Stop) (j : Nat) : List Blk :=
  let o := out s j; let fp := wb s (o + 320#64); let n := segN s j; let ctrl := wb s (o + 408#64); let mask := segMask s j
  segWords s j ++ [(fp, 12 * n)] ++ (if 0 < mask then [(ctrl, mask + 16), (ctrl - BitVec.ofNat 64 (48 * (mask + 1)), 48 * (mask + 1))] else []) ++
    (tabsOf s j).toList.flatMap fun a ↦ a.toList.map fun x ↦ (x.2.2, 16)

def segSizeOk (s : Stop) (j : Nat) : Bool := decide (segN s j < 2 ^ 28 ∧ segMask s j < 2 ^ 28)

def segBytes (s : Stop) (j : Nat) : Option (Nat → UInt8) := if segN s j = 0 then some (fun _ ↦ 0) else getB s (wb s (out s j + 320#64)) (12 * segN s j)

def segTab (s : Stop) (j : Nat) : Option ((Nat → UInt8) × (Nat → UInt8)) :=
  let ctrl := wb s (out s j + 408#64); let mask := segMask s j
  if mask = 0 then some ((fun _ ↦ 0), (fun _ ↦ 0)) else (getB s ctrl (mask + 16)).bind fun c ↦ (getB s (ctrl - BitVec.ofNat 64 (48 * (mask + 1))) (48 * (mask + 1))).map (c, ·)

def segMi (s : Stop) (j : Nat) (c b : Nat → UInt8) : Std.HashMap Nat (Nat × Nat) × Bool :=
  if segMask s j = 0 then (∅, true) else overlayOf c b (segMask s j)

/-- The fixups of output `j`, decoded from the bytes `f`, the overlay `c`, `b`. -/
def segFix (s : Stop) (j : Nat) (f c b : Nat → UInt8) : Array (BitVec 64 × Nat) × Bool × Nat := fixFold (tabsOf s j) f (segMi s j c b).1 (segN s j)

def segFull (s : Stop) (j : Nat) (f c b : Nat → UInt8) : SegB :=
  let o := out s j; let fp := wb s (o + 320#64); let n := segN s j; let mask := segMask s j; let items := wordVal s (o + 432#64) 8
  let mi := segMi s j c b
  let bad := [("the words", !(segWords s j).all fun r ↦ mappedAtB s r.1 r.2), ("fpLow", !decide (fp.toNat + 12 * n < 2 ^ 64)), ("Rep.full: a key is in two buckets", !mi.2),
    ("Rep.reach", !mi.1.toList.all fun kv ↦ reachB c b mask kv.1), ("Rep.items", decide (items = 0) && !mi.1.isEmpty)].filterMap fun p ↦ if p.2 then some p.1 else none
  let r := segFix s j f c b
  ⟨bad ++ (if r.2.2 = 0 then [] else [s!"{r.2.2} of {n} fixups (the row's chunk and length, the field, the table, or the cell in the overlay)"]), r.1, r.2.1, segReads s j⟩

def segOf (s : Stop) (j : Nat) : SegB :=
  if !segSizeOk s j then ⟨["the fixups' or the overlay's size"], #[], false, segReads s j⟩ else
  match segBytes s j, segTab s j with
  | none, _ => ⟨["the fixups' bytes"], #[], false, segReads s j⟩
  | _, none => ⟨["the overlay's bytes"], #[], false, segReads s j⟩
  | some f, some (c, b) => segFull s j f c b

def segs (s : Stop) : List SegB := (List.range (L s)).map (segOf s)

section
variable [Kraken.Labels]

/-! ## The pool, the thread and the image -/

def stkR (s : Stop) : Blk := (R s - BitVec.ofNat 64 (S + 8), S + 2456)
def it (s : Stop) : BitVec 64 := itA s
def vtR (l : Label) : Blk := (addrOf l + BitVec.ofNat 64 vtableCall, 8)

/-- The stop at the entry of `segments::run`, but for its memory: `m0`. -/
def atEntry (s : Stop) : Stop :=
  { s with threads := s.threads.map fun t ↦ if t.tid == s.tid then { t with gpr := t.gpr.map fun p ↦ if p.1 == "rsp" then (p.1, (R s + 2440#64).toNat) else p } else t }

def scrR (s : Stop) : List Blk := cellRanges s s.threadCount ++ lineRanges s

/-- `SiteG.Still`. -/
def stillB (Rc : Rec) (s : Stop) (l : List Blk) : Bool :=
  let l := l.filter fun r ↦ decide (0 < r.2)
  l.all (fun r ↦ mappedAtB s r.1 r.2 && offOwnB Rc s r) &&
    sepB l (runtimeGotRanges ++ scrR s ++ [stkR s, (it s, 1)] ++ if 2 ≤ s.threadCount then poolRanges s ++ lateRanges Rc s else [])

/-- `FinG.Firm`. -/
def firmB (Rc : Rec) (s : Stop) (l : List Blk) : Bool := stillB Rc s l && sepB l ((sv s, 24) :: (h0 s).block 200)

/-- The regions of `PoolBytes`. -/
def poolBytesR (Rc : Rec) (s : Stop) : List Blk := poolRanges s ++ dispatchRanges s ++ [panicRange] ++ workerRanges Rc s

def s0R (s : Stop) : Blk := (R s + 2440#64 - BitVec.ofNat 64 S0, S0 + 8)

def rs0 (s : Stop) (bs : List Blk) : List Blk := (sv s, 24) :: (it s, 1) :: (rows s, 192) :: ((h0 s).block 200 ++ sfBlks s ++ bs)

/-- **`EntryOk`** at `m0`, for the blocks `rs` and the vtables' `call` slots `vts`. -/
def entryParts (Rc : Rec) (s : Stop) (rs vts : List Blk) : Parts :=
  let e := atEntry s
  [("entry.rt", fun _ ↦ rtPreB Rc e S0), ("entry.ready", fun _ ↦ poolReadyB Rc s), ("entry.shared", fun _ ↦ sharedApartB Rc e S0 rs []), ("entry.scr", fun _ ↦ sepB (s.scratches.regions s.threadCount) [s0R s]),
    ("entry.given", fun _ ↦ sepB rs (s0R s :: runtimeGotRanges)), ("entry.ro", fun _ ↦ decide (s.threadCount < 2) || sepB threadRoRanges rs),
    ("entry.vt", fun _ ↦ vts.all (fun r ↦ mappedAtB s r.1 r.2 && offOwnB Rc s r) && sepB vts (s0R s :: s.scratches.regions s.threadCount ++ rs))]

/-! ## `FinPre` -/

/-- The model's stacks, a choice of the row: `Sr = Sm = Sa = Sw = libStackW2` (the library's), `Sap = S - 232`, `Sd = Sap - drainFrame`. -/
def sLib : Nat := libStackW2
def sAp : Nat := S - 232
def sD : Nat := sAp - drainFrame

/-- `FinStack`'s `sr`, `sm`, `sa`, `sap`, `sw`, `sd` at the row's choice of `Sr`, `Sm`, `Sa`, `Sap`, `Sw`, `Sd` (the ghosts `F.Sr` to `F.Sd`); and `CtxStack.sd`. -/
def boundParts : Parts :=
  [("sr, sm, sa: Sr = Sm = Sa = libStackW2 ≤ S", fun _ ↦ decide (sLib ≤ S)), ("sap: Sap + 232 ≤ S, Sap = S - 232", fun _ ↦ decide (sAp + 232 ≤ S)), ("sw: Sw = libStackW2 ≤ Sap", fun _ ↦ decide (sLib ≤ sAp)),
    ("sd: Sd + drainFrame ≤ Sap, Sd = Sap - drainFrame", fun _ ↦ decide (sD + drainFrame ≤ sAp)), ("CtxStack.sd: Sd + drainFrame + 232 ≤ S", fun _ ↦ decide (sD + drainFrame + 232 ≤ S))]

/-- `low`: the stack below the frame is `m0`'s scratch (`S0` bytes below its RSP, `R + 2440`). -/
def lowPart (s : Stop) : Parts := [("low", fun _ ↦ decide (stkR s = s0R s))]

def stackParts (s : Stop) : Parts :=
  [("fits: the data regions do not overlap", fun _ ↦ fits s.dataRegions)] ++ boundParts ++ lowPart s ++
  [("frame", fun _ ↦ decide (S + 8 ≤ (R s).toNat ∧ (R s).toNat + 2448 ≤ 2 ^ 64)), ("align", fun _ ↦ decide ((R s).toNat % 16 = 0)), ("L55", fun _ ↦ decide (L s < 2 ^ 55)), ("noLive", fun _ ↦ sepB [stkR s] (liveL s)),
    ("wL, wBase, wSv, wRows", fun _ ↦ [16, 24, 272, 992].all fun o ↦ mappedAtB s (fw s o) 8), ("wEnd", fun _ ↦ wordAtB s (fw s 104) 8 (out s (L s)).toNat), ("wMask", fun _ ↦ wordAtB s (fw s 984) 8 (2 ^ 55 - 2))]

def pubParts (Rc : Rec) (s : Stop) : Parts :=
  let i : Blk := (it s, 1); let cell := s.workerIdCell
  [("pub.topo, cellW, w0", fun _ ↦ topologyAtB s && wordAtB s cell 8 0 && decide (0 < s.threadCount)), ("pub.inTask", fun _ ↦ wordAtB s (it s) 1 0), ("pub: the statics do not wrap", fun _ ↦ staticsR.all fun r ↦ noWrapB r.1 r.2),
    ("pub.itStatics, itCell, itGot", fun _ ↦ sepB [i] ((cell, 8) :: staticsR ++ runtimeGotRanges)), ("pub.itOwn", fun _ ↦ offOwnB Rc s i)]

def itParts (Rc : Rec) (s : Stop) : Parts := [("itM, itOff", fun _ ↦ mappedAtB s (it s) 1 && offOwnB Rc s (it s, 1) && sepB [(it s, 1)] (runtimeGotRanges ++ scrR s))]

def poolParts (Rc : Rec) (s : Stop) : Parts :=
  let cs := chunks s
  entryParts Rc s (rs0 s (Bs s cs)) (Tbl.all.map vtSlot) ++ pubParts Rc s ++ itParts Rc s ++ [("roPass", fun _ ↦ decide (s.threadCount < 2) || sepB threadRoRanges (passCov s cs))]

def stepsParts (Rc : Rec) (s : Stop) : Parts :=
  let cov := passCov s (chunks s); let blk := (h0 s).block 200; let lns := (List.range (L s)).map (ln s); let h := h0 s
  [("hdr", fun _ ↦ mappedAtB s (sv s) 24 && decide (len0 s ≤ h.cap.toNat)), ("cap63, blen", fun _ ↦ decide (200 * h.cap.toNat < 2 ^ 63 ∧ 200 * len0 s ≤ 200 * h.cap.toNat)), ("bytes", fun _ ↦ decide (len0 s = 0) || mappedAtB s h.ptr (200 * len0 s)),
    ("blk", fun _ ↦ blk.all fun b ↦ (liveL s).contains b && !(lineRanges s).contains b), ("svNw, outNw", fun _ ↦ noWrapB (sv s) 24 && decide ((base s).toNat + 584 * L s < 2 ^ 64)),
    ("outLn, outNl", fun _ ↦ mappedAtB s (base s) (584 * L s)), ("lnNw", fun _ ↦ lns.all fun r ↦ noWrapB r.1 r.2), ("lanes: Firm", fun _ ↦ firmB Rc s lns), ("lanes: no pass writes them", fun _ ↦ sepB lns cov),
    ("svOff", fun _ ↦ stillB Rc s [(sv s, 24)] && sepB [(sv s, 24)] (cov ++ blk)), ("stepsOff", fun _ ↦ stillB Rc s blk && sepB blk cov)]

/-- The rows of table `tb` in the outputs' chunks: `(A.Q …).rowsBefore L 0`, as the text has it. -/
def rowsSum (s : Stop) (tb : Tbl) : Nat := ((List.range (L s)).map fun j ↦ ((List.range (nc s tb j)).map fun c ↦ wordVal s (vec s tb j c + 16#64) 8).sum).sum

def rowsParts (s : Stop) : Parts :=
  let cs := chunks s; let all := Tbl.all.all
  [("sfNw, vec, clen, len", fun _ ↦ noWrapB (rows s) 192 && mappedAtB s (rows s) 192), ("c0cap, cap63, c0le", fun _ ↦ all fun tb ↦ decide (c0 s tb ≤ (hc0 s tb).cap.toNat ∧ 24 * (hc0 s tb).cap.toNat < 2 ^ 63 ∧ c0 s tb ≤ chunksOf (st s tb))),
    ("ptrs", fun _ ↦ all fun tb ↦ (List.range (c0 s tb)).all fun c ↦ mappedAtB s (centry (hc0 s tb).ptr c + 8#64) 8), ("op, ol, cp, nc", fun _ ↦ mappedAtB s (base s) (584 * L s)),
    ("cl, srcW", fun _ ↦ cs.all fun c ↦ mappedAtB s c.ent 16), ("tasks", fun _ ↦ all fun tb ↦ decide (32 * ((List.range (L s)).map (nc s tb)).sum < 2 ^ 62)),
    ("rowsLt", fun _ ↦ all fun tb ↦ decide (st s tb + rowsSum s tb < 2 ^ 62))]

def blksParts (s : Stop) : Parts :=
  let cs := chunks s; let bs := Bs s cs; let sf := sfBlks s; let live := setOf (liveL s); let a := s.liveArr; let all := Tbl.all.all
  let held := fun (l : List Blk) ↦ l.all fun r ↦ (holderOf a r).isSome
  [("live", fun _ ↦ (sf ++ bs).all fun b ↦ live.contains (keyOf b)), ("steps, lines", fun _ ↦ let x := setOf ((h0 s).block 200 ++ lineRanges s); (sf ++ bs).all fun b ↦ !x.contains (keyOf b)),
    ("sfApart", fun _ ↦ all fun tb ↦ all fun t ↦ decide (tb = t) || (sfBlk s tb).all fun b ↦ !(sfBlk s t).contains b),
    ("chunkNe, chunkInj", fun _ ↦ all fun tb ↦ let l := (List.range (c0 s tb)).map (cp0 s tb); decide l.Nodup && l.all fun p ↦ decide ((p, tb.cb) ≠ ((hc0 s tb).ptr, 24 * (hc0 s tb).cap.toNat))),
    ("bsOther", fun _ ↦ let x := setOf sf; bs.all fun b ↦ !x.contains (keyOf b)), ("rsNw", fun _ ↦ all fun tb ↦ (List.range (L s)).all fun j ↦ noWrapB (cpA s tb j) 16),
    ("vecNw", fun _ ↦ all fun tb ↦ (List.range (L s)).all fun j ↦ noWrapB (wb s (cpA s tb j)) (24 * nc s tb j + 8)), ("rsB", fun _ ↦ held ((List.range (L s)).flatMap fun j ↦ Tbl.all.map fun tb ↦ (cpA s tb j, 16))),
    ("vecB", fun _ ↦ held (cs.map fun c ↦ (c.ent, 16))), ("srcB", fun _ ↦ held (cs.map Chunk.rowsR)), ("offsB", fun _ ↦ held (cs.map fun c ↦ (seg s c.j, 4 * ol s c.j)))]

/-- The words that `RowSet::append` reads: a name and the regions. -/
def readsOf (s : Stop) : List (String × List Blk) :=
  [("the RowSet", [(rows s, 192)]), ("its chunks' pointers", Tbl.all.flatMap fun tb ↦ (List.range (c0 s tb)).map fun c ↦ (centry (hc0 s tb).ptr c + 8#64, 8)), ("the vtables' slots", Tbl.all.map vtSlot), ("the tls_index", [tlsR]),
    ("the statics", staticsR), ("WORKER_ID", [(s.workerIdCell, 8)]), ("the chunks' Vecs", (chunks s).map fun c ↦ (c.ent, 16)), ("the outputs", [(base s, 584 * L s)])]

def bytesParts (Rc : Rec) (s : Stop) : Parts :=
  let cs := chunks s; let cov := passCov s cs; let cell : Blk := (s.workerIdCell, 8); let vts := Tbl.all.map vtSlot
  (readsOf s).flatMap (fun x ↦ [(s!"reads, {x.1}: Firm", fun _ ↦ firmB Rc s x.2), (s!"reads, {x.1}: no pass writes them", fun _ ↦ sepB x.2 cov)]) ++
  [("srcs", fun _ ↦ firmB Rc s (cs.flatMap fun c ↦ [c.rowsR, (seg s c.j, 4 * ol s c.j)])), ("pcKeep: no count is in a pc", fun _ ↦ (segs s).all (·.pcOk)), ("pcKeep: the chunks are apart", fun _ ↦ sepSelfB (cs.map Chunk.rowsR)),
    ("pcKeep: the counts are in no row", fun _ ↦ sepB (cs.map Chunk.rowsR) (cntR s)), ("noLive", fun _ ↦ sepB ([(rows s, 192), (it s, 1), cell, tlsR] ++ vts ++ staticsR) (liveL s)), ("hdrApart", fun _ ↦ sepB [(rows s, 192)] ([cell, tlsR] ++ vts ++ staticsR)),
    ("vt, vtNw", fun _ ↦ Tbl.all.all fun tb ↦ wordAtB s (vtSlot tb).1 8 (Kraken.label! tb.kind.trampoline).toBitVec.toNat && noWrapB tb.vt (vtableCall + 8)), ("xtlsNw, xtlsOff", fun _ ↦ noWrapB tlsR.1 16 && wordAtB s (tlsR.1 + 8#64) 8 0)]

/-! ## `FixPre` -/

def jtR : Blk := (addrOf fixupsJT, 24)
def fixReads (s : Stop) (g : List SegB) : List Blk := (base s, 584 * L s) :: jtR :: g.flatMap (·.reads)

def segsParts (s : Stop) : Parts := ((segs s).zipIdx.map fun (g, k) ↦ g.bad.map fun b ↦ (s!"output {k}: {b}", fun _ ↦ false)).flatten

/-- `JTEntryAt d i`. -/
def jtB (s : Stop) (i : Nat) : Bool :=
  let a := addrOf fixupsJT + BitVec.ofNat 64 (4 * i); mappedAtB s a 4 && decide ((BitVec.ofNat 32 (wordVal s a 4)).signExtend 64 + addrOf fixupsJT = addrOf (fixupsArm i))

/-- A pass's vtable: the trampoline in its `call` slot, and the slot off what the passes write. -/
def vtParts (Rc : Rec) (s : Stop) (v t : Label) (cov : List Blk) : Parts :=
  [("vt", fun _ ↦ wordAtB s (vtR v).1 8 (Kraken.label! t).toBitVec.toNat), ("vtNw", fun _ ↦ noWrapB (addrOf v) (vtableCall + 8)), ("vtOff", fun _ ↦ stillB Rc s [vtR v] && sepB [vtR v] (s0R s :: cov))]

def fixKeys : List (String × (Rec → Stop → Parts)) := [
  ("wIt", fun _ s ↦ [("the frame's word at 64", fun _ ↦ wordAtB s (fw s 64) 8 (it s).toNat)]),
  ("outLow", fun _ s ↦ [("outLow", fun _ ↦ decide ((base s).toNat + 584 * L s < 2 ^ 64))]),
  ("segs", fun _ s ↦ segsParts s),
  ("jtNw", fun _ _ ↦ [("jtNw", fun _ ↦ noWrapB jtR.1 24)]),
  ("jt", fun _ s ↦ [("jt", fun _ ↦ (List.range 6).all (jtB s))]),
  ("apart", fun _ s ↦ [("the outputs' chunks are apart", fun _ ↦ sepSelfB ((chunks s).map Chunk.rowsR))]),
  ("reads", fun _ s ↦ [("the reads are off the chunks", fun _ ↦ sepB (fixReads s (segs s)) ((chunks s).map Chunk.rowsR))]),
  ("still", fun Rc s ↦ [("the reads are Still", fun _ ↦ stillB Rc s (fixReads s (segs s))), ("the chunks are Still", fun _ ↦ stillB Rc s ((chunks s).map Chunk.rowsR))]),
  ("low", fun _ s ↦ [("low", fun _ ↦ ((chunks s).map Chunk.rowsR ++ (segs s).flatMap (·.reads)).all fun r ↦ decide (r.1.toNat + r.2 < 2 ^ 64))]),
  ("pool", fun Rc s ↦ [("pool", fun _ ↦ decide (s.threadCount < 2) || sepB (fixReads s (segs s) ++ (chunks s).map Chunk.rowsR) (poolBytesR Rc s))]),
  ("vt", fun Rc s ↦ (vtParts Rc s Pool.FinishCall.Fix.fixVt finishFixupsTrampoline (passCov s (chunks s))).take 1),
  ("vtNw", fun Rc s ↦ ((vtParts Rc s Pool.FinishCall.Fix.fixVt finishFixupsTrampoline (passCov s (chunks s))).drop 1).take 1),
  ("vtOff", fun Rc s ↦ (vtParts Rc s Pool.FinishCall.Fix.fixVt finishFixupsTrampoline (passCov s (chunks s))).drop 2) ]

def finPreKeys : List (String × (Rec → Stop → Parts)) := [
  ("stack", fun _ s ↦ stackParts s), ("pool", poolParts), ("steps", stepsParts), ("rows", fun _ s ↦ rowsParts s), ("blks", fun _ s ↦ blksParts s), ("bytes", bytesParts) ]

/-- C6.03's own premises: the counts of one output are pairwise apart, and no sum wraps around. -/
def fixSums : List (String × (Rec → Stop → Parts)) := [
  ("forall", fun _ s ↦ (segs s).zipIdx.map fun (g, k) ↦ (s!"output {k}'s {g.fx.size} counts are pairwise apart", fun _ ↦ g.bad.isEmpty && sepSelfB (g.fx.toList.map fun x ↦ (x.1, 4)))),
  ("forall#2", fun _ s ↦ (segs s).zipIdx.map fun (g, k) ↦ (s!"output {k}'s sums", fun _ ↦ g.bad.isEmpty && g.fx.all fun x ↦ decide (wordVal s x.1 4 + x.2 < 2 ^ 32))) ]

/-! ## The count pass: `PassCtx`, `CntIn` -/

def cntVtParts (Rc : Rec) (s : Stop) : Parts := vtParts Rc s Pool.FinishCall.Cnt.cntVt finishCountsTrampoline (cntR s)

def passCtxKeys : List (String × (Rec → Stop → Parts)) := [
  ("stack", fun _ s ↦ ((stackParts s).filter fun p ↦ ["frame", "align", "CtxStack.sd: Sd + drainFrame + 232 ≤ S", "low"].contains p.1)),
  ("rtp", fun Rc s ↦ [("rtp", fun _ ↦ rtPreB Rc (atEntry s) S0)]),
  ("scr", fun Rc s ↦ [("scr", fun _ ↦ tlsScratchB Rc s && sepB (s.scratches.regions s.threadCount) [s0R s])]),
  ("ex", fun Rc s ↦ if s.threadCount < 2 then [] else entryParts Rc s [] [vtR Pool.FinishCall.Cnt.cntVt]),
  ("topo", fun _ s ↦ [("topo", fun _ ↦ topologyAtB s)]),
  ("cellW", fun _ s ↦ [("cellW", fun _ ↦ wordAtB s s.workerIdCell 8 0)]),
  ("topoNw", fun _ _ ↦ [("topoNw", fun _ ↦ noWrapB (addrOf topologyLabel) topoBytes)]),
  ("poolNw", fun _ _ ↦ [("poolNw", fun _ ↦ noWrapB (addrOf poolLabel) poolStaticBytes)]),
  ("panicNw", fun _ _ ↦ [("panicNw", fun _ ↦ noWrapB (addrOf globalPanicCountLabel) 8)]),
  ("tlt", fun _ s ↦ [("tlt", fun _ ↦ decide (s.threadCount < 2 ^ 64))]),
  ("itM", fun _ s ↦ [("itM", fun _ ↦ mappedAtB s (it s) 1)]),
  ("itOff", fun Rc s ↦ itParts Rc s),
  ("itStk", fun _ s ↦ [("itStk", fun _ ↦ sepB [(it s, 1)] [stkR s])]),
  ("stat", fun Rc s ↦ [("stat", fun _ ↦ stillB Rc s ((s.workerIdCell, 8) :: staticsR))]),
  ("ro", fun Rc s ↦ [("ro", fun _ ↦ decide (s.threadCount < 2) || stillB Rc s threadRoRanges)]) ]

def cntInKeys : List (String × (Rec → Stop → Parts)) := [
  ("wL", fun _ s ↦ [("wL", fun _ ↦ mappedAtB s (fw s 16) 8)]),
  ("wBase", fun _ s ↦ [("wBase", fun _ ↦ mappedAtB s (fw s 24) 8)]),
  ("wEnd", fun _ s ↦ [("wEnd", fun _ ↦ wordAtB s (fw s 104) 8 (out s (L s)).toNat)]),
  ("wIt", fun _ s ↦ [("wIt", fun _ ↦ wordAtB s (fw s 64) 8 (it s).toNat)]),
  ("wRs", fun _ s ↦ [("wRs", fun _ ↦ mappedAtB s (fw s 120) 8)]),
  ("rsTot", fun _ s ↦ [("rsTot", fun _ ↦ mappedAtB s (rs s + 32#64) 8)]),
  ("rsP", fun _ s ↦ [("rsP", fun _ ↦ mappedAtB s (rs s + 40#64) 8)]),
  ("rsNw", fun _ s ↦ [("rsNw", fun _ ↦ noWrapB (rs s + 32#64) 16)]),
  ("rsStill", fun Rc s ↦ [("rsStill", fun _ ↦ stillB Rc s [(rs s + 32#64, 16)])]),
  ("out", fun Rc s ↦ [("out", fun _ ↦ stillB Rc s [(base s, 584 * L s)])]),
  ("outNw", fun _ s ↦ [("outNw", fun _ ↦ decide ((base s).toNat + 584 * L s < 2 ^ 64))]),
  ("segW", fun _ s ↦ [("segW", fun _ ↦ (List.range (L s)).all fun j ↦ mappedAtB s (out s j + 32#64) 8)]),
  ("apart", fun _ s ↦ [("the counts are apart", fun _ ↦ sepSelfB (cntR s)), ("WORKER_ID", fun _ ↦ sepB [(s.workerIdCell, 8)] (cntR s))]),
  ("totNw", fun _ s ↦ [("totNw", fun _ ↦ decide ((tot s).toNat + 4 * P s < 2 ^ 64))]),
  ("cntNw", fun _ s ↦ [("cntNw", fun _ ↦ (cntR s).all fun r ↦ noWrapB r.1 r.2)]),
  ("cntPool", fun Rc s ↦ [("cntPool", fun _ ↦ decide (s.threadCount < 2) || sepB (cntR s) (poolBytesR Rc s))]),
  ("vt", fun Rc s ↦ (cntVtParts Rc s).take 1),
  ("vtNw", fun Rc s ↦ ((cntVtParts Rc s).drop 1).take 1),
  ("vtOff", fun Rc s ↦ (cntVtParts Rc s).drop 2),
  ("cnt", fun Rc s ↦ [("the counts are Still", fun _ ↦ stillB Rc s (cntR s)), ("off the statics and WORKER_ID", fun _ ↦ sepB (cntR s) ((s.workerIdCell, 8) :: staticsR)),
    ("off what the threads' code reads", fun _ ↦ decide (s.threadCount < 2) || sepB threadRoRanges (cntR s))]) ]

/-- C6.04's bound: each pc's total with every output's count is below `2 ^ 32`. -/
def beforeB (s : Stop) : Bool :=
  match (cntR s).mapM (fun r ↦ getB s r.1 r.2) with
  | some fs => allBelow (fun pc ↦ decide (fs.foldl (fun a f ↦ a + w4 f (4 * pc)) 0 < 2 ^ 32)) (P s)
  | none => decide (P s = 0)

def cntSums : List (String × (Rec → Stop → Parts)) := [("forall", fun _ s ↦ [("a pc's total passes 2 ^ 32", fun _ ↦ beforeB s)])]

/-! ## The premises -/

/-- A premise by its parts at one stop of `segments::run`'s own code. -/
def finP (id key : String) (f : Rec → Stop → Parts) (ghosts : String := "") : Premise :=
  { name := key, stops := [id], proved := false, check := fun c ↦ c.at id fun s0 ↦ c.onHost fun _ ↦
      let s := s0.quiet
      if !sane s then (.fails "a count passes the bound", ghosts) else
      let bad := (f c.rcd s).filterMap fun p ↦ if p.2 () then none else some p.1
      (verdictOf bad.isEmpty (", ".intercalate (bad.take 12)), s!"R = {(R s).toNat}, L = {L s}, P = {P s}, T = {s.threadCount}, {(chunks s).length} chunks of rows, {((List.range (L s)).map fun j ↦ wordVal s (out s j + 328#64) 8).sum} fixups; {ghosts}") }

end

def finGhosts : String := "F: the frame's words (FinState.lean); σ: Stop.σP, the other threads' stacks the runtime's; S = 16384 + walkFrame"

def free (k why : String) : Premise := .notChecked k s!"free: {why}"

/-- The keys whose check has a lemma (). -/
def provedKeys : List String := ["FinPre.stack", "FinPre.rows", "FinPre.blks"]

def keysP (id pre : String) (ks : ∀ [Kraken.Labels], List (String × (Rec → Stop → Parts))) (names : List String) (ghosts : String) : List Premise :=
  names.map fun k ↦ { name := pre ++ k, stops := [id], proved := provedKeys.contains (pre ++ k), check := fun c ↦ c.at id fun _ ↦ c.onHost fun h ↦ letI : Host := h
    match (ks.lookup k) with
    | some f => (finP id (pre ++ k) f ghosts).check c
    | none => (.fails "no such clause", "") }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
