module

public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverAsm.Contract.Layout.Build

/-!
# The build's arguments at a stop

At directive 118 of `prove_execution` the arguments of the witness build are in memory: the execution at the word `192(%rsp)`, the program at R12, the steps' blocks at RBX, the layout at `2432(%rsp)`.
`buildArgsOf` is these arguments as `BuildPre` takes them (`BuildArgs`): its memory image, trace and instructions are read off the stop, so that the check of `BuildArgs.At` asks only for the shape of
the memory (mapped, no wrap, the `Vec`s' words), not for a comparison of each cell. **No check builds it**: a check reads the stop's words, and the lemmas (`BuildArgsOf.lean`) say what it means for `buildArgsOf`.
Only the layout is decoded into a value (`layoutOf`), as its coordinates are nested.

Checks: `execAtB`, `progAtB`, `blocksAtB`, `layoutAtB`; on the values, `countsBelowB`, `bytecodeBelowB`, `rowsFitB`, `shiftsFitB`, `tableVarsB`, `carveOkB`, `windowFitsB`, `lanesNoneB`.
The regions that the build reads, frees and leaves: `buildReadsOf`, `takenOf`, `traceBlocksOf`, `layoutBlocksOf`, `gPowBlocksOf`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Contract.Layout (BuildArgs boolByte derefModeByte ShiftsFit)
open ProverAsm.Model.Layout (Coord Block LayoutRs)

@[expose] public section

/-! ## Words -/

/-- The word of `n` bytes at `a` in the regions `rs`: `wordVal`, with the regions taken once. -/
def wordIn (rs : List Region) (a : BitVec 64) (n : Nat) : Nat :=
  ((List.range n).map fun i ↦ ((byteAt rs (a + BitVec.ofNat 64 i).toNat).getD 0).toNat * 256 ^ i).sum

/-- The `usize` at `a`. -/
def usizeOf (s : Stop) (a : BitVec 64) : Nat := wordVal s a 8

def kOf (s : Stop) (a : BitVec 64) : K := K.ofLane (UInt64.ofNat (wordVal s a 8))

def eAt (s : Stop) (a : BitVec 64) : E := ⟨kOf s a, kOf s (off a 8), kOf s (off a 16)⟩

/-! ## Where the arguments are (`proveBuildLoc`) -/

def Stop.execPtr (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (s.reg .rsp + BitVec.ofNat 64 192) 8)
def Stop.layoutPtr (s : Stop) : BitVec 64 := s.reg .rsp + BitVec.ofNat 64 2432

/-! ## The execution -/

def pagesOf (s : Stop) (e : BitVec 64) (p : Nat) : BitVec 64 := BitVec.ofNat 64 (usizeOf s (off (vecPtr s e) (8 * p)))

def cellOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Columns.Cell := ⟨eAt s a, wordVal s (off a 24) 4⟩

/-- The page of `n` cells at `q`. -/
def pageOf (s : Stop) (q : BitVec 64) (n : Nat) : Array ProverAsm.Model.Witness.Columns.Cell := Array.ofFn (n := n) fun i ↦ cellOf s (off q (32 * i))

/-- `cpu::Memory` at `e`. -/
def memOf (s : Stop) (e : BitVec 64) : ProverAsm.Model.Witness.Columns.Memory where
  pages := Array.ofFn (n := usizeOf s (off e 16)) fun p ↦ pageOf s (pagesOf s e p) (2 ^ 16)
  len := usizeOf s (off e 24)

/-- The address of row `i` of the `Rows<T>` at `a`, `size` bytes a row. -/
def rowPtr (s : Stop) (a : BitVec 64) (size i : Nat) : BitVec 64 :=
  off (vecPtr s (off (vecPtr s a) (24 * (i / 2 ^ 14)))) (size * (i % 2 ^ 14))

/-- The rows at `a`. -/
def rowsOf {α : Type} (s : Stop) (size : Nat) (row : BitVec 64 → α) (a : BitVec 64) : Array α :=
  Array.ofFn (n := usizeOf s (off a 24)) fun i ↦ row (rowPtr s a size i)

def u32Of (s : Stop) (a : BitVec 64) : Nat := wordVal s a 4

def xrowOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Tables.Xrow :=
  ⟨u32Of s a, u32Of s (off a 4), u32Of s (off a 8), u32Of s (off a 12), u32Of s (off a 16), u32Of s (off a 20)⟩

def srowOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Tables.Srow :=
  ⟨u32Of s a, u32Of s (off a 4), u32Of s (off a 8), u32Of s (off a 12)⟩

def drowOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Tables.Drow :=
  ⟨u32Of s a, u32Of s (off a 4), u32Of s (off a 8), u32Of s (off a 12), u32Of s (off a 16), u32Of s (off a 20)⟩

def jrowOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Tables.Jrow :=
  ⟨u32Of s a, u32Of s (off a 4), u32Of s (off a 8), u32Of s (off a 12), u32Of s (off a 16), u32Of s (off a 20)⟩

def krowOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Tables.Krow where
  placed := Array.ofFn (n := 4) fun j ↦ UInt64.ofNat (wordVal s (off a (8 * j)) 8)
  r := Array.ofFn (n := 30) fun j ↦ u32Of s (off a (32 + 4 * j))
  fill := UInt64.ofNat (wordVal s (off a 152) 8)
  pc := u32Of s (off a 160)
  fp := u32Of s (off a 164)
  bytecodeRead := u32Of s (off a 168)

/-- `cpu::trace::Trace` at `a`. -/
def traceOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Tables.Trace where
  xor := rowsOf s 24 (xrowOf s) a
  mul := rowsOf s 24 (xrowOf s) (off a 32)
  set := rowsOf s 16 (srowOf s) (off a 64)
  deref := rowsOf s 24 (drowOf s) (off a 96)
  jump := rowsOf s 24 (jrowOf s) (off a 128)
  keccak := rowsOf s 176 (krowOf s) (off a 160)

/-- The six tables' rows: where, and the bytes of a row. -/
def tableRowsAt (a : BitVec 64) : List (BitVec 64 × Nat) :=
  [(a, 24), (off a 32, 24), (off a 64, 16), (off a 96, 24), (off a 128, 24), (off a 160, 176)]

/-- `RowsAt size … a`: the struct, the chunks that hold rows, and their buffers. -/
def rowsB (s : Stop) (a : BitVec 64) (size : Nat) : Bool :=
  let n := usizeOf s (off a 24); let cp := vecPtr s a; let nc := usizeOf s (off a 16)
  noWrapB a 32 && mappedAtB s a 32 && vecAtB s a cp nc && decide (n ≤ nc * 2 ^ 14) &&
    allBelow (fun c ↦ let h := off cp (24 * c); let p := vecPtr s h; let len := usizeOf s (off h 16)
      noWrapB h 24 && vecAtB s h p len && decide (min (n - 2 ^ 14 * c) (2 ^ 14) ≤ len) && noWrapB p (size * len) && mappedAtB s p (size * len))
      ((n + 2 ^ 14 - 1) / 2 ^ 14)

/-- `Vec32At`, and its `4 len` bytes mapped. -/
def vec32B (s : Stop) (a : BitVec 64) : Bool :=
  let cap := usizeOf s a; let p := vecPtr s a; let n := usizeOf s (off a 16)
  mappedAtB s a 24 && decide (n ≤ cap) && decide (cap < 2 ^ 63) && decide (p ≠ 0) && decide (p.toNat % 4 = 0) && mappedAtB s p (4 * n)

/-- `CellsAt`. -/
def cellsB (s : Stop) (e : BitVec 64) : Bool :=
  let n := usizeOf s (off e 16); let b := vecPtr s e
  noWrapB e 32 && vecAtB s e b n && noWrapB b (8 * n) && mappedAtB s b (8 * n) &&
    allBelow (fun p ↦ let q := pagesOf s e p; decide (q ≠ 0) && noWrapB q (32 * 2 ^ 16) && mappedAtB s q (32 * 2 ^ 16)) n

/-- `ExecAt`: the memory image, no unconstrained read, the trace. -/
def execAtB (s : Stop) (e : BitVec 64) : Bool :=
  mappedAtB s e 296 && cellsB s e && usizeAtB s (off e 48) 0 && (tableRowsAt (off e 56)).all (fun t ↦ rowsB s t.1 t.2) && vec32B s (off e 248)

/-! ## The program -/

/-- `isa::KeccakFlags` at `a`, the default where they are no valid flags (the check of `OpAt` then fails). -/
def flagsOf (s : Stop) (a : BitVec 64) : KeccakFlags :=
  let b := fun i ↦ wordVal s (off a i) 1 == 1
  let f : KeccakFlagBits := { odd := b 0, outOdd := b 1, val := b 2, state := b 3, two := b 4, place := if b 5 then some (Fin.ofNat 8 (wordVal s (off a 6) 1 / 2)) else none }
  if h : f.valid = true then { f with valid := h } else { state := true }

/-- `isa::Op` at `a`. -/
def opOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.Witness.Tables.Op :=
  let u := fun o ↦ u32Of s (off a o)
  match wordVal s a 1 with
  | 0 => .xor (u 4) (u 8) (u 12)
  | 1 => .mul (u 4) (u 8) (u 12)
  | 2 => .set (u 4) (eAt s (off a 8))
  | 3 => .deref (u 4) (u 8) (u 12) (match wordVal s (off a 1) 1 with | 0 => .cell | 1 => .pc | _ => .fp)
  | 4 => .jump (u 4) (u 8) (u 12)
  | _ => .keccak (fun j ↦ u (8 + 4 * j.val)) (u 24) (u 28) (u 32) (u 36) (fun j ↦ u (40 + 4 * j.val)) (flagsOf s (off a 1))

/-- The bytes of `KeccakFlagsAt`. -/
def flagBytesOf (f : KeccakFlags) : List UInt8 :=
  [boolByte f.odd, boolByte f.outOdd, boolByte f.val, boolByte f.state, boolByte f.two] ++
    match f.place with
    | none => [0]
    | some c => [1, UInt8.ofNat (2 * c.val)]

/-- The variant's bytes that `OpAt` fixes, from the first on. -/
def opHead : ProverAsm.Model.Witness.Tables.Op → List UInt8
  | .xor .. => [0]
  | .mul .. => [1]
  | .set .. => [2]
  | .deref _ _ _ mode => [3, derefModeByte mode]
  | .jump .. => [4]
  | .keccak _ _ _ _ _ _ flags => 5 :: flagBytesOf flags

/-- `ProgAt`: the header, the instructions' bytes, and each instruction's first bytes. -/
def progAtB (s : Stop) (a : BitVec 64) : Bool :=
  let n := usizeOf s (off a 16); let p := vecPtr s a
  vecAtB s a p n && noWrapB p (48 * n) && mappedAtB s p (48 * n) && allBelow (fun i ↦ let q := off p (48 * i); bytesB s q (opHead (opOf s q))) n

def progOf (s : Stop) (a : BitVec 64) : Array ProverAsm.Model.Witness.Tables.Op :=
  Array.ofFn (n := usizeOf s (off a 16)) fun i ↦ opOf s (off (vecPtr s a) (48 * i))

/-! ## The steps' lanes -/

/-- `BlocksAt`. -/
def blocksAtB (s : Stop) (a : BitVec 64) : Bool :=
  let n := usizeOf s (off a 16); let p := vecPtr s a
  vecAtB s a p n && mappedAtB s p (200 * n)

def blocksOf (s : Stop) (a : BitVec 64) : Array KeccakState :=
  Array.ofFn (n := usizeOf s (off a 16)) fun x ↦ Vector.ofFn fun l : Fin 25 ↦ UInt64.ofNat (wordVal s (off (vecPtr s a) (200 * x + 8 * l)) 8)

/-! ## The layout -/

/-- The `Coord` at `a`, `fuel` sums deep at most, each of at most `2^12` terms. -/
def coordOf (s : Stop) : Nat → BitVec 64 → Option Coord
  | fuel, a =>
    let w := fun o ↦ usizeOf s (off a o)
    match usizeOf s a, fuel with
    | 0, _ => some (.const (kOf s (off a 8)))
    | 1, _ => some (.col (w 8))
    | 2, _ => some (.scaled (w 8) (kOf s (off a 16)))
    | 3, _ => some (.prod (w 8) (w 16) (kOf s (off a 24)))
    | 4, _ => some .index
    | 5, _ => some (.pub (w 8))
    | 6, fuel + 1 =>
      if w 24 ≤ 2 ^ 12 then ((List.range (w 24)).mapM fun i ↦ coordOf s fuel (off (vecPtr s (off a 8)) (32 * i))).map .sum else none
    | _, _ => none

/-- The `Vec<Block>` at `a`, of at most `2^12` blocks. -/
def lblocksOf (s : Stop) (a : BitVec 64) : Option (List Block) :=
  let n := usizeOf s (off a 16)
  if n ≤ 2 ^ 12 then
    (List.range n).mapM fun i ↦ do
      let b := off (vecPtr s a) (40 * i); let k := usizeOf s (off b 16)
      let cs ← if k ≤ 2 ^ 12 then (List.range k).mapM fun j ↦ coordOf s 4 (off (vecPtr s b) (32 * j)) else none
      pure ⟨usizeOf s (off b 24), usizeOf s (off b 32), cs⟩
  else none

def placementOf (s : Stop) (a : BitVec 64) : Option Placement :=
  if usizeOf s a = 0 then none else some ⟨usizeOf s (off a 8), usizeOf s (off a 16)⟩

/-- **The `Layout` at `a`.** Not trusted: `layoutAtB` checks it. -/
def layoutOf (s : Stop) (a : BitVec 64) : Option LayoutRs := do
  let push ← lblocksOf s a; let pull ← lblocksOf s (off a 24); let count ← lblocksOf s (off a 48)
  let n := usizeOf s (off a 88); let six := fun o ↦ Vector.ofFn fun i : Fin 6 ↦ usizeOf s (off a (o + 8 * i))
  if n ≤ 2 ^ 12 then
    pure { push, pull, count, placements := (List.range n).map fun i ↦ placementOf s (off (vecPtr s (off a 72)) (24 * i))
           shape := ⟨usizeOf s (off a 96), usizeOf s (off a 104)⟩, taus := six 112, rows := six 160 }
  else none

mutual

/-- `LCoordAt`. -/
def lcoordB (s : Stop) : BitVec 64 → Coord → Bool
  | a, .const v => usizeAtB s a 0 && bytesB s (off a 8) v.toBytes
  | a, .col i => usizeAtB s a 1 && usizeAtB s (off a 8) i
  | a, .scaled i k => usizeAtB s a 2 && usizeAtB s (off a 8) i && bytesB s (off a 16) k.toBytes
  | a, .prod i j k => usizeAtB s a 3 && usizeAtB s (off a 8) i && usizeAtB s (off a 16) j && bytesB s (off a 24) k.toBytes
  | a, .index => usizeAtB s a 4
  | a, .pub i => usizeAtB s a 5 && usizeAtB s (off a 8) i
  | a, .sum cs => usizeAtB s a 6 && vecAtB s (off a 8) (vecPtr s (off a 8)) cs.length && lcoordsB s (vecPtr s (off a 8)) cs

/-- `LCoordsAt`. -/
def lcoordsB (s : Stop) : BitVec 64 → List Coord → Bool
  | _, [] => true
  | p, c :: cs => lcoordB s p c && lcoordsB s (off p 32) cs

end

/-- `LBlocksVecAt`, the blocks from the address `p` on. -/
def lblocksFrom (s : Stop) (p : BitVec 64) : Nat → List Block → Bool
  | _, [] => true
  | i, b :: bs =>
    let a := off p (40 * i); let q := vecPtr s a
    vecAtB s a q b.coords.length && lcoordsB s q b.coords && usizeAtB s (off p (40 * i + 24)) b.kappa && usizeAtB s (off p (40 * i + 32)) b.rows &&
      lblocksFrom s p (i + 1) bs

def lblocksB (s : Stop) (a : BitVec 64) (bs : List Block) : Bool := vecAtB s a (vecPtr s a) bs.length && lblocksFrom s (vecPtr s a) 0 bs

def placementB (s : Stop) (a : BitVec 64) : Option Placement → Bool
  | none => usizeAtB s a 0
  | some p => usizeAtB s a 1 && usizeAtB s (off a 8) p.variableCount && usizeAtB s (off a 16) p.index

def placementsFrom (s : Stop) (p : BitVec 64) : Nat → List (Option Placement) → Bool
  | _, [] => true
  | i, x :: xs => placementB s (off p (24 * i)) x && placementsFrom s p (i + 1) xs

def words6B (s : Stop) (a : BitVec 64) (v : Vector Nat 6) : Bool := (List.finRange 6).all fun i ↦ usizeAtB s (off a (8 * i.val)) v[i]

/-- **`LayoutAt`.** -/
def layoutAtB (s : Stop) (a : BitVec 64) (L : LayoutRs) : Bool :=
  let p := vecPtr s (off a 72)
  lblocksB s a L.push && lblocksB s (off a 24) L.pull && lblocksB s (off a 48) L.count && vecAtB s (off a 72) p L.placements.length &&
    placementsFrom s p 0 L.placements && usizeAtB s (off a 96) L.shape.mu && usizeAtB s (off a 104) L.shape.nLanes && words6B s (off a 112) L.taus &&
    words6B s (off a 160) L.rows

/-! ## The regions -/

/-- `ownedBlock`. -/
def ownedOf (s : Stop) (a : BitVec 64) (elem : Nat) : List (BitVec 64 × Nat) :=
  let cap := usizeOf s a; if cap = 0 then [] else [(vecPtr s a, elem * cap)]

/-- `rowsBlocks`. -/
def rowsBlocksOf (s : Stop) (a : BitVec 64) (size : Nat) : List (BitVec 64 × Nat) :=
  ownedOf s a 24 ++ (List.range (usizeOf s (off a 16))).flatMap fun i ↦ ownedOf s (off (vecPtr s a) (24 * i)) size

/-- `traceBlocks`. -/
def traceBlocksOf (s : Stop) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  rowsBlocksOf s a 24 ++ rowsBlocksOf s (off a 32) 24 ++ rowsBlocksOf s (off a 64) 16 ++ rowsBlocksOf s (off a 96) 24 ++
    rowsBlocksOf s (off a 128) 24 ++ rowsBlocksOf s (off a 160) 176 ++ ownedOf s (off a 192) 4

/-- `BuildArgs.taken`: the pages, their `Vec`, the unconstrained reads' and the steps'. -/
def takenOf (s : Stop) : List (BitVec 64 × Nat) :=
  let e := s.execPtr
  (List.range (usizeOf s (off e 16))).map (fun p ↦ (pagesOf s e p, 32 * 2 ^ 16)) ++ ownedOf s e 8 ++ ownedOf s (off e 32) 4 ++ ownedOf s (s.reg .rbx) 200

/-- `buildReads`. -/
def buildReadsOf (s : Stop) : List (BitVec 64 × Nat) :=
  let r := s.reg .r12
  [(s.execPtr, 296), (s.reg .rbx, 24), (r, 24), (vecPtr s r, 48 * usizeOf s (off r 16))]

mutual

/-- `coordBlocks`. -/
def coordBlocksOf (s : Stop) : BitVec 64 → Coord → List (BitVec 64 × Nat)
  | a, .sum cs => coordsBlocksOf s (vecPtr s (off a 8)) cs ++ ownedOf s (off a 8) 32
  | _, _ => []

/-- `coordsBlocks`. -/
def coordsBlocksOf (s : Stop) : BitVec 64 → List Coord → List (BitVec 64 × Nat)
  | _, [] => []
  | p, c :: cs => coordBlocksOf s p c ++ coordsBlocksOf s (off p 32) cs

end

/-- `blocksBlocks`. -/
def blocksBlocksOf (s : Stop) : BitVec 64 → List Block → List (BitVec 64 × Nat)
  | _, [] => []
  | p, b :: bs => (coordsBlocksOf s (vecPtr s p) b.coords ++ ownedOf s p 32) ++ blocksBlocksOf s (off p 40) bs

/-- `blocksVecBlocks`. -/
def blocksVecOf (s : Stop) (v : BitVec 64) (bs : List Block) : List (BitVec 64 × Nat) := blocksBlocksOf s (vecPtr s v) bs ++ ownedOf s v 40

/-- `layoutBlocks`. -/
def layoutBlocksOf (s : Stop) (a : BitVec 64) (L : LayoutRs) : List (BitVec 64 × Nat) :=
  blocksVecOf s a L.push ++ blocksVecOf s (off a 24) L.pull ++ blocksVecOf s (off a 48) L.count ++ ownedOf s (off a 72) 24

/-- `gPowBlocks`. -/
def gPowBlocksOf [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  let a := addrOf gPowTablesLabel
  if wordVal s (a + 48#64) 4 = 0 then (List.range 2).map fun k ↦ (vecPtr s (off a (24 * k)), 8 * usizeOf s (off a (24 * k))) else []

/-! ## The arguments, and the facts of their values -/

/-- **The arguments at the stop**, the layout `L`; their inputs `I`. For the lemmas alone. -/
def buildArgsOf (s : Stop) (L : LayoutRs) (I : BitVec 64 → Prop) : BuildArgs :=
  let e := s.execPtr; let b := s.reg .rbx
  { mem := memOf s e, pages := pagesOf s e, pagesBuf := vecPtr s e, pagesCap := usizeOf s e, urBuf := vecPtr s (off e 32), urCap := usizeOf s (off e 32)
    trace := traceOf s (off e 56), bytecodeCount := Array.ofFn (n := usizeOf s (off e 264)) fun i ↦ u32Of s (off (vecPtr s (off e 248)) (4 * i))
    counts := usizeOf s (off e 272), cycles := usizeOf s (off e 280), memUsed := usizeOf s (off e 288)
    prog := progOf s (s.reg .r12), blocks := blocksOf s b, blocksBuf := vecPtr s b, blocksCap := usizeOf s b, layout := L, inputs := I }

/-- **The model's layout of the run** at a stop at directive 69: the program at RSI, the execution as at 118 (`proveLayoutOfLoc.layoutRs`). -/
def layoutRsOf (s : Stop) : LayoutRs :=
  ProverAsm.Model.Layout.layoutOf (usizeOf s (off (s.reg .rsi) 16)).log2 (usizeOf s (off s.execPtr 24)).log2 (Vector.ofFn fun t ↦ usizeOf s (off s.execPtr (80 + 32 * t.val)))

/-- `Run.span`. -/
def spanOf (s : Stop) : Nat :=
  let e := s.execPtr; max (max (usizeOf s (off e 288)) (usizeOf s (off (s.reg .r12) 16))) (usizeOf s (off e 272))

/-- `CountsBelowSpan`: every cell of a page, and a cell of no page has the count `0`. -/
def countsBelowB (s : Stop) : Bool :=
  let rs := s.dataRegions; let e := s.execPtr; let span := spanOf s
  decide (0 < span) && allBelow (fun p ↦ let q := pagesOf s e p; allBelow (fun i ↦ decide (wordIn rs (off (off q (32 * i)) 24) 4 < span)) (2 ^ 16)) (usizeOf s (off e 16))

/-- `BytecodeCountsBelow`. -/
def bytecodeBelowB (s : Stop) : Bool :=
  let rs := s.dataRegions; let e := s.execPtr; let p := vecPtr s (off e 248); let c := usizeOf s (off e 272)
  allBelow (fun i ↦ decide (wordIn rs (off p (4 * i)) 4 < c)) (usizeOf s (off e 264))

/-- `RowsFitTaus`. -/
def rowsFitB (s : Stop) (L : LayoutRs) : Bool :=
  (List.range 6).all fun t ↦ decide (usizeOf s (off (off s.execPtr (56 + 32 * t)) 24) ≤ 2 ^ L.taus.toList.getD t 0)

/-- `ShiftsFit`. -/
def shiftsFitB (L : LayoutRs) : Bool :=
  decide (L.shape.mu < 70) && decide (L.shape.nLanes * 2 ^ (L.shape.mu - 6) < 2 ^ 64) && decide (L.taus.toList.getD opKeccak 0 < 64) &&
    L.placements.all fun p ↦ p.all fun p ↦ decide (p.variableCount < 64)

/-- `TableVars`. -/
def tableVarsB (L : LayoutRs) : Bool :=
  (List.range 6).all fun t ↦ (List.range (tableWidths.getD t 0)).all fun i ↦
    (L.placements.getD (globalColumnBases.getD t 0 + i) none).all fun p ↦ decide (p.variableCount = L.taus.toList.getD t 0)

/-- `CarveOk`. -/
def carveOkB (L : LayoutRs) : Bool :=
  match ProverAsm.Model.Witness.Columns.committedLen L.shape.mu L.shape.nLanes with
  | none => false
  | some n => (ProverAsm.Model.Witness.Columns.carve n (ProverAsm.Model.Witness.Columns.placedOrder L.placements)
      (Array.replicate L.placements.length ProverAsm.Model.Witness.Columns.Win.empty) 0).isSome

/-- `BytecodeWindowFits`. -/
def windowFitsB (s : Stop) (L : LayoutRs) : Bool :=
  (L.placements.getD bytecodeFinalCounters none).all fun p ↦ decide (2 ^ p.variableCount ≤ usizeOf s (off s.execPtr 264))

/-- A placement for each column, none for the `KECCAK` input lanes; the `KECCAK` table's least height. -/
def lanesNoneB (L : LayoutRs) : Bool :=
  decide (L.placements.length = ProverAsm.Model.Layout.Verifier.nColumnsRs) && (List.range 25).all (fun c ↦ (L.placements.getD (91 + c) none).isNone) &&
    decide (keccakMinStepsLog ≤ L.taus.toList.getD opKeccak 0)

end

end ProverX64V3Clmul.Runtime.RealRun
