module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C10Kit
public import ProverAsm.Contract.Bus.Balance

/-!
# Wave 3, C8: `prove_balance`'s arguments read off a record

The ghosts of `BalanceInputs` that are data in memory at `prove_balance`'s entry are read off it: the layout `a.L`, the columns `a.cols`
and their words' addresses `a.colBufs`, the bytes `a.inputs`. Each check then asks what the statement asks of these values at the stop.

- `balLayout`: `a.L`. Each table's log-height and row count are the `kappa` and `rows` (at 24 and 32) of its first block, on the first
  side that has one (`balFirstBlock`: the sides' blocks in `busBlocks`' order, after the framework's three on push and pull); `logMemory`
  is the `kappa` of the push side's second block (the memory's seed); `logBytecode` is `log2` of the stacked bytecode's length (stack
  argument 5) less `busBits`; the bytecode the words at stack argument 4; the blocks `busBlocks` of these heights and rows, the
  placements `placementsOf` of their `columnKappas`. `balCore` is the same layout with no bytecode: `sidesOf`, `ownersOfLayout`,
  `LayoutBounded` and `LayoutBuilt` do not read it (their definitions name no `bytecode`).
- `balCols`, `balColBufs`: the `&[&[F64]]` at stack argument 2, of the length at stack argument 3.
- `balInputs`: `a.inputs`, as regions: each byte `BalanceArgs.InputsAt` reads (the blocks, their coordinates' buffers, a `Sum`'s buffer,
  the columns' slice and words, the bytecode, the owners and their buffers, the spans). So `stable` holds by this choice.
- `balanceArgsOf s a`: `a` with these ghosts; `a.ps` is the `ProverState`'s (`psOf`).

The checks: `balInputsParts` (`InputsAt`, the blocks compared with `sidesOf` by a mirror of `BlockAt`, `balBlockB`), `balBoundedParts`
(`LayoutBounded`), `balBuiltB` (`LayoutBuilt`'s second clause; its first holds by the ghost, `balLayout_built`), `balApartParts`
(`apart`), `balBlockRanges` (`balanceBlocks`, for `RegionsRo`). A `K` is its `UInt64` lane, so the words read at an address are what
`KsAt` asks there when the bytes are mapped and do not wrap.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open LeanVM.Protocol.Verifier (busBlocks placementsOf columnKappas tables busBits globalColumnBases)
open ProverAsm.Model.Bus.Balance (Coord Block tableSpans)
open ProverAsm.Contract.Bus.Balance (BalanceArgs sidesOf ownersOfLayout maxSideBlocks)

@[expose] public section

/-! ## The arguments -/

/-- `stackArg m k` at the stop: the word at `RSP + 8k`. -/
def argW (s : Stop) (k : Nat) : Nat := wordVal s (rspAt s (8 * k)) 8

/-- `stackArg m k` as an address. -/
def argP (s : Stop) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (argW s k)

/-- The three sides' blocks, push, pull and count: their addresses (RSI, RCX, R9) and counts (RDX, R8, stack argument 1). -/
def balSides (s : Stop) : List (BitVec 64 × Nat) :=
  [(s.reg .rsi, (s.reg .rdx).toNat), (s.reg .rcx, (s.reg .r8).toNat), (s.reg .r9, argW s 1)]

/-- The framework's blocks ahead of the tables' on each side (`frameworkPush`, `frameworkPull`, none). -/
def balFramework : List Nat := [3, 3, 0]

/-- Each table's blocks on each side, as `busBlocks` emits them: its pushes, its pulls, its count columns. -/
def balPerTable : List (List Nat) :=
  [tables.map (·.flushes.push.length), tables.map (·.flushes.pull.length), tables.map (·.countColumns.length)]

/-- Table `t`'s first block: the side and the block's index on it, on the first side where the table has one. -/
def balFirstBlock (t : Nat) : Option (Nat × Nat) :=
  (List.range 3).findSome? fun k ↦
    let c := balPerTable.getD k []
    if 0 < c.getD t 0 then some (k, balFramework.getD k 0 + (c.take t).sum) else none

/-- Table `t`'s log-height and row count as its first block holds them: `kappa` at 24, `rows` at 32; `0` for a table with no block. -/
def balTableAt (s : Stop) (t : Nat) : Nat × Nat :=
  match balFirstBlock t with
  | some (k, i) => let b := off ((balSides s).getD k (0, 0)).1 (40 * i); (wAt s b 24, wAt s b 32)
  | none => (0, 0)

def balHeights (s : Stop) : List Nat := (List.range tables.length).map fun t ↦ (balTableAt s t).1
def balRows (s : Stop) : List Nat := (List.range tables.length).map fun t ↦ (balTableAt s t).2

/-- The memory's log-size: the `kappa` of the push side's second block, the memory's seed. -/
def balLogMem (s : Stop) : Nat := wAt s (s.reg .rsi) (40 + 24)

/-- The bytecode's log-size in tuples: `log2` of its length (stack argument 5) less `busBits`. -/
def balLogBc (s : Stop) : Nat := Nat.log2 (argW s 5) - busBits

/-- The layout of the heights and rows read, with the bytecode `bc`. -/
def balLayoutWith (s : Stop) (bc : List K) : LeanVM.Protocol.Verifier.Layout :=
  let h := balHeights s
  let b := busBlocks h (balRows s)
  let p := placementsOf (columnKappas (balLogMem s) (balLogBc s) h)
  ⟨balLogMem s, balLogBc s, bc, b.1, b.2.1, b.2.2, p.1, p.2.1, p.2.2, h⟩

/-- **`a.L`**: the layout read, its bytecode the words at stack argument 4. -/
def balLayout (s : Stop) : LeanVM.Protocol.Verifier.Layout := balLayoutWith s (ksOf s (argP s 4) (argW s 5))

/-- `a.L` without its bytecode, which the checks of the blocks, the owners and the bounds do not read. -/
def balCore (s : Stop) : LeanVM.Protocol.Verifier.Layout := balLayoutWith s []

/-- The columns' words' addresses: the first word of each pair of the slice at stack argument 2. -/
def balColBufs (s : Stop) : List (BitVec 64) := (List.range (argW s 3)).map fun i ↦ pAt s (argP s 2) (16 * i)

/-- The columns: each the words at its address, of the length in the second word of its pair. -/
def balCols (s : Stop) : List (List K) :=
  (List.range (argW s 3)).map fun i ↦ ksOf s (pAt s (argP s 2) (16 * i)) (wAt s (argP s 2) (16 * i + 8))

/-! ## The blocks in memory -/

mutual

/-- `CoordAt d a c` at the stop. -/
def balCoordB (s : Stop) : BitVec 64 → Coord → Bool
  | a, .const v => usizeAtB s a 0 && bytesB s (off a 8) v.toBytes
  | a, .col i => usizeAtB s a 1 && usizeAtB s (off a 8) i
  | a, .scaled i k => usizeAtB s a 2 && usizeAtB s (off a 8) i && bytesB s (off a 16) k.toBytes
  | a, .prod i j k => usizeAtB s a 3 && usizeAtB s (off a 8) i && usizeAtB s (off a 16) j && bytesB s (off a 24) k.toBytes
  | a, .index => usizeAtB s a 4
  | a, .publicCol c => usizeAtB s a 5 && usizeAtB s (off a 8) c
  | a, .sum cs => usizeAtB s a 6 && vecAtB s (off a 8) (vecPtr s (off a 8)) cs.length &&
      noWrapB (vecPtr s (off a 8)) (32 * cs.length) && balCoordsB s (vecPtr s (off a 8)) cs

/-- `CoordsAt d p cs` at the stop. -/
def balCoordsB (s : Stop) : BitVec 64 → List Coord → Bool
  | _, [] => true
  | p, c :: cs => balCoordB s p c && balCoordsB s (off p 32) cs

end

/-- **`BlockAt d a b`** at the stop, the coordinates' buffer the `Vec`'s at `a`. -/
def balBlockB (s : Stop) (a : BitVec 64) (b : Block) : Bool :=
  let p := vecPtr s a
  vecAtB s a p b.coords.length && noWrapB p (32 * b.coords.length) && balCoordsB s p b.coords &&
    usizeAtB s (off a 24) b.kappa && usizeAtB s (off a 32) b.rows

/-- `BlocksAt d p bs` at the stop. -/
def balBlocksB (s : Stop) (p : BitVec 64) (bs : List Block) : Bool := bs.zipIdx.all fun (b, i) ↦ balBlockB s (off p (40 * i)) b

/-- The first block of `bs` from `p` that `balBlockB` rejects, for a failure's text. -/
def balBadBlock (s : Stop) (p : BitVec 64) (bs : List Block) : String :=
  match bs.zipIdx.find? fun (b, i) ↦ !balBlockB s (off p (40 * i)) b with
  | some (b, i) => let a := off p (40 * i)
    s!"block {i} at {a.toNat}: expected kappa {b.kappa}, rows {b.rows}, {b.coords.length} coordinates; read kappa {wAt s a 24}, rows {wAt s a 32}, {vLen s a} coordinates"
  | none => "none"

/-- `OptPairAt d a o` at the stop. -/
def balOptPairB (s : Stop) (a : BitVec 64) : Option (Nat × Nat) → Bool
  | none => usizeAtB s a 0
  | some (x, y) => usizeAtB s a 1 && usizeAtB s (off a 8) x && usizeAtB s (off a 16) y

/-- `OwnersAt d a os` at the stop, each side's buffer the `Vec`'s at `a + 24 s`. -/
def balOwnersB (s : Stop) (a : BitVec 64) (os : List (List (Option (Nat × Nat)))) : Bool :=
  os.length == 3 && (List.range 3).all fun k ↦
    let v := off a (24 * k); let o := os.getD k []
    vecAtB s v (vecPtr s v) o.length && o.zipIdx.all fun (x, b) ↦ balOptPairB s (off (vecPtr s v) (24 * b)) x

/-- `PairsAt d a ps` at the stop. -/
def balPairsB (s : Stop) (a : BitVec 64) (ps : List (Nat × Nat)) : Bool :=
  ps.zipIdx.all fun (q, i) ↦ usizeAtB s (off a (16 * i)) q.1 && usizeAtB s (off a (16 * i + 8)) q.2

/-- `ColsAt d a (balColBufs s) (balCols s)` at the stop, `a` stack argument 2: each pair's words, the address nonzero and aligned, the
words mapped and not wrapping. -/
def balColsB (s : Stop) : Bool :=
  let a := argP s 2
  noWrapB a (16 * argW s 3) && (List.range (argW s 3)).all fun i ↦
    let c := pAt s a (16 * i); let len := wAt s a (16 * i + 8)
    usizeAtB s (off a (16 * i)) c.toNat && usizeAtB s (off a (16 * i + 8)) len && decide (c ≠ 0) && decide (c.toNat % 8 = 0) &&
      noWrapB c (8 * len) && mappedAtB s c (8 * len)

/-- `KsAt d a L.bytecode` at the stop, `a` stack argument 4, the bytecode the words there. -/
def balBytecodeB (s : Stop) : Bool := noWrapB (argP s 4) (8 * argW s 5) && mappedAtB s (argP s 4) (8 * argW s 5)

/-- **`(balanceArgsOf s a).InputsAt m₀ m₀.dmem`** by its parts; `stackArg 3 = cols.length` and `stackArg 5 = bytecode.length` hold by the
ghosts. -/
def balInputsParts (s : Stop) : List (String × Bool) :=
  let L := balCore s; let sd := sidesOf L; let (ar, ac, aq) := (s.reg .rsi, s.reg .rcx, s.reg .r9)
  [(s!"push blocks at RSI ({balBadBlock s ar sd.1})", balBlocksB s ar sd.1),
   (s!"RDX {(s.reg .rdx).toNat} = push blocks {sd.1.length}", (s.reg .rdx).toNat == sd.1.length),
   (s!"pull blocks at RCX ({balBadBlock s ac sd.2.1})", balBlocksB s ac sd.2.1),
   (s!"R8 {(s.reg .r8).toNat} = pull blocks {sd.2.1.length}", (s.reg .r8).toNat == sd.2.1.length),
   (s!"count blocks at R9 ({balBadBlock s aq sd.2.2})", balBlocksB s aq sd.2.2),
   (s!"stackArg 1 {argW s 1} = count blocks {sd.2.2.length}", argW s 1 == sd.2.2.length),
   ("ColsAt at stackArg 2", balColsB s), ("KsAt of the bytecode at stackArg 4", balBytecodeB s),
   ("OwnersAt at stackArg 6", balOwnersB s (argP s 6) (ownersOfLayout L)), ("PairsAt tableSpans at stackArg 7", balPairsB s (argP s 7) tableSpans)]

/-! ## The inputs' bytes -/

mutual

/-- The buffers below the `Coord` `c` at `a`: a `Sum`'s, and those below its terms. -/
def balCoordFoot (s : Stop) : BitVec 64 → Coord → List (BitVec 64 × Nat)
  | a, .sum cs => (vecPtr s (off a 8), 32 * cs.length) :: balCoordsFoot s (vecPtr s (off a 8)) cs
  | _, .const _ => []
  | _, .col _ => []
  | _, .scaled _ _ => []
  | _, .prod _ _ _ => []
  | _, .index => []
  | _, .publicCol _ => []

/-- The buffers below the `Coord`s `cs` from `p`. -/
def balCoordsFoot (s : Stop) : BitVec 64 → List Coord → List (BitVec 64 × Nat)
  | _, [] => []
  | p, c :: cs => balCoordFoot s p c ++ balCoordsFoot s (off p 32) cs

end

/-- The bytes of the blocks `bs` from `p`: the 40 of each, its coordinates' buffer, the buffers below them. -/
def balBlocksFoot (s : Stop) (p : BitVec 64) (bs : List Block) : List (BitVec 64 × Nat) :=
  bs.zipIdx.flatMap fun (b, i) ↦ let a := off p (40 * i)
    (a, 40) :: (vecPtr s a, 32 * b.coords.length) :: balCoordsFoot s (vecPtr s a) b.coords

/-- **`a.inputs`** as regions: each byte that `InputsAt` reads; none of no size. -/
def balInputs (s : Stop) : List (BitVec 64 × Nat) :=
  let L := balCore s; let sd := sidesOf L; let o := argP s 6
  (balBlocksFoot s (s.reg .rsi) sd.1 ++ balBlocksFoot s (s.reg .rcx) sd.2.1 ++ balBlocksFoot s (s.reg .r9) sd.2.2 ++
    (argP s 2, 16 * argW s 3) :: (List.range (argW s 3)).map (fun i ↦ (pAt s (argP s 2) (16 * i), 8 * wAt s (argP s 2) (16 * i + 8))) ++
    [(argP s 4, 8 * argW s 5), (o, 72)] ++ (List.range 3).map (fun k ↦ (vecPtr s (off o (24 * k)), 24 * vLen s (off o (24 * k)))) ++
    [(argP s 7, 16 * tableSpans.length)]).filter (0 < ·.2)

/-- **The ghosts**: `a` with the layout, the columns and the inputs read at the stop. -/
def balanceArgsOf (s : Stop) (a : BalanceArgs) : BalanceArgs :=
  { a with L := balLayout s, cols := balCols s, colBufs := balColBufs s, inputs := InRegions (balInputs s) }

/-- `apart` by its parts for the chosen `σ`, `S` bytes of stack and the entry's regions `rs`: the inputs off `rs`, none of the runtime's, off
the stack and the return address (`scratchRet`), mapped. -/
def balApartParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (rs : List (BitVec 64 × Nat)) : List (String × Bool) :=
  let I := balInputs s
  [("off the entry's regions", regionsApartB I rs), ("none of the runtime's", I.all fun r ↦ notOwnedB R s r.1 r.2),
   (s!"off the stack (S {S})", offStackB s S I), ("mapped", I.all fun r ↦ mappedAtB s r.1 r.2)]

/-- The inputs that `balApartParts` rejects, for a failure's text. -/
def balApartText [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (rs : List (BitVec 64 × Nat)) : String :=
  let bad := (balInputs s).filter fun r ↦ !(regionsApartB [r] rs && notOwnedB R s r.1 r.2 && offStackB s S [r] && mappedAtB s r.1 r.2)
  s!"{bad.length} of {(balInputs s).length} input regions: {(bad.take 6).map fun r ↦ (r.1.toNat, r.2)}"

/-! ## The layout -/

/-- `balanceBlocks m₀ a` at the stop. -/
def balBlockRanges (s : Stop) : List (BitVec 64 × Nat) :=
  let sd := sidesOf (balCore s)
  [(s.reg .rsi, 40 * sd.1.length), (s.reg .rcx, 40 * sd.2.1.length), (s.reg .r9, 40 * sd.2.2.length)]

/-- **`LayoutBounded a.L`** by its parts. -/
def balBoundedParts (s : Stop) : List (String × Bool) :=
  let L := balCore s; let sd := sidesOf L; let all := L.push ++ L.pull ++ L.count
  let mu := fun bs ↦ (ProverAsm.Model.Bus.Balance.layout bs).mu
  [(s!"logMemory {L.logMemory} ≤ maxLogMem", decide (L.logMemory ≤ maxLogMem)),
   (s!"logBytecode {L.logBytecode} ≤ maxLogBytecode", decide (L.logBytecode ≤ maxLogBytecode)),
   (s!"logRows ≤ maxLogStack ({balHeights s})", all.all fun b ↦ decide (b.logRows ≤ LeanVM.Parameters.Whir.maxLogStack)),
   (s!"push {L.push.length} ≤ {maxSideBlocks}", decide (L.push.length ≤ maxSideBlocks)),
   (s!"pull {L.pull.length} ≤ {maxSideBlocks}", decide (L.pull.length ≤ maxSideBlocks)),
   (s!"count {L.count.length} ≤ {maxSideBlocks}", decide (L.count.length ≤ maxSideBlocks)),
   (s!"μ pull {mu sd.2.1} = μ push {mu sd.1}", mu sd.2.1 == mu sd.1),
   (s!"μ count {mu sd.2.2} ≤ μ push {mu sd.1}", decide (mu sd.2.2 ≤ mu sd.1)),
   ("owners < 6", all.all fun b ↦ decide (b.owner < tableSpans.length)),
   ("coordinates ≤ 2 ^ busBits", all.all fun b ↦ decide (b.coordinates.length ≤ 2 ^ busBits))]

/-- `LayoutBuilt a.L a.cols.length`'s second clause: each block's table's columns among the `argW s 3` given. -/
def balBuiltB (s : Stop) : Bool :=
  let L := balCore s
  (L.push ++ L.pull ++ L.count).all fun b ↦
    decide (globalColumnBases.getD b.owner 0 + (tables.getD b.owner default).width ≤ argW s 3)

/-- The ghosts as a text. -/
def balText (s : Stop) : String :=
  s!"L: logMemory {balLogMem s}, logBytecode {balLogBc s}, heights {balHeights s}, rows {balRows s}; blocks RDX {(s.reg .rdx).toNat}, R8 {(s.reg .r8).toNat}, stackArg 1 {argW s 1}; columns {argW s 3} at {argW s 2}; bytecode {argW s 5} words at {argW s 4}; {(balInputs s).length} input regions"

end

/-! ## The lemmas -/

public section

open ProverAsm.Contract.Bus.Balance (LayoutBuilt)

/-- `LayoutBuilt`'s first clause holds by the ghost, and its second is `balBuiltB`. -/
theorem balLayout_built {s : Stop} (h : balBuiltB s = true) : LayoutBuilt (balLayout s) (balCols s).length := by
  refine ⟨⟨balHeights s, balRows s, rfl⟩, fun b hb ↦ ?_⟩
  simp only [balBuiltB, List.all_eq_true, decide_eq_true_eq] at h
  simpa [balCols] using h b hb

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
