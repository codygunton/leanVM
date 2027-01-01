module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.L0
public import Bridge.ProverAsm.Statement.Whir.X64
public import ProverAsm.Contract.Whir.Layout
public import ProverX64V3Clmul.Runtime.RealRun.Rows.HrkCalls
public import ProverX64V3Clmul.Runtime.RealRun.Pages

/-!
# Wave 3, C10: the opening's data layouts read off a record

The ghosts of the C10 statements that are data in memory are read off it: a `Vec`'s buffer and length at its address, a claim's point,
offset and value, the `RingSwitchOpen`'s claim, point and slices, the `ProverState`'s sponge, proof and openings (`psOf`), a
`WhirConfig`'s levels. Each check then asks what the statement asks of these values at the stop:

- `vecEAtR` (`vecEAtR_of`): `VecEAt d a ptr xs`, `ptr` and `xs` as the `Vec` at `a` holds them.
- `stackClaimAtR` (`stackClaimAtR_of`): `StackClaimAt d a ptr c`, the claim as the memory holds it; `stackClaimsAtR` for `n` of them.
- `ringOpenAtR`: `RingOpenAt d a b offset point sHat`, its buffers, offset, point and slices read at `a`.
- `whirPsB`: the `ProverState` at `ps` as `Whir.ProverStateAt` says, its blocks live (`StateBuffers`): `proverStateAtB` and the
  headers' bounds that `TranscriptTier.ProverStateAt` does not ask (capacities below `2^63`, buffers nonzero, the openings' aligned).
- `configAtR`, `levelsOf`: `WhirConfigAt d a b levels`, the levels read at `a`.
- `windowB`: the draft's `Window μ offset vars`.
- `calleesPreParts`: `CalleesPre S σ T pool wp tb cell ts rs m` (`Whir/X64.lean`) for `Stop.σP`, `tb := sc.tbs 0`, by its parts.
- `termsParts`: `TermsAt d a T` (`Contract/Whir/Layout.lean`) of the `Terms` read at `a`: the packed tables decoded (`lowOf`, `foldOf`) and
  packed again (`planar8`, `pairs8`, `lookupTables`, `nibbleTables`), compared with the other forms the memory holds.
- `freshB`, `sameOffB`: `Fresh S σ σ' m m' p n` and `SameOutside` of two stops, the excluded bytes a predicate.

What no check here reads: a claim's `ClaimDesc` (a column claim's layout), the layout (`Verifier.Layout`), a codeword or a tree's
digests (`CodewordAt`, `CutTreeAt`), which need the encoder and the Merkle tree evaluated on the committed word.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit (off tableBytes)
open ProverAsm.Statement.TranscriptTier (proofOff openingsOff)

@[expose] public section

/-- The longest `Vec` a check reads. -/
def lenCap : Nat := 2 ^ 24

/-- The length word of the `Vec` at `a`. -/
def vLen (s : Stop) (a : BitVec 64) : Nat := wordVal s (a + 16#64) 8

/-- The word at `a + o`. -/
def wAt (s : Stop) (a : BitVec 64) (o : Nat) : Nat := wordVal s (off a o) 8

/-- The word at `a + o`, as an address. -/
def pAt (s : Stop) (a : BitVec 64) (o : Nat) : BitVec 64 := BitVec.ofNat 64 (wAt s a o)

/-- The address `rsp + o`. -/
def rspAt (s : Stop) (o : Nat) : BitVec 64 := s.reg .rsp + BitVec.ofNat 64 o

/-- **`VecEAt d a ptr xs`** at the stop, `ptr` and `xs` as the `Vec` at `a` holds them. -/
def vecEAtR (s : Stop) (a : BitVec 64) : Bool :=
  let p := vecPtr s a; let n := vLen s a
  decide (n ≤ lenCap) && vecAtB s a p n && noWrapB p (24 * n) && esAtB s p (esOf s p n)

/-- **`VecKAt d a ptr xs`** at the stop, `ptr` and `xs` as the `Vec` at `a` holds them. -/
def vecKAtR (s : Stop) (a : BitVec 64) : Bool :=
  let n := vLen s a
  decide (n ≤ lenCap) && vecKAtB s a (vecPtr s a) (ksOf s (vecPtr s a) n)

/-- `EsAt d a xs` of the `n` scalars from `a`. -/
def esAtR (s : Stop) (a : BitVec 64) (n : Nat) : Bool := decide (n ≤ lenCap) && noWrapB a (24 * n) && esAtB s a (esOf s a n)

/-- `UsizesAt d a ns` of the `n` words from `a`. -/
def usizesAtR (s : Stop) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n ≤ lenCap) && noWrapB a (8 * n) && (List.range n).all fun i ↦ mappedAtB s (a + BitVec.ofNat 64 (8 * i)) 8

/-- The `n` words from `a`. -/
def usizesOf (s : Stop) (a : BitVec 64) (n : Nat) : List Nat := (List.range n).map fun i ↦ wAt s a (8 * i)

/-- The claim's value at `a + 32`. -/
def claimValue (s : Stop) (a : BitVec 64) : E := (esOf s (off a 32) 1).headD 0

/-- **`StackClaimAt d a ptr c`** at the stop, `ptr` and `c` read at `a`: the point's `Vec`, the offset at `24`, the value at `32`. -/
def stackClaimAtR (s : Stop) (a : BitVec 64) : Bool :=
  vecEAtR s a && usizeAtB s (off a 24) (wAt s a 24) && esAtB s (off a 32) [claimValue s a]

/-- The `i`-th `StackClaim` from `a`. -/
def claimAddr (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 (56 * i)

/-- **`StackClaimsAt d a ptrs cs`** of the `n` claims from `a`, as the memory holds them. -/
def stackClaimsAtR (s : Stop) (a : BitVec 64) (n : Nat) : Bool :=
  decide (n ≤ LeanVM.Protocol.Verifier.maxStackedClaims) && noWrapB a (56 * n) && (List.range n).all fun i ↦ stackClaimAtR s (claimAddr a i)

/-- The draft's `Window μ offset vars`: `vars ≤ μ`, `2^vars ∣ offset`, `offset + 2^vars ≤ 2^μ`. -/
def windowB (μ o v : Nat) : Bool := decide (μ ≤ 64) && decide (v ≤ μ) && decide (o % 2 ^ v = 0) && decide (o + 2 ^ v ≤ 2 ^ μ)

/-- Each of the `n` claims from `a` in a window of a stack of `2^μ` cells: its offset and its point's length. -/
def claimsWindowB (s : Stop) (a : BitVec 64) (n μ : Nat) : Bool :=
  (List.range n).all fun i ↦ let c := claimAddr a i; windowB μ (wAt s c 24) (vLen s c)

/-- The claims' offsets and point lengths, for a failure's text. -/
def claimsText (s : Stop) (a : BitVec 64) (n : Nat) : String :=
  toString ((List.range (min n 8)).map fun i ↦ let c := claimAddr a i; (wAt s c 24, vLen s c))

/-- **`RingOpenAt d a b offset point sHat`** at the stop, all read at `a`: the claims' `Vec` of one claim, the offset at `24`, the
claim's point and slices. -/
def ringOpenAtR (s : Stop) (a : BitVec 64) : Bool :=
  let c := vecPtr s a
  vecAtB s a c 1 && mappedAtB s (a + 24#64) 8 && vecEAtR s c && vecEAtR s (c + 24#64)

/-- The ring claim's offset, point length and slices' length at `a`. -/
def ringIndex (s : Stop) (a : BitVec 64) : Nat := wAt s a 24
def ringPointLen (s : Stop) (a : BitVec 64) : Nat := vLen s (vecPtr s a)
def ringSlicesLen (s : Stop) (a : BitVec 64) : Nat := vLen s (vecPtr s a + 24#64)

def ringText (s : Stop) (a : BitVec 64) : String :=
  s!"ring {a.toNat}: offset {ringIndex s a}, point length {ringPointLen s a}, slices {ringSlicesLen s a}"

/-- The ring switch's regions (`RingLoc.args`) of the `RingSwitchOpen` at `a` and the `ProverState` at `ps`. -/
def ringArgs (s : Stop) (ps a : BitVec 64) : List (BitVec 64 × Nat) :=
  let c := vecPtr s a
  [(ps, 288), (a, 32), (c, 48), (vecPtr s c, 24 * vLen s c), (vecPtr s (c + 24#64), 24 * vLen s (c + 24#64))]

/-! ## `ProverState` -/

/-- A `Vec`'s capacity below `2^63` and its buffer nonzero. -/
def hdrOkB (s : Stop) (a : BitVec 64) : Bool := let h := hdrOf s a; decide (h.cap.toNat < 2 ^ 63) && decide (h.ptr ≠ 0)

/-- **The `ProverState` at `ps`**, `Whir.ProverStateAt` of the ghosts `psOf` reads, its blocks live (`StateBuffers`). -/
def whirPsB (R : Rec) (s : Stop) (ps : BitVec 64) : Bool :=
  let oa := ps + BitVec.ofNat 64 openingsOff; let o := hdrOf s oa; let n := lenOf s oa
  proverStateAtB R s ps && hdrOkB s (ps + BitVec.ofNat 64 proofOff) && hdrOkB s oa && decide (o.ptr.toNat % 8 = 0) &&
    noWrapB o.ptr (24 * n) && (List.range n).all fun i ↦ hdrOkB s (slotAddr o.ptr i)

/-- The `ProverState`'s blocks (`PsBufs.blocks`). -/
def psBlocks (s : Stop) (ps : BitVec 64) : List (BitVec 64 × Nat) := ((psOf s ps).map (·.heap.blocks)).getD []

def psText (_R : Rec) (s : Stop) (ps : BitVec 64) : String :=
  s!"ProverState at {ps.toNat}: fsAtB {fsAtB s ps}, proof length {lenOf s (ps + BitVec.ofNat 64 proofOff)}, openings {lenOf s (ps + BitVec.ofNat 64 openingsOff)}"

/-- The premise `key` that the `ProverState` at `ps s` is as `Whir.ProverStateAt` says (with `StateBuffers`' live blocks). -/
def psPremise (key stop : String) (ps : Stop → BitVec 64) (whr : String) : Premise :=
  { name := key, stops := [stop], check := fun c ↦ c.at stop fun s ↦
      (verdictOf (whirPsB c.rcd s (ps s)) (psText c.rcd s (ps s)), s!"ps := {whr}; sponge, proof, openings, bufs: psOf") }

/-! ## `WhirConfig` -/

/-- The levels of the `WhirConfig` at `a`: the rate exponents' `Vec`, the folds' `Vec`, the query counts at the pointer at `48`, their
count at `56`. -/
def levelsOf (s : Stop) (a : BitVec 64) : List Whir.Level :=
  let n := min (wAt s a 56) lenCap
  let rates := usizesOf s (vecPtr s a) n; let folds := usizesOf s (vecPtr s (a + 24#64)) n; let qs := usizesOf s (pAt s a 48) n
  (List.range n).map fun i ↦ ⟨folds.getD i 0, rates.getD i 0, qs.getD i 0⟩

/-- **`WhirConfigAt d a b (levelsOf s a)`**, the buffers read at `a`. -/
def configAtR (s : Stop) (a : BitVec 64) : Bool :=
  let n := wAt s a 56; let q := pAt s a 48
  decide (n ≤ lenCap) && decide (vLen s a = n) && decide (vLen s (a + 24#64) = n) &&
    vecAtB s a (vecPtr s a) n && usizesAtR s (vecPtr s a) n &&
    vecAtB s (a + 24#64) (vecPtr s (a + 24#64)) n && usizesAtR s (vecPtr s (a + 24#64)) n &&
    mappedAtB s (a + 48#64) 16 && decide (q ≠ 0) && decide (q.toNat % 8 = 0) && usizesAtR s q n

/-- The buffers of the `WhirConfig` at `a` (`ConfigBufs.regions`). -/
def configRegions (s : Stop) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  let n := wAt s a 56; [(vecPtr s a, 8 * n), (vecPtr s (a + 24#64), 8 * n), (pAt s a 48, 8 * n)]

/-! ## `ProverData` -/

/-- The packet's `log_d` and rate (`PacketG`): `N` at `p + 8`, `ρ` at `p + 24`. -/
def dataN (s : Stop) (p : BitVec 64) : Nat := wAt s p 8
def dataRho (s : Stop) (p : BitVec 64) : Nat := wAt s p 24

/-- The heap blocks of the stack at `stackVec` and the `ProverData` at `data` (`OpenArgs.taken`). -/
def openTaken (s : Stop) (stackVec data : BitVec 64) : List (BitVec 64 × Nat) :=
  ([(vecPtr s stackVec, 8 * wAt s stackVec 0), (vecPtr s (data + 72#64), 8 * wAt s data 72),
    (vecPtr s (data + 96#64), tableBytes * wAt s data 96), (vecPtr s (data + 120#64), 32 * wAt s data 120)] ++
    (if wAt s data 0 = 2 then [] else [(pAt s data 56, 8 * wAt s data 48)])).filter fun b ↦ 0 < b.2

/-! ## `CalleesPre` -/

/-- The thread's stack from RSP to its top: every frame slot of the functions on it, so a superset of a `frame` that a statement leaves free. -/
def frameAbove (s : Stop) : BitVec 64 × Nat := (s.reg .rsp, s.thread.stackHi - (s.reg .rsp).toNat)

/-- **`CalleesPre S (s.σP R) T pool wp tb cell ts rs m`** by its parts, the pool's ghosts of `Pool.lean`, `tb := sc.tbs 0`. `GrindShared`'s bytes:
the pool's memory (`poolRanges`), the statics a dispatch reads (`dispatchRanges`), `GLOBAL_PANIC_COUNT` and the thread's `IN_TASK`. -/
def calleesPreParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (ts : List (Label × List UInt8)) (rs : List (BitVec 64 × Nat)) :
    List (String × Bool) :=
  let tabs := ts ++ ProverAsm.Statement.Whir.X64.calleeTables
  let inTask := (s.tbs 0 + addrOf inTaskDtpoffLabel, 1)
  let grind := poolRanges s ++ dispatchRanges s ++ [panicRange, inTask]
  let ro := ProverAsm.Statement.tableRegions tabs ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
    (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), (addrOf ProverAsm.Statement.TranscriptTier.grindVtableLabel, 48)]
  [("PanicFree", panicFreeB s S rs), ("RcAt", rcAtB s), ("TablesAt", tablesAtB s S tabs), ("ApartTables", rs.all fun r ↦ apartTablesB r.1 r.2 tabs),
   ("RodataSafe", rodataSafeB R s ro),
   ("VtableSlotAt grind", vtableSlotB s ProverAsm.Statement.TranscriptTier.grindVtableLabel vtableCall ProverAsm.Statement.TranscriptTier.grindClaimSym),
   ("VtablesAt", vtablesAtB s (ProverAsm.Statement.Whir.X64.whirVtables ++ ProverAsm.Statement.Commit.X64.transformVtables ++
     ProverAsm.Statement.Commit.X64.rowsVtables ++ ProverAsm.Statement.Commit.X64.fillEqVtables)),
   ("tls_index", mappedAtB s (addrOf inTaskTlsIndexLabel) 16 && wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0),
   ("IN_TASK clear", wordAtB s inTask.1 1 0),
   ("GrindShared off the stack, the tables and rs",
     regionsApartB grind ((s.reg .rsp - BitVec.ofNat 64 S, S + 8) :: ProverAsm.Statement.tableRegions tabs ++ rs)),
   ("GrindShared none of the runtime's", grind.all (offOwnB R s))]

/-- The premise `key` that `CalleesPre S σ T pool wp tb cell ts (rs m) m` holds at the stop `stop`. -/
def calleesPremise (key stop : String) (S : Nat) (ts : Host → List (Label × List UInt8)) (rs : Areas) (ghosts : String) : Premise :=
  let p := onPool key stop false (fun h R s ↦ letI : Host := h; (calleesPreParts R s S (ts h) (rs h s)).all (·.2))
    fun h R s ↦ letI : Host := h; calleesPreParts R s S (ts h) (rs h s)
  { p with check := fun c ↦ let (v, g) := p.check c; (v, s!"{g}; tb := sc.tbs 0; {ghosts}") }

/-! ## Two states -/

/-- The last of the blocks `bs`, sorted by their bases, whose base is at most `p`: a binary search. -/
def lastBelow (bs : Array (Nat × Nat)) (p : Nat) : Option (Nat × Nat) :=
  let rec go (lo hi : Nat) (fuel : Nat) : Option (Nat × Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if hi ≤ lo then (if lo = 0 then none else bs[lo - 1]?) else
      let mid := (lo + hi) / 2
      if p < (bs[mid]!).1 then go lo mid fuel else go (mid + 1) hi fuel
  go 0 bs.size 64

/-- The stop's live blocks, sorted by their bases. -/
def liveSorted (s : Stop) : Array (Nat × Nat) := (s.live.getD []).toArray.qsort fun a b ↦ a.1 < b.1

/-- The byte `p` is in one of the blocks `bs`, sorted by their bases and apart. -/
def inSortedB (bs : Array (Nat × Nat)) (p : Nat) : Bool := match lastBelow bs p with
  | some b => decide (p < b.1 + b.2)
  | none => false

/-- `(s.σP R).own` at a byte: in the runtime's regions, off the live blocks (sorted once, `inSortedB`) and the threads' variables. -/
def ownPF [Kraken.Labels] (R : Rec) (s : Stop) : Nat → Bool :=
  let own := s.ownRanges R; let tls := s.tlsRanges; let live := liveSorted s
  fun p ↦ inRegionsB own p && !inSortedB live p && !inRegionsB tls p

/-- `KeepsLive (s0.σP R) (s.σP R)`: each live block of `s0` is one of `s`. -/
def keepsLiveB (s0 s : Stop) : Bool :=
  let L := liveSorted s
  (s0.live.getD []).all fun b ↦ lastBelow L b.1 == some b

/-- `keptOffB s0 s ex`, a region of `s0` inside one of `s` taken whole. -/
def keptOffF (s0 s : Stop) (ex : Nat → Bool) : Bool :=
  fits s0.dataRegions && fits s.dataRegions && s0.dataRegions.all fun g ↦
    s.dataRegions.any (fun x ↦ decide (x.base ≤ g.base ∧ g.base + g.size ≤ x.base + x.size)) ||
      allBelow (fun i ↦ (byteAt s.dataRegions (g.base + i)).isSome || ex (g.base + i)) g.size

/-- **`Fresh S (s0.σP R) (s.σP R) s0.data s.data p n`**: the block is live at `s` and was not at `s0`, mapped and not wrapping, each byte the
runtime's or unmapped at `s0`, not the runtime's at `s`, and off `s0`'s `S` bytes of stack and the return address (`Handed`). -/
def freshB [Kraken.Labels] (R : Rec) (s0 s : Stop) (S : Nat) (p : BitVec 64) (n : Nat) : Bool :=
  let stk := [(s0.reg .rsp - BitVec.ofNat 64 S, S + 8)]
  let own0 := ownPF R s0; let own := ownPF R s
  mappedAtB s p n && noWrapB p n && ((s.liveBV).getD []).contains (p, n) && !((s0.liveBV).getD []).contains (p, n) &&
    allBelow (fun i ↦ let a := p.toNat + i; (own0 a || unmappedB s0 a) && !own a && !inRegionsB stk a) n

/-- **`SameOutside s0.data.dmem s.data.dmem ex`**, `ex` of bytes: each byte of a data region of `s0` outside `ex` is the same at `s` (a byte
`s0` does not have must be in `ex`); a region of both stops at one place is compared page by page (`sameRun`). `sameRegionB`: one region of `s0`. -/
def sameRegionB (s : Stop) (ex : Nat → Bool) (g : Region) : Bool :=
  match s.dataRegions.find? (fun x ↦ x.base == g.base && x.size == g.size) with
  | some x => sameRun (fun i ↦ ex (g.base + i)) g x 0 0 g.size
  | none => allBelow (fun i ↦ byteAt s.dataRegions (g.base + i) == some (g.get i) || ex (g.base + i)) g.size

def sameOffB (s0 s : Stop) (ex : Nat → Bool) : Bool :=
  fits s0.dataRegions && fits s.dataRegions && s0.dataRegions.all (sameRegionB s ex)

/-- Where `sameOffB` fails: per region of `s0` that differs outside `ex`, the count of such bytes and the first. -/
def sameOffText (s0 s : Stop) (ex : Nat → Bool) : String :=
  let gs := (s0.dataRegions.filter fun g ↦ !sameRegionB s ex g).map fun g ↦
    let (n, f) := (List.range g.size).foldl (fun (n, f) i ↦
      if byteAt s.dataRegions (g.base + i) != some (g.get i) && !ex (g.base + i) then (n + 1, if n = 0 then g.base + i else f) else (n, f)) (0, 0)
    s!"{g.name} {g.perms} from {g.base}: {n} bytes, the first at {f}"
  ", ".intercalate (gs.take 6) ++ s!" ({gs.length} regions)"

/-! ## `Terms` -/

/-- `VecOfAt d a ptr size align _ xs` of the `vLen s a` elements, but the elements: the header, the buffer nonzero, aligned, not wrapping. -/
def vecOfB (s : Stop) (a : BitVec 64) (size align : Nat) : Bool :=
  let n := vLen s a; let p := vecPtr s a; let cap := wAt s a 0
  mappedAtB s a 24 && decide (n ≤ lenCap) && decide (n ≤ cap) && decide (cap < 2 ^ 63) && decide (p ≠ 0) && decide (p.toNat % align = 0) &&
    noWrapB p (size * n)

/-- `VecOfAt` with each element, at its address, as `f` says. -/
def vecAllB (s : Stop) (a : BitVec 64) (size align : Nat) (f : BitVec 64 → Bool) : Bool :=
  vecOfB s a size align && (List.range (vLen s a)).all fun i ↦ f (off (vecPtr s a) (size * i))

/-- `BoolAt d a b`, `b` read at `a`. -/
def boolAtB (s : Stop) (a : BitVec 64) : Bool := mappedAtB s a 1 && decide (wordVal s a 1 < 2)

/-- `FactorAt d a f`, `f` read at `a`: the tag byte, `0` with a bit at `1`, `1` with a scalar at `8`. -/
def factorAtB (s : Stop) (a : BitVec 64) : Bool :=
  mappedAtB s a 1 && match wordVal s a 1 with
    | 0 => boolAtB s (off a 1)
    | 1 => esAtR s (off a 8) 1
    | _ => false

/-- The table the `Vec<F192x8>` at `a` packs (`planar8`'s inverse): entry `8g + 4h + i`'s limb `k` at byte `192g + 96h + 32k + 8i`. -/
def lowOf (s : Stop) (a : BitVec 64) : Array E :=
  let p := vecPtr s a; let w := fun (o : Nat) ↦ K.ofLane (UInt64.ofNat (wordVal s (off p o) 8))
  Array.ofFn (n := 8 * vLen s a) fun j ↦ let b := 192 * (j.val / 8) + 96 * (j.val % 8 / 4) + 8 * (j.val % 4); ⟨w b, w (b + 32), w (b + 64)⟩

/-- `PatternAt d a p`, `p` read at `a`: `p.low` decoded from the table (`lowOf`), which must pack to it and to the `Weights8`s. -/
def patternAtB (s : Stop) (a : BitVec 64) : Bool :=
  let t := off a 48; let w := off a 72; let lo := lowOf s t
  vecAllB s a 32 8 (factorAtB s) && vecAllB s (off a 24) 8 8 (fun q ↦ mappedAtB s q 8) &&
    vecOfB s t 192 64 && bytesB s (vecPtr s t) (ProverAsm.Contract.Whir.planar8 lo) &&
    vecOfB s w 192 64 && vLen s w == vLen s t && bytesB s (vecPtr s w) (ProverAsm.Contract.Whir.pairs8 lo) &&
    vecAllB s (off a 96) 1 1 (boolAtB s)

/-- The weights of the `BitFold` at `a` (`lookupTables`' inverse): weight `8c + b` is entry `2^b` of chunk `c`'s table. -/
def foldOf (s : Stop) (a : BitVec 64) : Array E :=
  let p := vecPtr s a
  Array.ofFn (n := 8 * vLen s a) fun j ↦ (esOf s (off p (24 * (259 * (j.val / 8) + 2 ^ (j.val % 8)))) 1).headD 0

/-- `BitFoldAt d a w`, `w` decoded from the tables (`foldOf`), which must be its `lookupTables` and whose `nibbleTables` the nibbles must be. -/
def bitFoldAtB (s : Stop) (a : BitVec 64) : Bool :=
  let w := foldOf s a; let n := vLen s a; let nb := off a 24
  vecOfB s a (24 * 259) 8 && bytesB s (vecPtr s a) ((ProverAsm.Contract.Whir.lookupTables w).flatMap E.toBytes) &&
    vecOfB s nb 64 1 && vLen s nb == 24 * n && bytesB s (vecPtr s nb) (ProverAsm.Contract.Whir.nibbleTables w) && usizeAtB s (off a 48) n

/-- `RingAt d a r`, `r` read at `a`. -/
def ringAtB (s : Stop) (a : BitVec 64) : Bool :=
  bitFoldAtB s a && vecEAtR s (off a 56) && vecEAtR s (off a 80) && mappedAtB s (off a 104) 16

/-- **`TermsAt d a T`** by its parts, `T` read at `a`. -/
def termsParts (s : Stop) (a : BitVec 64) : List (String × Bool) :=
  [("gamma", vecEAtR s a), ("ranges", vecAllB s (off a 24) 16 8 fun q ↦ mappedAtB s q 16),
   ("patterns", vecAllB s (off a 48) 120 8 (patternAtB s)), ("rings", vecAllB s (off a 72) 120 8 (ringAtB s)),
   ("repeats", vecAllB s (off a 96) 1 1 (boolAtB s)), ("laneVars, lowVars", mappedAtB s (off a 120) 16)]

/-- `Terms.nTerms` of the `Terms` at `a`: a term per claim's range, `degreeE` per ring. -/
def nTermsOf (s : Stop) (a : BitVec 64) : Nat := vLen s (off a 24) + ProverAsm.Model.Whir.StackOpen.degreeE * vLen s (off a 72)

def termsText (s : Stop) (a : BitVec 64) : String :=
  s!"terms at {a.toNat}: gamma {vLen s a}, ranges {vLen s (off a 24)}, patterns {vLen s (off a 48)}, rings {vLen s (off a 72)}, repeats {vLen s (off a 96)}, laneVars {wAt s a 120}, lowVars {wAt s a 128}"

/-- The stack's lanes: `len / 2^(μ - 6)`. -/
def lanesOf (len μ : Nat) : Nat := len / 2 ^ (μ - 6)

/-- A premise whose ghosts the row chooses so that it holds: `text` says how. -/
def chosen (key text : String) : Premise := { name := key, stops := [], check := fun _ ↦ (.holds, text) }

/-- `Window μ (ring's offset) (ring's point length)` of the `RingSwitchOpen` at `a`, by its three parts. -/
def ringWindowK (stop pre : String) (ring : Stop → BitVec 64) (mu : Stop → Nat) : List Premise :=
  let v := fun s ↦ s!"μ {mu s}, {ringText s (ring s)}"
  [atStop stop s!"{pre}Window.le" (fun s ↦ decide (ringPointLen s (ring s) ≤ mu s)) v,
   atStop stop s!"{pre}Window.dvd" (fun s ↦ decide (ringPointLen s (ring s) ≤ 64) && decide (ringIndex s (ring s) % 2 ^ ringPointLen s (ring s) = 0)) v,
   atStop stop s!"{pre}Window.le#2" (fun s ↦ decide (mu s ≤ 64) && decide (ringPointLen s (ring s) ≤ 64) &&
     decide (ringIndex s (ring s) + 2 ^ ringPointLen s (ring s) ≤ 2 ^ mu s)) v]

end

/-! ## The lemmas -/

public section

open ProverAsm.Statement.Whir (VecEAt EsAt StackClaimAt RingOpenAt RingBufs StackPoint)

theorem vecEAtR_of {s : Stop} {a : BitVec 64} (h : vecEAtR s a = true) :
    VecEAt s.data.dmem a (vecPtr s a) (esOf s (vecPtr s a) (vLen s a)) := by
  simp only [vecEAtR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hv⟩, hw⟩, hb⟩ := h
  have hl : (esOf s (vecPtr s a) (vLen s a)).length = vLen s a := by simp [esOf]
  refine ⟨?_, ?_, esAt_of hb⟩
  · rw [hl]; exact vecAt_of hv
  · rw [hl]; exact noWrap_of hw

theorem stackClaimAtR_of {s : Stop} {a : BitVec 64} (h : stackClaimAtR s a = true) :
    ∃ c : StackPoint, StackClaimAt s.data.dmem a (vecPtr s a) c := by
  simp only [stackClaimAtR, Bool.and_eq_true] at h
  obtain ⟨⟨hv, hm⟩, he⟩ := h
  refine ⟨⟨wAt s a 24, esOf s (vecPtr s a) (vLen s a), claimValue s a⟩, vecEAtR_of hv, usizeAt_of hm, ?_⟩
  simpa using esAt_of he

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
