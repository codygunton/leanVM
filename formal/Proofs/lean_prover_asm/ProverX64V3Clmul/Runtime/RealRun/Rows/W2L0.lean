module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.L0

/-!
# The keyed checks of C4.08's L0 handoff and of `rows`' entry

The ghosts are read off the packet (`L0.lean`): at the group return (`l0Pk`) the packet is the frame at `rsp + 1504`, the message's length the frame word at
`560`, its pointer the word at `664`, the group's `Vec<usize>` at `336` (capacity at `336`, pointer at `344`, length at `352`); at `rows`' entry (`bodyPk`)
the packet is RDX and the length R8. The ghost `qs` (the queries) and the `group` positions `l0Positions logN ρ msg qs` come from the Merkle tree's
group function, which no row evaluates: their premises (`qs ≠ []`, `q < 2 ^ N`, `VecUsizesAt`) stay `not checked`, and so does `ProverDataAt` (its
`CutTreeAt` needs the tree's digests of the committed word, and its `CodewordAt` of tag `0` or `1` the codeword's rows).

`S` is `libStackW2`, so the handoff's `S + 8` is `libStackW2 + 8`; `RtPre`, `PoolReady`, `RodataSafe`, `ScratchPre`, `PanicFree`, `SharedApart` and
`Regions` are the pool checks of `PoolKit.lean` on `Stop.σP`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (DataBufs)

@[expose] public section

/-- The word `o` bytes above RSP. -/
def frameW (s : Stop) (o : Nat) : BitVec 64 := s.reg .rsp + BitVec.ofNat 64 o

/-- The L0 handoff's packet: the frame at `1504`, the message's length the frame word at `560`. -/
def l0Pk (s : Stop) : PacketG := packetOf s (frameW s 1504) (wordVal s (frameW s 560) 8)

def l0StackPtr (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (frameW s 664) 8)

def l0GroupPtr (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (frameW s 344) 8)

/-- The heap buffers `b` of the packet's `ProverData`: the table's evaluations and tables, the tree's nodes. -/
def l0Bufs (s : Stop) : DataBufs := ⟨vecPtr s (frameW s 1576), vecPtr s (frameW s 1600), vecPtr s (frameW s 1624)⟩

/-- The regions `rs` of `L0RowsHandoff`, without the tables. -/
def l0Rs (s : Stop) : List (BitVec 64 × Nat) :=
  let k := l0Pk s; let b := l0Bufs s; let p := frameW s 1504
  [(frameW s 256, 24), (p, codewordBytes), (l0StackPtr s, 8 * k.len), (l0GroupPtr s, 8 * wordVal s (frameW s 352) 8)] ++
    (codewordBufOf s p).toList ++ nttRegions (frameW s 1576) b.ev b.tb (k.logN - 6 + k.ρ)

def l0Live (s : Stop) : List (BitVec 64 × Nat) := (s.liveBV).getD []

/-- A check on the packet's ghosts at the group return. -/
def l0K (e k : String) (f : PacketG → Bool) : Premise :=
  atStop e k (fun s ↦ f (l0Pk s)) (fun s ↦ (l0Pk s).text) "logN, ρ, msg.length: the packet's words and the frame's"

/-- The premises of `L0RowsHandoff` that the record decides, at the stop `e`; `pre` is the key's prefix. -/
def l0Premises (e pre : String) : List Premise :=
  let ts : Areas := fun h _ ↦ letI : Host := h; tableRegions runLayersTables
  let rs : Areas := fun h s ↦ letI : Host := h; l0Rs s ++ tableRegions runLayersTables
  let S := libStackW2 + 8
  [ rtPrePremise (pre ++ "RtPre") e S,
    poolReadyPremise (pre ++ "PoolReady") e,
    l0K e (pre ++ "le") fun k ↦ decide (6 ≤ k.logN),
    l0K e (pre ++ "le#2") fun k ↦ decide (1 ≤ k.ρ),
    l0K e (pre ++ "le#3") fun k ↦ decide (k.ρ ≤ 4),
    l0K e (pre ++ "le#4") fun k ↦ decide (k.logN - 6 + k.ρ ≤ 63),
    l0K e (pre ++ "lt") fun k ↦ decide (0 < k.nLanes),
    l0K e (pre ++ "le#5") fun k ↦ decide (k.nLanes ≤ k.rw),
    l0K e (pre ++ "length") fun k ↦ decide (k.len = k.nLanes * 2 ^ (k.logN - 6)),
    atHost e (pre ++ "L0RowsBacking")
      (fun h s ↦ letI : Host := h; let k := l0Pk s
        l0BackingB s (frameW s 1504) s.threadCount (k.logN - 6 + k.ρ) k.ρ k.rw k.nLanes) (fun _ s ↦ (l0Pk s).text),
    atStop e (pre ++ "exists")
      (fun s ↦ match liveSizeOf s (l0StackPtr s) with | some n => decide (8 * (l0Pk s).len ≤ n) | none => false)
      (fun s ↦ s!"stackPtr {(l0StackPtr s).toNat}, traced size {liveSizeOf s (l0StackPtr s)}, msg.length {(l0Pk s).len}"),
    atStop e (pre ++ "exists#2")
      (fun s ↦ decide ((l0GroupPtr s, 8 * wordVal s (frameW s 336) 8) ∈ l0Live s))
      (fun s ↦ s!"groupPtr {(l0GroupPtr s).toNat}, cap {wordVal s (frameW s 336) 8}"),
    atStop e (pre ++ "forall#2")
      (fun s ↦ (dataBlocksOf s (l0Bufs s) (frameW s 1504)).all fun blk ↦ decide (blk ∈ l0Live s))
      (fun s ↦ s!"{(dataBlocksOf s (l0Bufs s) (frameW s 1504)).length} blocks"),
    onPool (pre ++ "Regions") e false
      (fun h R s ↦ letI : Host := h; regionsPB R s S (rs h s))
      (fun h R s ↦ letI : Host := h; eachArea (fun r ↦ regionsPB R s S [r]) (rs h s)),
    rodataPremise (pre ++ "RodataSafe") e fun h s ↦ letI : Host := h; ts h s ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)],
    scratchPremise (pre ++ "ScratchPre") e rs,
    panicFreePremise (pre ++ "PanicFree") e S fun h s ↦ letI : Host := h; rs h s ++ s.scratches.regions s.threadCount,
    sharedPremise (pre ++ "SharedApart") e S rs ts ]

/-- `rows`' entry: the packet is RDX, the message's length R8. -/
def bodyPk (s : Stop) : PacketG := packetOf s (s.reg .rdx) (s.reg .r8).toNat

def bodyK (e k : String) (f : PacketG → Bool) : Premise :=
  atStop e k (fun s ↦ f (bodyPk s)) (fun s ↦ (bodyPk s).text) "logN, ρ: the packet's words; msg.length: R8"

/-- The premises of `rows`' entry (`pre.ProverDataAt`, `pre.L0RowsBacking`, the lengths, `PoolReady`, `RtPre`) that the record decides. -/
def bodyPremises (e : String) : List Premise :=
  [ rtPrePremise "pre.RowsPre.RtPre" e libStackW2,
    poolReadyPremise "pre.RowsPre.PoolReady" e,
    atStop e "pre.ProverDataAt.NttAt"
      (fun s ↦ let k := bodyPk s; nttAtB s (ProverAsm.Statement.Commit.off (s.reg .rdx) 72) (k.logN - 6 + k.ρ)) (fun s ↦ (bodyPk s).text)
      "NttAt: the table's buffers are the pointers at p + 80 and p + 104",
    atStop e "pre.ProverDataAt.UsizeAt"
      (fun s ↦ usizeAtB s (ProverAsm.Statement.Commit.off (s.reg .rdx) 160) (bodyPk s).rw) (fun s ↦ (bodyPk s).text),
    bodyK e "pre.lt" fun k ↦ decide (0 < k.nLanes),
    bodyK e "pre.le" fun k ↦ decide (k.nLanes ≤ k.rw),
    bodyK e "pre.length" fun k ↦ decide (k.len = k.nLanes * 2 ^ (k.logN - 6)),
    atHost e "pre.L0RowsBacking.UsizeAt & pre.L0RowsBacking.UsizeAt#2 & pre.L0RowsBacking.Or"
      (fun h s ↦ letI : Host := h; let k := bodyPk s
        l0BackingB s (s.reg .rdx) s.threadCount (k.logN - 6 + k.ρ) k.ρ k.rw k.nLanes) (fun _ s ↦ (bodyPk s).text) ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
