module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.L0
public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore

/-!
# The keyed checks of C4.08's L0 handoff and of `rows`' entry

The ghosts are read off the packet (`L0.lean`): at the group return (`l0Pk`) the packet is the frame at `rsp + 1504`, the message's length the frame word at
`560`, its pointer the word at `664`, the group's `Vec<usize>` at `336` (capacity at `336`, pointer at `344`, length at `352`); at `rows`' entry (`bodyPk`)
the packet is RDX and the length R8. That length is the `rows` call's message, `w` for a `Nothing` codeword (tag `2`) and else empty (`L0RowsMsg`);
the committed witness `w` is a ghost, with a value only for tag `2` (`L0.lean`). The ghost `qs` (the queries) and the `group` positions
`l0Positions logN ρ w qs` come from the Merkle tree's
group function, which no row evaluates: their premises (`qs ≠ []`, `q < 2 ^ N`, `VecUsizesAt`) stay `not checked`, and so does `ProverDataAt` (its
`CutTreeAt` needs the tree's digests of the committed word, and its `CodewordAt` of tag `0` or `1` the codeword's rows).

`S` is `libStackW2`, so the handoff's `S + 8` is `libStackW2 + 8`; `RtPre`, `PoolReady`, `RodataSafe`, `ScratchPre`, `PanicFree`, `SharedApart` and
`RegionsRo` are the pool checks of `PoolKit.lean` on `Stop.σP`; a failing `RegionsRo` names the overlapping areas (the linker merges
three of `run_layers`' tables into one 32-byte constant, which `Regions` over the tables would refuse). `rowsCallsPremises` keys `RowsCalls`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Statement.X64 (proverFunctions proverFunctionsMore)

@[expose] public section

/-- The word `o` bytes above RSP. -/
def frameW (s : Stop) (o : Nat) : BitVec 64 := s.reg .rsp + BitVec.ofNat 64 o

/-- The L0 handoff's packet: the frame at `1504`, the message's length the frame word at `560`. -/
def l0Pk (s : Stop) : PacketG := packetOf s (frameW s 1504) (wordVal s (frameW s 560) 8)

def l0StackPtr (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (frameW s 664) 8)

def l0GroupPtr (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (frameW s 344) 8)

/-- The heap buffers `b` of the packet's `ProverData`: the table's evaluations and tables, the tree's nodes. -/
def l0Bufs (s : Stop) : DataBufs := ⟨vecPtr s (frameW s 1576), vecPtr s (frameW s 1600), vecPtr s (frameW s 1624)⟩

/-- The regions `rs` of `L0RowsHandoff`, without the tables: the message's only for tag `2`. -/
def l0Rs (s : Stop) : List (BitVec 64 × Nat) :=
  let k := l0Pk s; let b := l0Bufs s; let p := frameW s 1504
  [(frameW s 256, 24), (p, codewordBytes)] ++ (if wordVal s p 8 = 2 then [(l0StackPtr s, 8 * k.len)] else []) ++
    [(l0GroupPtr s, 8 * wordVal s (frameW s 352) 8)] ++
    (codewordBufOf s p).toList ++ nttRegions (frameW s 1576) b.ev b.tb (k.logN - 6 + k.ρ)

def l0Live (s : Stop) : List (BitVec 64 × Nat) := (s.liveBV).getD []

/-- A check on the packet's ghosts at the group return. -/
def l0K (e k : String) (f : PacketG → Bool) : Premise :=
  atStop e k (fun s ↦ f (l0Pk s)) (fun s ↦ (l0Pk s).text) "logN, ρ, msg.length: the packet's words and the frame's"

/-- The premises of `Bundles.RowsCalls rt S0 Sw (sc.tbs 0) cell sc.off` at the stop `e`: `ProverCode` (the functions of both lists
placed), the runtime's contracts (over all states), `RuntimeFits rt S0` (the model's stacks), `cell` the thread's `WORKER_ID`, and
`__cxa_thread_atexit_impl` linked (`CxaThreadAtexitLinked`). -/
def rowsCallsPremises (e : String) : List Premise :=
  let B := "RowsCalls.toCodeAndRuntime"
  contractsOf s!"{B}.contracts" ++ [
    .notChecked s!"{B}.contracts.Contracts.RuntimeFits" "free: rt.budget and S0, the model's stacks: chosen, no run fixes them",
    atHost e s!"{B}.contracts.Contracts.eq_cell" (fun h s ↦ letI : Host := h; mappedAtB s (s.tbs 0 + addrOf workerIdDtpoffLabel) 8)
      (fun h s ↦ letI : Host := h; s!"cell = {(s.tbs 0 + addrOf workerIdDtpoffLabel).toNat} is not mapped") "cell := the thread's WORKER_ID, by the program's DTPOFF",
    atHost e s!"{B}.code" (fun h _ ↦ letI : Host := h; proverFunctions.all (fun F ↦ placedB F.2) && proverFunctionsMore.all fun F ↦ placedB F.2)
      (fun h _ ↦ letI : Host := h
        s!"not placed: {((proverFunctions ++ proverFunctionsMore).filter fun F ↦ !placedB F.2).map (·.1)}")
      s!"{proverFunctions.length} + {proverFunctionsMore.length} functions",
    atHost e "RowsCalls.cxa" (fun h _ ↦ letI : Host := h; decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0))
      fun _ _ ↦ "__cxa_thread_atexit_impl is at 0" ]

/-- A premise on the committed witness `w`, with the verdict of `v` on the packet's ghosts at the stop `e`. -/
def witnessK (e k : String) (pk : Stop → PacketG) (v : PacketG → Verdict) : Premise :=
  { name := k, stops := [e], check := fun c ↦ c.at e fun s ↦ (v (pk s), s!"w: {(pk s).text}") }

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
    witnessK e (pre ++ "lt") l0Pk PacketG.ltV,
    witnessK e (pre ++ "le#5") l0Pk PacketG.leV,
    witnessK e (pre ++ "length") l0Pk PacketG.lengthV,
    atHost e (pre ++ "L0RowsBacking")
      (fun h s ↦ letI : Host := h; let k := l0Pk s
        l0BackingB s (frameW s 1504) s.threadCount (k.logN - 6 + k.ρ) k.ρ k.rw k.nLanes) (fun _ s ↦ (l0Pk s).text),
    witnessK e (pre ++ "L0RowsMsg") l0Pk PacketG.msgV,
    atStop e (pre ++ "forall#2")
      (fun s ↦ !(l0Pk s).kept ||
        (ksAtB s (l0StackPtr s) (ksOf s (l0StackPtr s) (l0Pk s).len) &&
          match liveSizeOf s (l0StackPtr s) with | some n => decide (8 * (l0Pk s).len ≤ n) | none => false))
      (fun s ↦ s!"tag {(l0Pk s).tag}, stackPtr {(l0StackPtr s).toNat}, traced size {liveSizeOf s (l0StackPtr s)}, msg.length {(l0Pk s).len}"),
    atStop e (pre ++ "exists")
      (fun s ↦ decide ((l0GroupPtr s, 8 * wordVal s (frameW s 336) 8) ∈ l0Live s))
      (fun s ↦ s!"groupPtr {(l0GroupPtr s).toNat}, cap {wordVal s (frameW s 336) 8}"),
    atStop e (pre ++ "forall#3")
      (fun s ↦ (dataBlocksOf s (l0Bufs s) (frameW s 1504)).all fun blk ↦ decide (blk ∈ l0Live s))
      (fun s ↦ s!"{(dataBlocksOf s (l0Bufs s) (frameW s 1504)).length} blocks"),
    onPool (pre ++ "RegionsRo") e false
      (fun h R s ↦ letI : Host := h; regionsRoB R s S (l0Rs s) (ts h s))
      (fun h R s ↦ letI : Host := h; let us := l0Rs s ++ ts h s
        eachArea (fun r ↦ regionsPB R s S [r]) us ++
          ((us.zipIdx.flatMap fun (a, i) ↦ ((us.zipIdx.filter fun (b, j) ↦ i < j && decide (i < (l0Rs s).length) && !apartB a.1 a.2 b.1 b.2).map
            fun (b, j) ↦ (a, i, b, j))).map
            fun (a, i, b, j) ↦ (s!"areas {i} ({a.1.toNat}, {a.2}) and {j} ({b.1.toNat}, {b.2}) overlap", false))),
    rodataPremise (pre ++ "RodataSafe") e fun h s ↦ letI : Host := h; ts h s ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)],
    scratchPremise (pre ++ "ScratchPre") e rs,
    panicFreePremise (pre ++ "PanicFree") e S fun h s ↦ letI : Host := h; rs h s ++ s.scratches.regions s.threadCount,
    sharedPremise (pre ++ "SharedApart") e S rs ts ]

/-- `rows`' entry: the packet is RDX, the message's length R8. -/
def bodyPk (s : Stop) : PacketG := packetOf s (s.reg .rdx) (s.reg .r8).toNat

def bodyK (e k : String) (f : PacketG → Bool) : Premise :=
  atStop e k (fun s ↦ f (bodyPk s)) (fun s ↦ (bodyPk s).text) "logN, ρ: the packet's words; msg.length: R8"

/-- The premises of `rows`' entry (`pre.ProverDataAt`, `pre.L0RowsBacking`, the lengths, `pre.L0RowsMsg`, `PoolReady`, `RtPre`) that the
record decides. -/
def bodyPremises (e : String) : List Premise :=
  [ rtPrePremise "pre.RowsPre.RtPre" e libStackW2,
    poolReadyPremise "pre.RowsPre.PoolReady" e,
    atStop e "pre.ProverDataAt.NttAt"
      (fun s ↦ let k := bodyPk s; nttAtB s (ProverAsm.Statement.Commit.off (s.reg .rdx) 72) (k.logN - 6 + k.ρ)) (fun s ↦ (bodyPk s).text)
      "NttAt: the table's buffers are the pointers at p + 80 and p + 104",
    atStop e "pre.ProverDataAt.UsizeAt"
      (fun s ↦ let k := bodyPk s; usizeAtB s (ProverAsm.Statement.Commit.off (s.reg .rdx) 160) k.rw && (k.kept || k.rwOk))
      (fun s ↦ (bodyPk s).text),
    witnessK e "pre.lt" bodyPk PacketG.ltV,
    witnessK e "pre.le" bodyPk PacketG.leV,
    witnessK e "pre.length" bodyPk PacketG.lengthV,
    bodyK e "pre.L0RowsMsg.forall" fun _ ↦ true,
    bodyK e "pre.L0RowsMsg.forall#2" fun k ↦ k.kept || decide (k.len = 0),
    atHost e "pre.L0RowsBacking.UsizeAt & pre.L0RowsBacking.UsizeAt#2 & pre.L0RowsBacking.Or"
      (fun h s ↦ letI : Host := h; let k := bodyPk s
        l0BackingB s (s.reg .rdx) s.threadCount (k.logN - 6 + k.ρ) k.ρ k.rw k.nLanes) (fun _ s ↦ (bodyPk s).text) ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
