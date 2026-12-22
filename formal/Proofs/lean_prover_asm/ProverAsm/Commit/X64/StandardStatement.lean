module

public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# `AdditiveNttF64::standard`'s contract, until the statement carries it

`prover-fv/a` states `standard`'s contract (`StandardPre`, `StandardPost`, `StandardSpec` in
`Bridge/ProverAsm/Statement/Commit/X64.lean`, the read-only data's shape in `Statement/Tables.lean`) on the old
Kraken API; this branch's copy of those files does not build. This module copies the definitions `standard`'s
proof needs, on the union Kraken (`Kraken.label!`), verbatim otherwise: `tableAlign` for `standard`'s labels,
`BufAt`, `TableAt`, `TablesAt`, `tableRegions`, `OffStack`, `Regions`, `nttRegions`, `Fresh`, `standardTables`,
`StandardPre`, `StandardPost`, `StandardSpec`. It goes when the union branch carries the statement's.
-/

@[expose] public section

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit LeanVM.Protocol.KeccakHash

/-- The alignment a table's address needs: `32` for the tables the code reads with an aligned 32-byte move
(`.LCPI615_0` to `.LCPI615_12`), `16` for those it reads with an aligned 16-byte move (`.LCPI615_15`,
`.LCPI747_0`), `1` for the others. -/
def tableAlign (l : Label) : Nat :=
  if l ∈ [".LCPI615_0", ".LCPI615_1", ".LCPI615_2", ".LCPI615_3", ".LCPI615_4", ".LCPI615_5", ".LCPI615_6",
      ".LCPI615_7", ".LCPI615_8", ".LCPI615_9", ".LCPI615_10", ".LCPI615_11", ".LCPI615_12"] then 32
  else if l ∈ [".LCPI747_0", ".LCPI615_15"] then 16 else 1

/-- The lowest address of the `n` bytes below RSP. -/
def stackOf (m : MachineData) (n : Nat) : BitVec 64 := rspOf m - BitVec.ofNat 64 n

section
variable [Kraken.Labels]

/-- The `len` bytes from `a` are data memory, do not wrap around, and are apart from the `n` bytes
of stack below RSP and the return address. -/
def BufAt (m : MachineData) (n : Nat) (a : BitVec 64) (len : Nat) : Prop :=
  Mapped m.dmem a len ∧ NoWrap a len ∧ Apart a len (stackOf m n) (n + 8)

/-- The table `t` holds its bytes at its label, apart from the stack, aligned to `tableAlign t.1`. -/
def TableAt (m : MachineData) (n : Nat) (t : Label × List UInt8) : Prop :=
  BytesAt m.dmem (Kraken.label! t.1).toBitVec t.2 ∧ BufAt m n (Kraken.label! t.1).toBitVec t.2.length ∧
    (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- Each table of `ts` holds its bytes at its label, apart from the stack. -/
def TablesAt (m : MachineData) (n : Nat) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, TableAt m n t

/-- The tables' regions: each label's address and its byte count. -/
def tableRegions (ts : List (Label × List UInt8)) : List (BitVec 64 × Nat) :=
  ts.map fun t ↦ ((Kraken.label! t.1).toBitVec, t.2.length)

end

/-- The `n` bytes from `a` do not wrap around and are apart from the `S` bytes below RSP and the return
address. -/
def OffStack (m : MachineData) (S : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- The regions `rs` are pairwise apart, each off the stack, none of the runtime's and apart from its GOT slots
(`GotApart`). -/
def Regions [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  (∀ r ∈ rs, OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2) ∧
    rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- The regions of the table of `standard(dim)` at `p`, its buffers at `ev` and `tb`. -/
def nttRegions (p ev tb : BitVec 64) (dim : Nat) : List (BitVec 64 × Nat) :=
  [(p, nttBytes), (ev, 8 * (nttEvals dim).length), (tb, tableBytes * dim)]

/-- The `n` bytes from `p` were handed out during the call and are live after it: fresh memory the result
owns. -/
def Fresh (S : Nat) (σ σ' : RtState) (m m' : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  Handed S σ σ' (fun _ ↦ False) m m' p n ∧ (p, n) ∈ σ'.live ∧ (p, n) ∉ σ.live

/-- The sixteen bytes `standard` and `F64::inv` read with an aligned 16-byte move (`vmovdqa`): the carry-less
products of the nibbles `0` to `15` by `0x1b`, the reduction of `x^64 + x^4 + x^3 + x + 1`. -/
def nibbleReduceBytes : List UInt8 := [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]

/-- `standard(dim)`'s read-only data, assembly lines 243153 to 243258 and 310878: the powers `2^0` to `2^47` four
a table (`.LCPI615_0` to `.LCPI615_11`) and the lane indices `[0, 1, 2, 3]` (`.LCPI615_12`), 32-byte aligned
(`vmovaps`, `vmovdqa`); the words `1`, `4`, `8`, `12`, `63`, `16` (`.LCPI615_13`, `.LCPI615_14`, `.LCPI615_16` to
`.LCPI615_19`, `vpbroadcastq`); `nibbleReduceBytes` at `.LCPI615_15` and at `F64::inv`'s `.LCPI747_0`, 16-byte
aligned. -/
def standardTables : List (Label × List UInt8) :=
  [(".LCPI615_0", [1, 2, 4, 8].flatMap wordBytes), (".LCPI615_1", [16, 32, 64, 128].flatMap wordBytes),
    (".LCPI615_2", [256, 512, 1024, 2048].flatMap wordBytes),
    (".LCPI615_3", [4096, 8192, 16384, 32768].flatMap wordBytes),
    (".LCPI615_4", [65536, 131072, 262144, 524288].flatMap wordBytes),
    (".LCPI615_5", [1048576, 2097152, 4194304, 8388608].flatMap wordBytes),
    (".LCPI615_6", [16777216, 33554432, 67108864, 134217728].flatMap wordBytes),
    (".LCPI615_7", [268435456, 536870912, 1073741824, 2147483648].flatMap wordBytes),
    (".LCPI615_8", [4294967296, 8589934592, 17179869184, 34359738368].flatMap wordBytes),
    (".LCPI615_9", [68719476736, 137438953472, 274877906944, 549755813888].flatMap wordBytes),
    (".LCPI615_10", [1099511627776, 2199023255552, 4398046511104, 8796093022208].flatMap wordBytes),
    (".LCPI615_11", [17592186044416, 35184372088832, 70368744177664, 140737488355328].flatMap wordBytes),
    (".LCPI615_12", [0, 1, 2, 3].flatMap wordBytes), (".LCPI615_13", wordBytes 1), (".LCPI615_14", wordBytes 4),
    (".LCPI615_16", wordBytes 8), (".LCPI615_17", wordBytes 12), (".LCPI615_18", wordBytes 63),
    (".LCPI615_19", wordBytes 16), (".LCPI615_15", nibbleReduceBytes), (".LCPI747_0", nibbleReduceBytes)]

/-- `standard(dim)`'s entry state, with `S` bytes of stack: the runtime at `σ`, the result's 48 bytes at RDI
mapped, `1 ≤ dim ≤ 63` in RSI; its read-only data at its labels (`standardTables`). The result and the tables are
apart, off the stack and not the runtime's. -/
def StandardPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) nttBytes ∧ TablesAt m S standardTables ∧
    Regions σ m S ((reg m .rdi, nttBytes) :: tableRegions standardTables) ∧
    (reg m .rsi).toNat = dim ∧ 1 ≤ dim ∧ dim ≤ 63

/-- `standard`'s return: the table of `standard(dim)` at the result, its two buffers fresh heap blocks;
memory changed only in the result, the runtime's memory, what was unmapped and the stack. -/
def StandardPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' ev tb, RtPost rt S σ σ' (InRange (reg m .rdi) nttBytes) m m' ∧ KeepsLive σ σ' ∧
    NttAt m'.dmem (reg m .rdi) ev tb dim ∧ Fresh S σ σ' m m' ev (8 * (nttEvals dim).length) ∧
    Fresh S σ σ' m m' tb (tableBytes * dim)

/-- `standard`'s label. -/
def standardLabel : Label :=
  "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8twiddlesNtB2_14AdditiveNttF648standard"

/-- **`standard`'s contract.** -/
def StandardSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ dim, SpecOrStop (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim)

end ProverAsm.Commit.X64
