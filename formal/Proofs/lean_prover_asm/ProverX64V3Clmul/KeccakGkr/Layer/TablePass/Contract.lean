module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Contract
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
public import ProverAsm.Model.KeccakGkr.Power.RowMaps
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1

/-!
# `Layer::table`'s pass closure: its contract (x86-64)

`ProverSumsClosure1` is `Round::pass`' claim closure (`Pass.Contract`) as `Layer::table` calls it
(`keccak_gkr/src/prover.rs:412`), its write inlined: for the task at row `r` of `segment`, each
pair of rows `2g, 2g + 1` below `n` is `RowMaps::rows` (`table_maps.rs`, the AVX2 path without
GFNI, inlined) of block `r / 2 + g` of round `rounds[segment]` (`Witness::layer`, inlined), its
two groups. So the write's model (`tableWr`) is `mapRowM` of the `RowMaps`' matrices on the
witness's block (`WitLayer.blocksOf`), and it writes `2 · ⌊n / 2⌋` rows.

The scratch, `|| vec![0u64; if maps { 0 } else { 8 · BITS }]`, is the empty `Vec` on the pinned
tier (`maps`, a byte the closure reads, is `1`): the slot's first three words, then the buffer's
header at `24`.

The write's environment (`TableEnv`): `write` (`table`'s closure) `[&build, &self]`; `build`
`[&row_maps]`; `self` the `Layer`: `[_, rounds, rounds' length, &witness]`; `scratch` `[&maps]`.
`RowMaps` is its matrices, `matrices[t][o]` (`t < 32`, `o < 24`) the 32 bytes of
`nibbleTable (mats t o)` at `768 t + 32 o`.

`TableStatement` is what is to be proved: `Pass.PassContract` with this write, from `Round::add`'s
contract (`RoundAdd.AddSpec`) and the C library's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Skip (workerId)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open LeanVM.Parameters

@[expose] public section

/-! ## `RowMaps::rows` on given matrices -/

/-- `accumulate`'s output byte `o` of position `j` of group `h`, on the matrices `mats`. -/
def outByteM (mats : ℕ → ℕ → ℕ) (block : ℕ → ℕ) (j h o : ℕ) : ℕ :=
  (List.range 32).foldl (fun acc t ↦
    acc ^^^ nibbleProduct (nibbleTable (mats t o)) (groupByte block j h t)) 0

/-- `RowMaps::rows`' row of group `h` on the matrices `mats`: word `k` of position `j` is output
bytes `8k, …, 8k + 7` (`mapRow` at `mats = matrixOf (images F fold)`). -/
def mapRowM (mats : ℕ → ℕ → ℕ) (block : ℕ → ℕ) (h : ℕ) : ℕ → ℕ :=
  setRow (fun _ ↦ 0) RoundAdd.width fun j k ↦
    (List.range 8).foldl (fun w r ↦ w ||| outByteM mats block j h (8 * k + r) <<< (8 * r)) 0

/-- `mapRowM` at `RowMaps::new`'s matrices is the model's `mapRow`. -/
theorem mapRow_eq (F : PowerField) (fold : ℕ → ℕ → ℕ) (block : ℕ → ℕ) (h : ℕ) :
    mapRow F fold block h = mapRowM (matrixOf (images F fold)) block h := rfl

/-! ## The write -/

/-- **The write's model**: row `j` of the task at row `r` of `segment` is group `j % 2` of block
`r / 2 + j / 2` of round `rounds[segment]`. -/
def tableWr (mats : ℕ → ℕ → ℕ) (V : WitLayer.WitV) (rounds : List ℕ) (segment r j : ℕ) : ℕ → ℕ :=
  mapRowM mats (fun i ↦ (WitLayer.blocksOf V (rounds.getD segment 0) (r / 2 + j / 2) i).toNat) (j % 2)

/-- The write's pointer chain (see the module's docstring), and `maps`' byte. -/
structure TableEnv where
  build : BitVec 64
  rowMaps : BitVec 64
  layer : BitVec 64
  rounds : BitVec 64
  wit : BitVec 64
  maps : BitVec 64

/-- The write's inputs: `RowMaps`' matrices, the witness, the layer's rounds. -/
structure TableModel where
  mats : ℕ → ℕ → ℕ
  V : WitLayer.WitV
  rounds : List ℕ

/-- `RowMaps`' bytes: `32 · 24` matrices of `32` bytes. -/
abbrev rowMapsBytes : Nat := 24576

/-- The pass's model with this write: `2 · ⌊n / 2⌋` rows written. -/
def TableModel.pass (W : TableModel) (P : PassModel) : PassModel :=
  { P with wr := tableWr W.mats W.V W.rounds, nWr := fun n ↦ 2 * (n / 2) }

/-- The slots' layout: the scratch's three words, then the buffer's header. -/
def tableLay (slots dst : BitVec 64) : PassLay := ⟨slots, 24, dst⟩

/-- `.LCPI239_1`: the nibble mask `15`, which `vpbroadcastb` reads. -/
def nibbleMask : Label := ".LCPI239_1"

/-- **The write's bytes**: its pointer chain's words, `maps`, `RowMaps`, the rounds, the witness's
(`WitFp`), the nibble mask. -/
def TableRd [Kraken.Labels] (E : PassEnv) (T : TableEnv) (W : TableModel) (p : BitVec 64) : Prop :=
  InRange E.write 16 p ∨ InRange E.scratch 8 p ∨ InRange T.build 8 p ∨ InRange T.layer 32 p ∨
    InRange T.maps 1 p ∨ InRange T.rowMaps rowMapsBytes p ∨ InRange T.rounds (8 * W.rounds.length) p ∨
    WitLayer.WitFp T.wit W.V p ∨ InRange (addrOf nibbleMask) 1 p

/-- **The write's invariant**: its pointer chain, `maps` set, `RowMaps`' matrices' tables, the
rounds, the witness (`WitAt`), the nibble mask; none wrapping around. -/
def TableInv [Kraken.Labels] (E : PassEnv) (T : TableEnv) (W : TableModel) (d : DataMem) : Prop :=
  WordAt d E.write 8 T.build.toNat ∧ WordAt d (E.write + 8#64) 8 T.layer.toNat ∧
    WordAt d E.scratch 8 T.maps.toNat ∧ BytesAt d T.maps [1] ∧
    WordAt d T.build 8 T.rowMaps.toNat ∧
    WordAt d (T.layer + 8#64) 8 T.rounds.toNat ∧ WordAt d (T.layer + 16#64) 8 W.rounds.length ∧
    WordAt d (T.layer + 24#64) 8 T.wit.toNat ∧
    (∀ s < W.rounds.length, WordAt d (T.rounds + BitVec.ofNat 64 (8 * s)) 8 (W.rounds.getD s 0)) ∧
    (∀ t < 32, ∀ o < 24, ∀ i < 32,
      WordAt d (T.rowMaps + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (W.mats t o) i)) ∧
    WitLayer.WitAt T.wit W.V d ∧ BytesAt d (addrOf nibbleMask) [15] ∧
    NoWrap E.write 16 ∧ NoWrap E.scratch 8 ∧ NoWrap T.build 8 ∧ NoWrap T.layer 32 ∧
    NoWrap T.maps 1 ∧ NoWrap T.rowMaps rowMapsBytes ∧ NoWrap T.rounds (8 * W.rounds.length) ∧
    NoWrap (addrOf nibbleMask) 1 ∧ ∀ p, TableRd E T W p → (d.get? p).isSome

/-- **The closure's contract**: `Pass.PassContract` with `Layer::table`'s write. -/
def TableContract [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (E : PassEnv)
    (T : TableEnv) (slots dst : BitVec 64) (W : TableModel) (P : PassModel) (R : RoundPtrs)
    (vt : BitVec 64) (Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) : Prop :=
  PassContract rt S tbs off E (tableLay slots dst) (W.pass P) R vt
    (Kraken.label! ProverSumsClosure1.entryLabel) (TableInv E T W) (TableRd E T W) Keep Ready

/-- The closure's frame below its entry's RSP, to its callees' RSP: six pushes (`48`), at most `24`
bytes dropped by the 32-alignment (RSP is `8` modulo `16` at the entry), `1408` bytes of locals, a
call's return address. -/
abbrev tableFrame : Nat := 48 + 24 + 1408 + 8

/-- **What is to be proved of the closure**: placed at `k` in a host whose steps keep the direction
flag, with `S` bytes of stack for its frame and `Round::add`'s (`addFrame` and `S'`), the C
library's contracts, the loader's `__tls_get_addr` (through its `@PLT` label) on the dispatcher's
block `tbs 0` with `WORKER_ID` at `E.cell = tbs 0 + WORKER_ID@DTPOFF`, and `Round::add`'s contract,
the closure meets its contract. It calls `calloc`, `memset` and `memcpy`; `free` only from its
unwinding paths, which a panic's stop never reaches. -/
def TableStatement [Host] (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : PassEnv) (T : TableEnv) (slots dst : BitVec 64) (W : TableModel) (P : PassModel)
    (R : RoundPtrs) (vt : BitVec 64) (Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverSumsClosure1.code k → DfKept → tableFrame + addFrame + S' ≤ S →
    CallocSpec rt S' → MemsetSpec S' → MemcpySpec S' → TlsGetAddrSpec rt S' (tbs 0) →
    Kraken.label! "__tls_get_addr@PLT" = Kraken.label! "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (workerId ++ "@TLSLD")).toBitVec →
    RoundAdd.AddSpec S' →
    ∀ Ready, TableContract rt S tbs off E T slots dst W P R vt Keep Ready

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
