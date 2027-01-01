module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Contract
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12

/-!
# `Round::fold`'s pass closure: its contract (x86-64)

`ProverSumsClosure12` is `Round::pass`' claim closure (`Pass.Contract`) as `Round::fold` calls it
(`keccak_gkr/src/prover.rs:622`), its write inlined: row `j` of the task at row `r` of `segment`
is row `v = to.m · segment + r + j` of the layout `to`, `fold_row` (`PowerField::fold_row`, the
AVX2 path, inlined) of the `eq.len()` rows it folds from, rows `u = eq.len() · v + b` of the
layout `from` (`Rows::row`: row `u % from.m` of segment `u / from.m`, from the source table if it
is below `from.live`, else the segment's padding row), weighted by `eq[b]`, `b ≥ 1`, in the power
basis. The write's model (`foldWr`) is the model's `foldRowPortable` on those rows, and it writes
all `n` rows.

The scratch is `()`: the slot's buffer's header is at `0`.

The write's environment (`FoldEnv`): `write` (`fold`'s closure) `[&to.m, &eq, &from, src (pointer,
length), pads (pointer, length), &PowerField]`; `eq` a `Vec<Element>` (`[_, pointer, length]`),
three words an entry; `from` `[m, live]`. The field is the `Round`'s, which `Pass.RoundAt`
already states (`FieldAt`).

`FoldStatement` is what is to be proved: `Pass.PassContract` with this write, from `Round::add`'s
contract (`RoundAdd.AddSpec`) and the C library's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Skip (workerId)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)

@[expose] public section

/-- The write's inputs: the source table's words `src`, the layouts' `to.m`, `from.m`,
`from.live`, the `eq` table's `nE` entries in the power basis (`eqw b k`, word `k` of entry `b`). -/
structure FoldModel where
  src : ℕ → ℕ
  nSrc : Nat
  toM : Nat
  fromM : Nat
  fromLive : Nat
  nE : Nat
  eqw : ℕ → ℕ → ℕ

/-- `Rows::row` of the layout `from` at row `u`: row `u % from.m` of segment `u / from.m`, from the
source table if it is below `from.live`, else the segment's padding row (`pads`). -/
def FoldModel.rowAt (W : FoldModel) (pads : ℕ → ℕ) (u : ℕ) : ℕ → ℕ := fun w ↦
  if u % W.fromM < W.fromLive then W.src ((W.fromLive * (u / W.fromM) + u % W.fromM) * rowWords + w)
  else pads (u / W.fromM * rowWords + w)

/-- **The write's model**: row `j` of the task at row `r` of `segment`, `fold_row` of the rows of
`from` that row `v = to.m · segment + r + j` folds from. -/
def foldWr (F : PowerField) (W : FoldModel) (pads : ℕ → ℕ) (segment r j : ℕ) : ℕ → ℕ :=
  let v := W.toM * segment + r + j
  F.foldRowPortable (fun _ ↦ 0) (W.rowAt pads (W.nE * v)) (W.nE - 1)
    (fun b ↦ (W.rowAt pads (W.nE * v + b + 1), W.eqw (b + 1))) RoundAdd.width

/-- The write's pointer chain (see the module's docstring). -/
structure FoldEnv where
  toP : BitVec 64
  eqV : BitVec 64
  eqs : BitVec 64
  fromP : BitVec 64
  src : BitVec 64

/-- The pass's model with this write: every row written. -/
def FoldModel.pass (W : FoldModel) (P : PassModel) : PassModel :=
  { P with wr := foldWr P.F W P.pads, nWr := fun n ↦ n }

/-- The slots' layout: the buffer's header first. -/
def foldLay (slots dst : BitVec 64) : PassLay := ⟨slots, 0, dst⟩

/-- **The write's bytes**: its pointer chain's words, the `eq` table, the source table. -/
def FoldRd (E : PassEnv) (T : FoldEnv) (W : FoldModel) (p : BitVec 64) : Prop :=
  InRange E.write 64 p ∨ InRange T.toP 8 p ∨ InRange T.eqV 24 p ∨ InRange T.fromP 16 p ∨
    InRange T.eqs (24 * W.nE) p ∨ InRange T.src (8 * W.nSrc) p

/-- **The write's invariant**: its pointer chain, the field the `Round`'s (`R.fp`), the padding
rows the pass's; `eq` two or four entries, the layouts' sizes positive; the `eq` table and the
source table; none wrapping around. -/
def FoldInv (E : PassEnv) (T : FoldEnv) (W : FoldModel) (R : RoundPtrs) (d : DataMem) : Prop :=
  (∀ j < 8, WordAt d (E.write + BitVec.ofNat 64 (8 * j)) 8
    ([T.toP.toNat, T.eqV.toNat, T.fromP.toNat, T.src.toNat, W.nSrc, E.pads.toNat, E.nPads,
      R.fp.toNat].getD j 0)) ∧
    WordAt d T.toP 8 W.toM ∧ WordAt d T.fromP 8 W.fromM ∧ WordAt d (T.fromP + 8#64) 8 W.fromLive ∧
    WordAt d (T.eqV + 8#64) 8 T.eqs.toNat ∧ WordAt d (T.eqV + 16#64) 8 W.nE ∧
    (W.nE = 2 ∨ W.nE = 4) ∧ 0 < W.fromM ∧
    (∀ b < W.nE, ∀ k < 3, WordAt d (T.eqs + BitVec.ofNat 64 (24 * b + 8 * k)) 8 (W.eqw b k)) ∧
    (∀ j < W.nSrc, WordAt d (T.src + BitVec.ofNat 64 (8 * j)) 8 (W.src j)) ∧
    NoWrap E.write 64 ∧ NoWrap T.toP 8 ∧ NoWrap T.eqV 24 ∧ NoWrap T.fromP 16 ∧
    NoWrap T.eqs (24 * W.nE) ∧ NoWrap T.src (8 * W.nSrc) ∧ ∀ p, FoldRd E T W p → (d.get? p).isSome

/-- **The closure's contract**: `Pass.PassContract` with `Round::fold`'s write. -/
def FoldContract [Host] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (E : PassEnv)
    (T : FoldEnv) (slots dst : BitVec 64) (W : FoldModel) (P : PassModel) (R : RoundPtrs)
    (vt : BitVec 64) (Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) : Prop :=
  PassContract rt S tbs off E (foldLay slots dst) (W.pass P) R vt
    (Kraken.label! ProverSumsClosure12.entryLabel) (FoldInv E T W R) (FoldRd E T W) Keep Ready

/-- The closure's frame below its entry's RSP, to its callees' RSP: six pushes (`48`), `1464`
bytes of locals, a call's return address. -/
abbrev foldFrame : Nat := 48 + 1464 + 8

/-- **What is to be proved of the closure**: placed at `k` in a host whose steps keep the direction
flag, with `S` bytes of stack for its frame and `Round::add`'s (`addFrame` and `S'`), the C
library's contracts, the loader's `__tls_get_addr` (called through its procedure linkage table
entry, `PltJmp`) on the dispatcher's block `tbs 0` with `WORKER_ID` at
`E.cell = tbs 0 + WORKER_ID@DTPOFF`, and `Round::add`'s contract, the closure meets its contract.
It calls `calloc`, `memset` and `memcpy`. -/
def FoldStatement [Host] (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : PassEnv) (T : FoldEnv) (slots dst : BitVec 64) (W : FoldModel) (P : PassModel)
    (R : RoundPtrs) (vt : BitVec 64) (Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverSumsClosure12.code k → DfKept → foldFrame + addFrame + S' ≤ S →
    CallocSpec rt S' → MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (workerId ++ "@TLSLD")).toBitVec →
    RoundAdd.AddSpec S' →
    ∀ Ready, FoldContract rt S tbs off E T slots dst W P R vt Keep Ready

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
