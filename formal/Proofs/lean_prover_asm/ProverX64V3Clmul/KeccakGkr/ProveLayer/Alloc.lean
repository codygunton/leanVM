module

public import ProverAsm.Runtime.DrainAlloc
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Contract
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Contract
public import ProverX64V3Clmul.Mle.EqTab.Contract
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew

/-!
# `prove_layer`'s callees, stopping only on an allocation failure (x86-64)

`ProveLayerSpec` is a `SpecOrAlloc` (decision 14(c)): `prove_layer` returns or reaches an
allocation failure's entry (`AtAllocFailure`). Its proof refutes every other stop, its own panics
and its callees'. So it takes each callee whose contract is a `SpecOrStop` in the `SpecOrAlloc`
form: the same precondition and postcondition, the run stopping only on an allocation failure.

The callees whose contract is a `Spec` (they always return: `malloc`, `calloc`, `posix_memalign`,
`free`, `memcpy`, `memset`, `__tls_get_addr`, `duplex`, `fill_eq_doubling`, `F64::inv`, `E::mul`,
`E::square`, the disabled span's drop) keep it.

The forms here, by callee:

- `add_scalar` (`AddScalarSpecAlloc`), `eq_table` (`EqTableSpecAlloc`), `mu_at`
  (`MuAtSpecAlloc`), `PolyEval::new` (`PolyEvalSpecAlloc`), `bind` (`BindSpecAlloc`),
  `Round::add` (`AddSpecAlloc`), `Witness::layer` (`LayerSpecAlloc`): the contract with
  `SpecOrAlloc` for `SpecOrStop`;
- the two `grow_one`s (`GrowOneSpecAlloc`): `GrowOneSpecFor` with `SpecOrAlloc`, the precondition
  with `Layout::array`'s test on the new block (`bytes + align ≤ 2^63`), which excludes the
  `CapacityOverflow` arm of `raw_vec::handle_error` (an internal panic). The capacity is
  `GrowOnePostFor`'s, `max (2 · cap) 4`;
- `parallel::drain`: `DrainStopsAlloc` (`ProverAsm.Runtime.DrainAlloc`);
- the four dispatched closures (`PartStatementAlloc`, `Closure1StatementAlloc`,
  `TableStatementAlloc`, `FoldStatementAlloc`): their statements with the job's contract a
  `JobSpecAlloc` (`DrainAlloc`) and their callees' contracts (`Witness::layer`'s, `Round::add`'s)
  in the forms above.

TEMPORARY: each form is replaced by its callee's own `SpecOrAlloc` contract when the callee's owner
restates it (decision 14(c)); delete it then. No proof unfolds one except to apply it.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Statement (SpecOrAlloc)
open ProverX64V3Clmul.Mle.FillTab (Disp)

@[expose] public section

variable [Host]

/-- `add_scalar`'s contract, stopping only on an allocation failure (the proof's growth). -/
def AddScalarSpecAlloc (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h x, SpecOrAlloc (Kraken.label! addScalarSym)
    (AddScalarPre rt S σ sponge proof openings h x) (AddScalarPost rt S σ sponge proof openings h x)

/-- `eq_table`'s contract, stopping only on an allocation failure. -/
def EqTableSpecAlloc (rt : Runtime) (Sc : Nat) (X : Disp) : Prop :=
  ∀ S σ lines D r, SpecOrAlloc (Kraken.label! ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel)
    (ProverX64V3Clmul.Mle.EqTab.EqTabPre rt S Sc σ X lines D r)
    (ProverX64V3Clmul.Mle.EqTab.EqTabPost rt S σ X lines D r)

/-- `mu_at`'s contract, stopping only on an allocation failure. -/
def MuAtSpecAlloc (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s, SpecOrAlloc (Kraken.Labels.label! ProverX64V3Clmul.KeccakGkr.Layer.MuAt.muAtLabel)
    (ProverX64V3Clmul.KeccakGkr.Layer.MuAt.MuAtPre rt S σ s)
    (ProverX64V3Clmul.KeccakGkr.Layer.MuAt.MuAtPost rt S σ s)

/-- `PolyEval::new`'s contract, stopping only on an allocation failure. -/
def PolyEvalSpecAlloc (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s, SpecOrAlloc (Kraken.label! ProverX64V3Clmul.KeccakGkr.PolyEvalNew.entryLabel)
    (ProverX64V3Clmul.KeccakGkr.PolyEval.PolyEvalPre rt S σ s)
    (ProverX64V3Clmul.KeccakGkr.PolyEval.PolyEvalPost rt S σ s)

/-- `bind`'s contract, stopping only on an allocation failure. -/
def BindSpecAlloc (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a sponge proof openings h cs pt hp,
    SpecOrAlloc (Kraken.label! ProverX64V3Clmul.KeccakGkr.Layer.Bind.bindLabel)
      (ProverX64V3Clmul.KeccakGkr.Layer.Bind.BindPre rt S σ a sponge proof openings h cs pt hp)
      (ProverX64V3Clmul.KeccakGkr.Layer.Bind.BindPost rt S σ a sponge proof openings h cs pt hp)

/-- `Round::add`'s contract, stopping only on an allocation failure. -/
def AddSpecAlloc (S : Nat) : Prop :=
  ∀ σ A F tb a c t sums eq,
    SpecOrAlloc (Kraken.label! ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.roundAddLabel)
      (ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.AddPre S σ A F tb a c t sums eq)
      (ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.AddPost S A F tb a c t sums eq)

/-- `Witness::layer`'s contract (`Skip.LayerSpec`), stopping only on an allocation failure: its
`expect` on a missing block is refuted by the block's index below `written`. -/
def LayerSpecAlloc (S : Nat) (wit : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp : BitVec 64 → Prop) (written : Nat) (blocks : ℕ → ℕ → ℕ → BitVec 64) : Prop :=
  SpecOrAlloc (Kraken.label! ProverX64V3Clmul.KeccakGkr.Skip.layerLabel)
    (fun m ↦ StackOk m S ∧ reg m .rdi = wit ∧ (reg m .rdx).toNat < written ∧ WitInv m.dmem ∧
      (∀ p, scratchRet m S p → ¬ WitFp p) ∧ m.df = false)
    (fun m m' ↦ let b := reg m' .rax
      (∀ i < ProverX64V3Clmul.KeccakGkr.Skip.blockWords, WordAt m'.dmem (b + BitVec.ofNat 64 (8 * i)) 8
        (blocks (reg m .rsi).toNat (reg m .rdx).toNat i).toNat) ∧
      NoWrap b (8 * ProverX64V3Clmul.KeccakGkr.Skip.blockWords) ∧
      (∀ i < 8 * ProverX64V3Clmul.KeccakGkr.Skip.blockWords, WitFp (b + BitVec.ofNat 64 i)) ∧
      NoEffectPost S m m' ∧ Kept m.dmem m'.dmem ∧ m'.df = false)

/-- **`grow_one`'s copy `sym`, stopping only on an allocation failure**: `GrowOneSpecFor` with
`SpecOrAlloc`, the precondition with `Layout::array`'s test on the new block of
`max (2 · cap) 4` elements (no `CapacityOverflow`). -/
def GrowOneSpecAlloc (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! sym)
    (fun m ↦ GrowOnePreFor size rt S σ h m ∧ max (2 * h.cap.toNat) 4 * size + align ≤ 2 ^ 63)
    (GrowOnePostFor size align rt S σ h)

/-! ## The dispatched closures -/

section
open ProverX64V3Clmul.KeccakGkr.Layer

/-- `pack_products_buckets`' closure's contract (`Buckets.PartContract`), its claims stopping only
on an allocation failure. -/
def PartContractAlloc (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : Buckets.PartEnv) (M : Buckets.PartModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) : Prop :=
  let J := Buckets.PartJ E M WitFp Keep
  JobSpecAlloc rt S M.T tbs off (Buckets.partJob E M vt) E.cell
    (Buckets.PartInv E M WitInv WitFp Keep) J Ready (Buckets.partEff E M J) (Buckets.PartSame E M J)
    (Buckets.partHeap E M)

/-- `Buckets.PartStatement` with `PartContractAlloc` and `LayerSpecAlloc`. -/
def PartStatementAlloc (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : Buckets.PartEnv) (M : Buckets.PartModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverX64V3Clmul.KeccakGkr.ProverPartClosure1.code k → DfKept → Buckets.partFrame + S' ≤ S →
    CallocSpec rt S' → MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (Skip.workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (Skip.workerId ++ "@TLSLD")).toBitVec →
    LayerSpecAlloc S' E.wit WitInv WitFp M.written M.blocks →
    ProverX64V3Clmul.KeccakGkr.Skip.WitFrame WitInv WitFp →
    ∀ Ready, PartContractAlloc rt S tbs off E M vt WitInv WitFp Keep Ready

/-- `skip_sums`' closure's contract (`Skip.Closure1Contract`), its claims stopping only on an
allocation failure. -/
def Closure1ContractAlloc (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : Skip.SkipEnv) (M : Skip.SkipModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) : Prop :=
  JobSpecAlloc rt S M.T tbs off (Skip.skipJob E M vt) E.cell (Skip.SkipInv E M WitInv WitFp Keep)
    (Skip.SkipJ E M WitFp Keep) Ready (Skip.skipEff E M (Skip.SkipJ E M WitFp Keep))
    (Skip.SkipSame E M (Skip.SkipJ E M WitFp Keep)) (Skip.skipHeap E M)

/-- `Skip.Closure1Statement` with `Closure1ContractAlloc` and `LayerSpecAlloc`. -/
def Closure1StatementAlloc (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (E : Skip.SkipEnv) (M : Skip.SkipModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.code k → DfKept →
    Skip.closure1Frame + S' ≤ S →
    MallocSpec rt S' → CallocSpec rt S' → PosixMemalignSpec rt S' →
    MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (Skip.workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (Skip.workerId ++ "@TLSLD")).toBitVec →
    LayerSpecAlloc S' E.wit WitInv WitFp M.W.written M.blocks → Skip.WitFrame WitInv WitFp →
    ∀ Ready, Closure1ContractAlloc rt S tbs off E M vt WitInv WitFp Keep Ready

/-- A `Round::pass` closure's contract (`Pass.PassContract`), its claims stopping only on an
allocation failure. -/
def PassContractAlloc (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : Pass.PassEnv) (L : Pass.PassLay) (M : Pass.PassModel) (R : Pass.RoundPtrs) (vt : BitVec 64)
    (entry : Int64) (WInv : DataMem → Prop) (WRd Keep : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) : Prop :=
  let J := Pass.PassJ E L M R WRd Keep
  JobSpecAlloc rt S M.T tbs off (Pass.passJob E M vt entry) E.cell
    (Pass.PassInv E L M R WInv WRd Keep) J Ready (Pass.passEff L M J) (Pass.PassSame L M J)
    (Pass.passHeap L M)

/-- `TablePass.TableStatement` with `PassContractAlloc` and `AddSpecAlloc`. -/
def TableStatementAlloc (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : Pass.PassEnv) (T : TablePass.TableEnv) (slots dst : BitVec 64) (W : TablePass.TableModel)
    (P : Pass.PassModel) (R : Pass.RoundPtrs) (vt : BitVec 64) (Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1.code k → DfKept →
    TablePass.tableFrame + RoundAdd.addFrame + S' ≤ S →
    CallocSpec rt S' → MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (Skip.workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (Skip.workerId ++ "@TLSLD")).toBitVec →
    AddSpecAlloc S' →
    ∀ Ready, PassContractAlloc rt S tbs off E (TablePass.tableLay slots dst) (W.pass P) R vt
      (Kraken.label! ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1.entryLabel)
      (TablePass.TableInv E T W) (TablePass.TableRd E T W) Keep Ready

/-- `FoldPass.FoldStatement` with `PassContractAlloc` and `AddSpecAlloc`. -/
def FoldStatementAlloc (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : Pass.PassEnv) (T : FoldPass.FoldEnv) (slots dst : BitVec 64) (W : FoldPass.FoldModel)
    (P : Pass.PassModel) (R : Pass.RoundPtrs) (vt : BitVec 64) (Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12.code k → DfKept →
    FoldPass.foldFrame + RoundAdd.addFrame + S' ≤ S →
    CallocSpec rt S' → MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (Skip.workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (Skip.workerId ++ "@TLSLD")).toBitVec →
    AddSpecAlloc S' →
    ∀ Ready, PassContractAlloc rt S tbs off E (FoldPass.foldLay slots dst) (W.pass P) R vt
      (Kraken.label! ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12.entryLabel)
      (FoldPass.FoldInv E T W R) (FoldPass.FoldRd E T W) Keep Ready

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
