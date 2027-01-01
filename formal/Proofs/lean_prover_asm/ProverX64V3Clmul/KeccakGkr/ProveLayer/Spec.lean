module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Run
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc
public import ProverX64V3Clmul.KeccakGkr.Prove.Claim
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Contract
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Contract
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Mle.EqTab.Contract
public import ProverX64V3Clmul.Mle.FillDbl.Contract
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Model.End.Layer
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartVec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartMap
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsVec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsVec2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockVec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockMap
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockBox

/-!
# `prove_layer`'s theorem: its statement (x86-64)

`proveLayer_spec` proves `ProveLayerSpec rt N X ProverAsm.Model.End.keccakLayerW` (the amended
contract `Witness::prove`'s tail takes, `Prove/TailCallees.lean`) of the code placed at `k`, from:

- `LayerCallees rt Sc X`: the contracts of the functions `prove_layer` calls (`Sc` bytes of stack
  for each, below `prove_layer`'s frame): the C library's (`malloc`, `calloc`, `posix_memalign`,
  `free`, `memcpy`, `memset`), the loader's `__tls_get_addr` and its PLT entry, the transcript's
  (`add_scalar`, `duplex`), `eq_table`, `fill_eq_doubling`, `mu_at`,
  `PolyEval::new`, `bind`, `Round::add`, `F64::inv`, `E::mul`, `E::square`, the two `grow_one`s
  (`Vec<F192>`'s, `Vec<[F192; 4]>`'s), `parallel::drain` and the disabled span's drop. A callee
  whose contract may stop is taken in its `SpecOrAlloc` form (`ProveLayer.Alloc`, decision 14(c));
- `LayerJobs k rt Sc Sj X`: the four dispatched closures' statements (`PartStatementAlloc`,
  `Closure1StatementAlloc`, `TableStatementAlloc`, `FoldStatementAlloc`), each for every
  environment and model a site builds, their codes placed, with `Sj` bytes of stack for their
  callees;
- `LayerDrops`: the drop glues `prove_layer` calls on its success paths (the slot vectors and the
  filter-map iterators of the four dispatches' results, a `SkipBlock` box), their codes placed: their
  contracts are proved theorems (`SlotDrop.*.drop_spec`, `DropVec`, `DropMap`, `DropBox`).

`Witness::layer`'s contract is the one `WitLayer.layer_spec` proves of the witness's words
(`WitLayer.WitAt`), in its `SpecOrAlloc` form. `ProveLayerSpec` is a `SpecOrAlloc`: every panic of
`prove_layer` itself is refuted (decision 14(c): its `stopSites` but the calls of
`raw_vec::handle_error`, `Cuts.allocSites`), and a callee's run stops only on an allocation
failure. `ProveLayerGoal` is the statement; the theorem
`proveLayer_spec : ProveLayerGoal` is assembled from the segments (KG-Join).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.KeccakGkr.Prove (ProveLayerSpec SpanDropSpec fillDblSym)
open ProverX64V3Clmul.Mle.FillTab (Disp)

@[expose] public section

/-- `RawVec<[F192; 4]>::grow_one`, `keccak_gkr`'s copy (the local rounds' `[F192; 4]` vector). -/
def f192x4GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_E8grow_oneCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul"

/-- **The contracts of `prove_layer`'s callees**, each with `Sc` bytes of stack. A callee whose
contract is a `SpecOrStop` is taken in its `SpecOrAlloc` form (`ProveLayer.Alloc`): it stops only on
an allocation failure. -/
structure LayerCallees [Host] (rt : Runtime) (Sc : Nat) (X : Disp) : Prop where
  malloc : MallocSpec rt Sc
  calloc : CallocSpec rt Sc
  posixMemalign : PosixMemalignSpec rt Sc
  free : FreeSpec rt Sc
  memcpy : MemcpySpec Sc
  memset : MemsetSpec Sc
  tls : TlsGetAddrSpec rt Sc (X.tbs 0)
  plt : PltJmp "__tls_get_addr"
  addScalar : AddScalarSpecAlloc rt Sc
  duplex : DuplexSpec
  eqTable : EqTableSpecAlloc rt Sc X
  fillDbl : ∀ r, Spec (Kraken.label! fillDblSym) (ProverX64V3Clmul.Mle.FillDbl.FillDblPre r)
    (ProverX64V3Clmul.Mle.FillDbl.FillDblPost r)
  muAt : MuAtSpecAlloc rt Sc
  polyEval : PolyEvalSpecAlloc rt Sc
  bind : BindSpecAlloc rt Sc
  roundAdd : AddSpecAlloc Sc
  witLayer : ∀ (w : BitVec 64) (V : ProverX64V3Clmul.KeccakGkr.WitLayer.WitV) (bound : Nat),
    LayerSpecAlloc Sc w (ProverX64V3Clmul.KeccakGkr.WitLayer.WitAt w V)
      (ProverX64V3Clmul.KeccakGkr.WitLayer.WitFp w V) bound
      (ProverX64V3Clmul.KeccakGkr.WitLayer.blocksOf V)
  inv : Spec (Kraken.label! ProverX64V3Clmul.Field.F64Inv.entryLabel)
    ProverX64V3Clmul.Field.Inv.InvPre ProverX64V3Clmul.Field.Inv.InvPost
  emul : ProverAsm.Bus.X64.LayoutTables.EMulSpec Sc
  esq : ProverAsm.Bus.X64.LayoutTables.ESquareSpec Sc
  growF192 : GrowOneSpecAlloc ProverX64V3Clmul.KeccakGkr.Layer.Bind.f192GrowOneSym 24 8 rt Sc
  growF192x4 : GrowOneSpecAlloc f192x4GrowOneSym 96 8 rt Sc
  drain : DrainStopsAlloc rt Sc X.cell X.off
  span : SpanDropSpec rt Sc

/-- **The four dispatched closures**, placed, each meeting its statement for every environment and
model, with `Sj` bytes of stack for its own callees and `Sc` for its frame and theirs; their claims
stop only on an allocation failure (`ProveLayer.Alloc`). -/
structure LayerJobs [Host] (rt : Runtime) (Sc Sj : Nat) (X : Disp) : Prop where
  buckets : ∃ kb, Placed ProverX64V3Clmul.KeccakGkr.ProverPartClosure1.code kb ∧
    ∀ E M vt WitInv WitFp Keep,
      PartStatementAlloc kb rt Sc Sj X.tbs X.off E M vt WitInv
        WitFp Keep
  skip : ∃ ks, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.code ks ∧
    ∀ E M vt WitInv WitFp Keep,
      Closure1StatementAlloc ks rt Sc Sj X.tbs X.off E M vt WitInv WitFp
        Keep
  tables : ∃ kt, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1.code kt ∧
    ∀ E T slots dst W P R vt Keep,
      TableStatementAlloc kt rt Sc Sj X.tbs X.off E T slots dst
        W P R vt Keep
  folds : ∃ kf, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12.code kf ∧
    ∀ E T slots dst W P R vt Keep,
      FoldStatementAlloc kf rt Sc Sj X.tbs X.off E T slots dst
        W P R vt Keep

/-- **The drop glues `prove_layer` calls**, placed: their contracts are proved theorems. -/
structure LayerDrops [Host] : Prop where
  partVec : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverPartVec.code k
  partMap : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverPartMap.code k
  sumsVec : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsVec.code k
  sumsVec2 : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverSumsVec2.code k
  skipVec : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockVec.code k
  skipMap : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockMap.code k
  skipBox : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockBox.code k

/-- **`prove_layer`'s theorem, stated**: placed at `k` in a host whose steps keep the direction
flag, with `N` bytes of stack (`ProveLayerPre` asks `proveLayerFrame ≤ N`: the frame's `74552`
and `32768` more, of which the callees take `Sc`), its callees', jobs' and drops' contracts, the
code meets `ProveLayerSpec` for the model's layer `keccakLayerW`. -/
def ProveLayerGoal [Host] : Prop :=
  ∀ (k : Nat) (rt : Runtime) (N Sc Sj : Nat) (X : Disp),
    Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k → DfKept →
    Sc ≤ 32768 → LayerCallees rt Sc X → LayerJobs rt Sc Sj X → LayerDrops →
    ProveLayerSpec rt N X ProverAsm.Model.End.keccakLayerW

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
