module

public import ProverAsm.Bus.X64.Table.Jobs.Basic
public import ProverAsm.Contract.Commit.MleEvalTask
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure0Closure0Closure02
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling

/-!
# The job of the tables' claims: its contract

After the rounds, `table_sumcheck::prove` evaluates each column of each table at the table's point, by `map_collect`, one task a column. Task `c` calls
`mle_eval` on column `c` and the point's first `tau` coordinates, and writes the 24 bytes of the value at the output's place `c`.

`EvalsClaims` is the contract, `EvalsShares` what the claims share: nothing. A claim stops only where an allocation of `mle_eval` or of `packed_eq` failed
(`evalsCalls`). Its own bounds check is excluded by the number of tasks. No claim dispatches, for a column of any length: `mle_eval` gives `packed_eq` at most
ten coordinates, so the table that `fill_eq_table` fills has at most `2 ^ 10` entries, and it dispatches from `2 ^ 16`. So the contract has no bound on
`tau` but `mle_eval`'s own.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Commit.MleEvalPar (mleEvalTables mleValue)

@[expose] public section

/-- **The job's memory and values.** The environment `data` holds `w`; `w`'s words are `o`, the word that holds the output `out`, and `clo`, the closure's
environment: the columns' slice, the point `chiP` and its length `tau`. -/
structure EvalsJob where
  data : BitVec 64
  w : BitVec 64
  o : BitVec 64
  clo : BitVec 64
  out : BitVec 64
  slice : BitVec 64
  /-- Column `c`'s words. -/
  colP : Nat → BitVec 64
  chiP : BitVec 64
  cols : List (List K)
  /-- The table's point: the first `tau` challenges. -/
  point : List E

namespace EvalsJob

/-- The words that the trampoline reads. -/
def chain (y : EvalsJob) : Chain :=
  [(y.data, [y.w.toNat]), (y.w, [y.o.toNat, y.clo.toNat]), (y.o, [y.out.toNat]), (y.clo, [y.slice.toNat, y.cols.length, y.chiP.toNat, y.point.length]),
    (y.slice, (y.cols.zipIdx).flatMap fun c ↦ [(y.colP c.2).toNat, c.1.length])]

/-- What the claims read and none writes: the words, the columns, the point, and the constants of `mle_eval` and its callees. -/
def objs [Kraken.Labels] (y : EvalsJob) : List (BitVec 64 × Nat) :=
  y.chain.regions ++ (y.chiP, 24 * y.point.length) :: (y.cols.zipIdx.map fun c ↦ (y.colP c.2, 8 * c.1.length)) ++ tableRegions mleEvalTables

/-- The place of column `c`'s value. -/
def outA (y : EvalsJob) (c : Nat) : BitVec 64 := off y.out (24 * c)

/-- What claim `c` writes: its tasks' places in the output. -/
def own (y : EvalsJob) (c : Claim) (q : BitVec 64) : Prop := ∃ t ∈ tasksOf c, InRange (y.outA t) 24 q

/-- What claim `c` leaves: no block, and its columns' multilinears at the point. -/
def Q (y : EvalsJob) (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  bs = [] ∧ ∀ t ∈ tasksOf c, BytesAt d (y.outA t) (mleValue (y.cols.getD t []) y.point).toBytes

/-- **The job's memory `e` at the dispatch's start.** -/
structure In [Kraken.Labels] (y : EvalsJob) (e : DataMem) : Prop where
  words : y.chain.At e
  cols : ∀ c (h : c < y.cols.length), KsAt e (y.colP c) y.cols[c]
  colLen : ∀ c ∈ y.cols, c.length = 2 ^ y.point.length
  point : EsAt e y.chiP y.point
  pointLen : y.point.length ≤ 63
  const : ∀ t ∈ mleEvalTables, TableDataAt e t
  outEnd : NoWrap y.out (24 * y.cols.length)

end EvalsJob

/-- The trampoline's frame: six registers, the value's 24 bytes and the return address. -/
abbrev evalsFrame : Nat := 80

/-- The stack of `mle_eval` besides the runtime's. -/
abbrev mleFrame : Nat := 464

/-- **The calls of a claim that may fail**: `mle_eval`'s two `malloc`s, of the rows' values and of a short point's table, and `packed_eq`'s `malloc` and
`posix_memalign`. -/
def evalsCalls [Host] (km kp : Nat) : List LibSite :=
  [.c "malloc" (Host.addrOf (km + 48)) VecExit, .c "malloc" (Host.addrOf (km + 178)) VecExit, .c "malloc" (Host.addrOf (kp + 14)) VecExit,
    ⟨"posix_memalign", Host.addrOf (kp + 34), fun a ↦ a.setWidth 32 ≠ 0, VecExit, fun _ _ ↦ True⟩]

/-- **The runtime's GOT slots, for claims that allocate**: pairwise apart, and off the job's bytes `J`. -/
def GotClear [Kraken.Labels] (J : BitVec 64 → Prop) : Prop :=
  runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) ∧ ∀ q, J q → GotApart q 1

/-- **The claims' job**: each claim writes its columns' values at the point, or stops where an allocation failed. Claim `c` has at most `N c` segment ends. -/
def EvalsClaims [Host] (k km kp kl kf kd : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code k → NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km →
  NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl →
  NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
  NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    ∀ (y : EvalsJob) (rt : Runtime) (S S' T : Nat) (tbs : Nat → BitVec 64) (job : Job) (cell : BitVec 64) (J : BitVec 64 → Prop) (e : DataMem)
      (stp : MachineState → Prop),
      (∀ st, ClaimNull (evalsCalls km kp) st → stp st) → Entered rt k job y.data y.cols.length (evalsFrame + mleFrame) S S' → y.In e →
      Places T job.tasks J y.objs (fun _ _ ↦ False) y.own → GotClear J →
        ∃ N, ClaimRunSlots rt S T tbs False job cell J Slots.none (fun _ ↦ InRegions y.objs) y.own y.Q N stp e

/-- **The claims share nothing.** -/
def EvalsShares [Host] : Prop :=
  ∀ (y : EvalsJob) (T : Nat) (J : BitVec 64 → Prop) (e : DataMem), y.In e → Places T y.cols.length J y.objs (fun _ _ ↦ False) y.own →
    SlotUse T y.cols.length J Slots.none (fun _ ↦ InRegions y.objs) y.own y.Q e

end

end ProverAsm.Bus.X64.Table
