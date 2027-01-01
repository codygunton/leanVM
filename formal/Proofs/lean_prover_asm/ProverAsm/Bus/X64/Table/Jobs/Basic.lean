module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.FieldE.X8
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.ClaimEnds
public import ProverAsm.Runtime.Sites.BusTable

/-!
# What the contracts of `table_sumcheck::prove`'s three jobs share

`table_sumcheck::prove` publishes three jobs (`tableVtables`' first three entries): `expand`'s and `fold_and_message`'s
`map_reduce_chunks_mut` (`Expand.lean`, `Fold.lean`), and the claims' `map_collect` (`Evals.lean`). Each contract is
`ClaimRunSlots`: the confined walk of every claim, from the memory `e` of the dispatch's start, to the claim's return or to a
stop. This file has the parts that they share:

- `Chain`: the words that the trampoline reads on its way to the data, object by object;
- `Places`: where the job's bytes lie: what the claims read (`objs`), the workers' slots and the claims' own outputs;
- `Entered`: the job's entry, its environment, its tasks, and the room on a claim's stack;
- `Prod8At`, `SplatsAt`: an accumulator of unreduced products, and a linear form with its coefficients in eight lanes.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table

@[expose] public section

/-! ## Values -/

/-- The 384 bytes of a `Prod8`: each half the partial products of its even lanes, then those of its odd lanes. -/
def prodBytes (p : FieldE.Prod8) : List UInt8 :=
  (List.finRange 2).flatMap fun h ↦ regBytes (p.half h).even ++ regBytes (p.half h).odd

/-- The 384 bytes at `a` hold a `Prod8` whose eight lanes reduce to `v`. The bits are not fixed: two claims' partial
products add in the order in which the worker meets them. -/
def Prod8At (d : DataMem) (a : BitVec 64) (v : Vec8) : Prop :=
  ∃ p : FieldE.Prod8, BytesAt d a (prodBytes p) ∧ ∀ l : Fin 8, p.get l = v l.val

/-- **A linear form with its coefficients in eight lanes**, `splat`'s `Vec<(usize, F192x8)>`, in the buffer at `p`: 256 bytes
a term, the column at `0`, the eight lanes at `64`. -/
def SplatsAt (d : DataMem) (p : BitVec 64) (l : Lin) : Prop :=
  ∀ i (h : i < l.length), UsizeAt d (off p (256 * i)) l[i].1 ∧ X8At d (off p (256 * i + 64)) fun _ ↦ l[i].2

/-! ## The pointer chain -/

/-- Objects of 8-byte words: each its address and its words. -/
abbrev Chain := List (BitVec 64 × List Nat)

/-- The chain in memory. -/
def Chain.At (o : Chain) (d : DataMem) : Prop :=
  ∀ x ∈ o, ∀ i (h : i < x.2.length), WordAt d (off x.1 (8 * i)) 8 x.2[i]

/-- The chain's regions. -/
def Chain.regions (o : Chain) : List (BitVec 64 × Nat) := o.map fun x ↦ (x.1, 8 * x.2.length)

/-! ## The bytes -/

/-- The tasks of a claim, in order. -/
def tasksOf (c : Claim) : List Nat := List.range' c.start (c.stop - c.start)

/-- **Where the job's bytes lie**: `objs` what the claims read, `V w` worker `w`'s slot, `P c` the output of claim `c`'s tasks.
All are among the job's bytes `J`. The claims write only slots and outputs, so these are apart from what any claim reads, from
each other and from the runtime's GOT slots. Two objects that are only read may share bytes: the linker merges equal constants,
and a column may be used twice. -/
structure Places [Kraken.Labels] (T n : Nat) (J : BitVec 64 → Prop) (objs : List (BitVec 64 × Nat)) (V : Nat → BitVec 64 → Prop)
    (P : Claim → BitVec 64 → Prop) : Prop where
  noWrap : ∀ r ∈ objs, NoWrap r.1 r.2
  read : ∀ q, InRegions objs q → J q
  slot : ∀ w < T, ∀ q, V w q → J q ∧ ¬ HeapGot q ∧ ¬ InRegions objs q
  own : ∀ c, ClaimOf T n c → ∀ q, P c q → J q ∧ ¬ HeapGot q ∧ ¬ InRegions objs q ∧ ∀ w < T, ¬ V w q

/-- **The job at the code placed at `k`**: its environment `data`, its `tasks`; a claim has `S` bytes of stack, `frame` for the
trampoline and `S'` for what it calls, at least the runtime's budget. -/
structure Entered [Host] (rt : Runtime) (k : Nat) (job : Job) (data : BitVec 64) (tasks frame S S' : Nat) : Prop where
  data : job.data = data
  entry : job.entry = Host.addrOf (k + 0)
  count : job.tasks = tasks
  countLt : tasks < 2 ^ 64
  room : frame + S' ≤ S
  budget : rt.budget ≤ S'

/-- The bytes of `WORKER_ID`'s `tls_index`, through which a claim of `drain_into_slots` finds its worker's number. -/
def workerIdx [Kraken.Labels] : BitVec 64 × Nat := (addrOf workerIdTlsIndexLabel, 16)

end

end ProverAsm.Bus.X64.Table
