module

public import ProverX64V3Clmul.Whir.ChunkWalk.Words
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.StageStop
public import ProverAsm.Model.Whir.StackOpen.ProjectEq
public import ProverAsm.Contract.Whir.Layout
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure0
public import Bridge.ProverX64V3Clmul.Code.Whir.ProjectClosure0
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisFlush
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisProjectionProjection
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc

/-!
# `Terms::project`: the job

`parallel::map_collect(n_lanes * n_ranges, |t| …)` in `Terms::project` (`crates/prover/pcs/src/stack_open/basis.rs`): task `t` takes lane `t / n_ranges` and its range
`t % n_ranges` of blocks, and returns the row `Vec<F192>` of the range's projection onto the terms.

- `partRow`: the row of a task, as the model has it; `project_parts`: `Terms.project` adds these rows up.
- `Lay`: where a claim finds its data, `objs` and `blks` all the memory that it reads, as words at an address and as bytes at an address. `Shape`: what the code needs of the
  terms and of the cut into ranges, so that it does not panic.
- `RowsAt`: what a claim leaves: for each task the `Vec` of its row at the task's place in the output, and the row's block, which the claim keeps.
- `projCalls`: the six allocations, whose refusals are the claim's only stops. `ProjectClaims`: what is to prove.
-/

namespace ProverX64V3Clmul.Whir.Project

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Pattern Ring Projection blockOf)
open ProverAsm.Contract.Whir (pairs8 nibbleTables)

@[expose] public section

/-- The model's terms. -/
abbrev Tms := ProverAsm.Model.Whir.StackOpen.Terms

/-! ## A task's row -/

/-- The blocks of task `t` begin and end here, of `nB` blocks a lane, `per` a range, `nR` ranges. -/
def bLo (per nR t : Nat) : Nat := t % nR * per
def bHi (nB per nR t : Nat) : Nat := min ((t % nR + 1) * per) nB

/-- The words of task `t`. -/
def taskWords (T : Tms) (stack : Array K) (per nR t : Nat) : Array K :=
  stack.extract (t / nR * 2 ^ T.laneVars + (bLo per nR t <<< T.lowVars)) (t / nR * 2 ^ T.laneVars + (bHi T.nBlocks per nR t <<< T.lowVars))

/-- Its repeat tags: none, where the terms have none. -/
def taskReps (T : Tms) (per nR t : Nat) : Array Bool :=
  if t / nR * T.nBlocks + bHi T.nBlocks per nR t ≤ T.repeats.size then
    T.repeats.extract (t / nR * T.nBlocks + bLo per nR t) (t / nR * T.nBlocks + bHi T.nBlocks per nR t) else #[]

/-- **The row of task `t`**. -/
def partRow (T : Tms) (stack : Array K) (per nR t : Nat) : Array E :=
  ((Projection.new T (bLo per nR t) (bHi T.nBlocks per nR t - bLo per nR t)).feed T (taskWords T stack per nR t) (taskReps T per nR t)).finish T
    (Array.replicate T.nTerms 0)

/-! ## The job's memory -/

/-- **Where a claim finds its data.** `e` holds the address of the trampoline's closure `clo`: the output's word `bp` and the closure `f`, whose nine words are the addresses of the
number of ranges, of `per`, of the number of blocks, the stack's words and their number, the addresses of the words of a lane, of `low_vars`, of the `Terms`, of the
number of terms. Then the buffers of the `Terms` and of each pattern, and those of the only ring. -/
structure Lay where
  e : BitVec 64
  clo : BitVec 64
  bp : BitVec 64
  f : BitVec 64
  nrp : BitVec 64
  perp : BitVec 64
  nbp : BitVec 64
  lbp : BitVec 64
  lowp : BitVec 64
  ntp : BitVec 64
  tp : BitVec 64
  sp : BitVec 64
  gp : BitVec 64
  rgp : BitVec 64
  pp : BitVec 64
  rp : BitVec 64
  repp : BitVec 64
  cps : Nat → BitVec 64
  wps : Nat → BitVec 64
  acs : Nat → BitVec 64
  ehp : BitVec 64
  nibp : BitVec 64
  buf : BitVec 64
  T : Tms
  stack : Array K
  per : Nat
  nR : Nat
  n : Nat

namespace Lay
variable (y : Lay)

def P : Nat := y.T.patterns.length
def pat (i : Nat) : Pattern := y.T.patterns.getD i default
def ring : Ring := y.T.rings.getD 0 default
def nT : Nat := y.T.nTerms

/-- The row of task `t`, and its place in the output. -/
def row (t : Nat) : Array E := partRow y.T y.stack y.per y.nR t
def outA (t : Nat) : BitVec 64 := y.buf + BitVec.ofNat 64 (24 * t)

/-- **The words that a claim reads**: addresses, and the words from each on. -/
def objs : List (BitVec 64 × List Nat) :=
  [(y.e, [y.clo.toNat]), (y.clo, [y.bp.toNat, y.f.toNat]), (y.bp, [y.buf.toNat]),
    (y.f, [y.nrp.toNat, y.perp.toNat, y.nbp.toNat, y.sp.toNat, y.stack.size, y.lbp.toNat, y.lowp.toNat, y.tp.toNat, y.ntp.toNat]), (y.nrp, [y.nR]), (y.perp, [y.per]),
    (y.nbp, [y.T.nBlocks]), (y.lbp, [2 ^ y.T.laneVars]), (y.lowp, [y.T.lowVars]), (y.ntp, [y.nT]), (y.tp + BitVec.ofNat 64 8, [y.gp.toNat, y.T.gamma.size]),
    (y.tp + BitVec.ofNat 64 32, [y.rgp.toNat, y.T.ranges.length]), (y.tp + BitVec.ofNat 64 56, [y.pp.toNat, y.P]), (y.tp + BitVec.ofNat 64 80, [y.rp.toNat, 1]),
    (y.tp + BitVec.ofNat 64 104, [y.repp.toNat, y.T.repeats.size]), (y.tp + BitVec.ofNat 64 120, [y.T.laneVars, y.T.lowVars]),
    (y.rgp, y.T.ranges.flatMap fun r ↦ [r.1, r.2]), (y.rp + BitVec.ofNat 64 32, [y.nibp.toNat, 3072, 128]), (y.rp + BitVec.ofNat 64 64, [y.ehp.toNat, y.T.nBlocks]),
    (y.rp + BitVec.ofNat 64 112, [y.ring.first])] ++
  (List.range y.P).flatMap fun i ↦ [(y.pp + BitVec.ofNat 64 (120 * i + 32), [(y.cps i).toNat, (y.pat i).claims.length]),
    (y.pp + BitVec.ofNat 64 (120 * i + 80), [(y.wps i).toNat, 128]), (y.pp + BitVec.ofNat 64 (120 * i + 104), [(y.acs i).toNat, y.T.nBlocks]), (y.cps i, (y.pat i).claims)]

/-- The bytes of tags. -/
def bools (l : List Bool) : List UInt8 := l.map fun b ↦ if b then 1 else 0

/-- **The bytes that a claim reads besides**, without the code's constants. -/
def blks : List (BitVec 64 × List UInt8) :=
  [(y.sp, y.stack.toList.flatMap K.toBytes), (y.gp, y.T.gamma.toList.flatMap E.toBytes), (y.repp, bools y.T.repeats.toList), (y.ehp, y.ring.eHi.toList.flatMap E.toBytes),
    (y.nibp, nibbleTables y.ring.fold)] ++
  (List.range y.P).flatMap fun i ↦ [(y.wps i, pairs8 (y.pat i).low), (y.acs i, bools (y.pat i).active.toList)]

end Lay

/-- The reduction's table, and four bytes that a shuffle clears. -/
def red16 : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]
def x4 : List UInt8 := [128, 128, 128, 128]

/-- **The constants of the two functions**: label, bytes, alignment. -/
def consts : List (Label × List UInt8 × Nat) :=
  [(".LCPI664_0", red16, 16),
    (".LCPI664_1", x4 ++ [0, 8] ++ x4 ++ [128, 128, 1, 9] ++ x4 ++ x4 ++ [18, 26] ++ x4 ++ [128, 128, 19, 27], 32),
    (".LCPI664_2", x4 ++ [128, 128, 0, 8] ++ x4 ++ [128, 128, 1, 9] ++ x4 ++ [18, 26, 128, 128] ++ x4 ++ [19, 27, 128, 128], 32),
    (".LCPI664_3", [0, 8, 128, 128] ++ x4 ++ [1, 9, 128, 128] ++ x4 ++ [128, 128, 18, 26] ++ x4 ++ [128, 128, 19, 27] ++ x4, 32),
    (".LCPI664_4", [128, 128, 0, 8] ++ x4 ++ [128, 128, 1, 9] ++ x4 ++ [18, 26, 128, 128] ++ x4 ++ [19, 27, 128, 128] ++ x4, 32),
    (".LCPI664_5", x4 ++ [4, 12] ++ x4 ++ [128, 128, 5, 13] ++ x4 ++ x4 ++ [22, 30] ++ x4 ++ [128, 128, 23, 31], 32),
    (".LCPI664_6", x4 ++ [128, 128, 4, 12] ++ x4 ++ [128, 128, 5, 13] ++ x4 ++ [22, 30, 128, 128] ++ x4 ++ [23, 31, 128, 128], 32),
    (".LCPI664_7", [4, 12, 128, 128] ++ x4 ++ [5, 13, 128, 128] ++ x4 ++ [128, 128, 22, 30] ++ x4 ++ [128, 128, 23, 31] ++ x4, 32),
    (".LCPI664_8", [128, 128, 4, 12] ++ x4 ++ [128, 128, 5, 13] ++ x4 ++ [22, 30, 128, 128] ++ x4 ++ [23, 31, 128, 128] ++ x4, 32),
    (".LCPI664_9", [170, 0, 170, 0, 170, 0, 170, 0], 8), (".LCPI664_10", [204, 204, 0, 0, 204, 204, 0, 0], 8), (".LCPI664_11", [240, 240, 240, 240, 0, 0, 0, 0], 8),
    (".LCPI664_13", [15], 1), (".LCPI731_0", red16 ++ red16, 32)]

/-! ## What the code needs -/

/-- **The shape of the data**, for `nL` lanes: a block has `1024` words; the tables of each pattern and of the only ring have the size of a block or of the blocks of a lane;
each claim has its `gamma` and its range; a range of blocks is not empty; and no size overflows. -/
structure Shape (y : Lay) (nL : Nat) : Prop where
  low : y.T.lowVars = 10
  lane : 10 ≤ y.T.laneVars ∧ y.T.laneVars < 64
  tasks : y.n = nL * y.nR
  stack : y.stack.size = nL * 2 ^ y.T.laneVars
  per : 0 < y.per ∧ y.per ≤ y.T.nBlocks
  cuts : 0 < y.nR ∧ (y.nR - 1) * y.per < y.T.nBlocks
  pats : 0 < y.P
  pat : ∀ i < y.P, (y.pat i).low.size = 1024 ∧ (y.pat i).active.size = y.T.nBlocks ∧ ∀ c ∈ (y.pat i).claims, c < y.T.ranges.length
  gamma : y.T.gamma.size = y.T.ranges.length * y.T.nBlocks
  rings : y.T.rings.length = 1
  ring : y.ring.fold.size = 1024 ∧ y.ring.eHi.size = y.T.nBlocks ∧ y.ring.first = y.T.ranges.length
  small : y.T.nBlocks * y.P < 2 ^ 58 ∧ y.T.ranges.length < 2 ^ 58

section
variable [Kraken.Labels]

/-- The regions of bytes that a claim reads, the constants with them. -/
def Lay.regs (y : Lay) : List (BitVec 64 × List UInt8) := y.blks ++ consts.map fun c ↦ (addrOf c.1, c.2.1)

/-- The bytes that a claim reads. -/
def Lay.Rd (y : Lay) (q : BitVec 64) : Prop := (∃ o ∈ y.objs, InRange o.1 (8 * o.2.length) q) ∨ ∃ b ∈ y.regs, InRange b.1 b.2.length q

/-- **The job's memory in `d`**. -/
structure Lay.In (y : Lay) (d : DataMem) : Prop where
  objs : ∀ o ∈ y.objs, NoWrap o.1 (8 * o.2.length) ∧ ∀ i < o.2.length, WordAt d (o.1 + BitVec.ofNat 64 (8 * i)) 8 (o.2.getD i 0)
  regs : ∀ b ∈ y.regs, NoWrap b.1 b.2.length ∧ BytesAt d b.1 b.2
  aligned : ∀ c ∈ consts, (addrOf c.1).toNat % c.2.2 = 0

end

/-! ## What a claim leaves -/

/-- **A `Vec<F192>` of the row `r`** at `a`, its buffer `p` as large as its elements. -/
def RowAt (d : DataMem) (a p : BitVec 64) (r : Array E) : Prop :=
  WordAt d (a + BitVec.ofNat 64 0) 8 r.size ∧ WordAt d (a + BitVec.ofNat 64 8) 8 p.toNat ∧ WordAt d (a + BitVec.ofNat 64 16) 8 r.size ∧
    ∀ i < 24 * r.size, d.get? (p + BitVec.ofNat 64 i) = some ((r.getD (i / 24) 0).toBytes.getD (i % 24) 0)

/-- The blocks of the rows of `n` tasks from `s`, whose places `pn` says, the newest first. -/
def Lay.blocks (y : Lay) (pn : Nat → BitVec 64) (s : Nat) : Nat → List (BitVec 64 × Nat)
  | 0 => []
  | n + 1 => (pn (s + n), 24 * y.nT) :: y.blocks pn s n

/-- **The tasks `s` to `s + n - 1` have their rows in the output**, with the blocks `bs`. -/
def RowsAt (y : Lay) (s n : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ pn, bs = y.blocks pn s n ∧ (∀ u < n, RowAt d (y.outA (s + u)) (pn (s + u)) (y.row (s + u))) ∧ ∀ b ∈ bs, b.1 ≠ 0 ∧ NoWrap b.1 b.2

/-- The bytes that a claim writes: its tasks' places in the output. -/
def outW (y : Lay) (c : Claim) (q : BitVec 64) : Prop := ∃ t, c.start ≤ t ∧ t < c.stop ∧ InRange (y.outA t) 24 q

def rowsQ (y : Lay) (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop := RowsAt y c.start (c.stop - c.start) bs d

/-! ## The claim -/

/-- **The calls whose refusals are the claim's only stops**: the dots, the sums, the pending dots, folds and masses of the projection, and the row (`__rust_alloc`, which jumps to
`malloc`), in the closure placed at `k`. -/
def projCalls [Host] (k : Nat) : List LibSite :=
  [104, 191, 217, 289, 299, 4033].map fun i ↦ .c "malloc" (Host.addrOf (k + i)) VecExit

/-- The stack of a claim: the trampoline's `80` bytes, the closure's `11984`, `flush`'s `1904`, each with the return address of its calls, and the runtime's. -/
def frames : Nat := 80 + 11984 + 1904

/-- **The job's memory at the dispatch's start** `e`, and where it lies: `J` the job's bytes. -/
structure JobIn [Host] (kt : Nat) (y : Lay) (rt : Runtime) (S : Nat) (job : Job) (J : BitVec 64 → Prop) (e : DataMem) : Prop where
  data : job.data = y.e
  entry : job.entry = Host.addrOf (kt + 0)
  tasks : job.tasks = y.n
  room : frames + rt.budget ≤ S
  lay : y.In e
  shape : ∃ nL, Shape y nL
  outNw : NoWrap y.buf (24 * y.n)
  read : ∀ q, y.Rd q → J q ∧ ∀ t < y.n, ¬ InRange (y.outA t) 24 q
  out : ∀ t < y.n, ∀ q, InRange (y.outA t) 24 q → J q ∧ ¬ HeapGot q

/-- The segment ends of a claim: six allocations and five calls of `free` a task. -/
def ends (c : Claim) : Nat := 11 * (c.stop - c.start)

/-- **To prove: each claim's confined walk.** It writes its tasks' places in the output and keeps the block of each row; only a refused allocation stops it. -/
def ProjectClaims [Host] : Prop :=
  ∀ kt kp kf kd ka, Placed BasisTermsClosure0.code kt → Placed ProjectClosure0.code kp → Placed BasisFlush.code kf → Placed BasisProjectionProjection.code kd →
    Placed Isa.RustcRustAlloc.code ka → ∀ stp : MachineState → Prop, (∀ s, ClaimNull (projCalls kp) s → stp s) →
      ∀ y rt S T tbs job cell J e, JobIn kt y rt S job J e →
        ClaimRunSlots rt S T tbs False job cell J Slots.none (fun _ ↦ y.Rd) (outW y) (rowsQ y) ends stp e

end

public section

/-- **`Terms.project` adds up the tasks' rows**: the row of task `t` into that of its lane. -/
theorem project_parts (T : Tms) (threads : Nat) (stack : Array K) : ∃ per nR, 0 < per ∧ per ≤ T.nBlocks ∧ nR = (T.nBlocks + per - 1) / per ∧
    T.project threads stack = (((List.range (stack.size / 2 ^ T.laneVars * nR)).map (partRow T stack per nR)).zipIdx.foldl (fun acc pt ↦
      (List.range T.nTerms).foldl (fun acc j ↦ acc.modify (pt.2 / nR * T.nTerms + j) (· + pt.1.getD j 0)) acc)
      (Array.replicate (stack.size / 2 ^ T.laneVars * T.nTerms) 0)) := by
  have hB : 0 < T.nBlocks := Nat.two_pow_pos _
  refine ⟨_, _, ?_, ?_, rfl, rfl⟩
  · have : 0 < min ProverAsm.Model.Whir.StackOpen.sweep T.nBlocks := by unfold ProverAsm.Model.Whir.StackOpen.sweep; omega
    exact Nat.lt_of_lt_of_le this (Nat.le_max_right _ _)
  · exact Nat.max_le.2 ⟨Nat.div_le_self _ _, Nat.min_le_right _ _⟩

/-- The ranges of `per` blocks: the last one is not empty. -/
theorem cuts_of {nB per nR : Nat} (hB : 0 < nB) (hp : 0 < per) (h : nR = (nB + per - 1) / per) : 0 < nR ∧ (nR - 1) * per < nB := by
  subst h
  have h1 : 0 < (nB + per - 1) / per := Nat.div_pos (by omega) hp
  refine ⟨h1, ?_⟩
  have := Nat.div_mul_le_self (nB + per - 1) per
  rw [Nat.sub_mul, Nat.one_mul]
  have h2 : per ≤ (nB + per - 1) / per * per := Nat.le_mul_of_pos_left _ h1
  omega

#guard_axioms project_parts

end

end ProverX64V3Clmul.Whir.Project
