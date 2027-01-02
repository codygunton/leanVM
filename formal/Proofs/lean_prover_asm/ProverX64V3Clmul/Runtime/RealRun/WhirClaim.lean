module

public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Whir.Chunks.Contract

/-!
# A claim of a `chunks_mut` job of WHIR on a record: the checks

One stop, the trampoline's entry (directive 0). The ghosts are read from it: the chain of pointers from RDI (`chunkEnvOf`), and of each job what its closure reads (`foldLsbAtOf`, `glueAtOf`).

- `chunkParts`: the job's invariant (`ChunkInv`) but for what the closure reads; `chunkClaimParts`: the claim's premises (`ClaimPre`, `GotSeen`, `ClaimOf`) and the job's words in the pool.
- `foldLsbParts`, `glueParts`: what the two closures read (`Src`).

`WhirClaimOf.lean` shows that the checks give the premises of `ChunkJob.ChunksRun`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64 LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks

@[expose] public section

/-- The chain from RDI. -/
def chunkEnvOf (s : Stop) : ChunkEnv :=
  let data := s.reg .rdi; let e := ptrOf s data; let v := ptrOf s (e + 8#64)
  { data, e, cl := ptrOf s e, v, base := ptrOf s v }

/-- The buffer's length, in elements. -/
def chunkLen (s : Stop) : Nat := usizeOf s ((chunkEnvOf s).v + 16#64)

/-- The scalar at `a`. -/
def scalarOf (s : Stop) (a : BitVec 64) : E := (esOf s a 1).getD 0 0

section
variable [Kraken.Labels]

def foldLsbAtOf (s : Stop) : FoldLsbAt :=
  let env := chunkEnvOf s; let u := ptrOf s env.cl
  { env with u, xp := ptrOf s u, rp := ptrOf s (u + 16#64) }

/-- **`fold_lsb`'s job on the record.** -/
def foldLsbOf (s : Stop) : ChunkJob :=
  let A := foldLsbAtOf s
  foldLsbJob A (esOf s A.xp (usizeOf s (A.u + 8#64))) (scalarOf s A.rp) (chunkLen s)

/-- What its closure reads. -/
def foldLsbRd (s : Stop) : List (BitVec 64 × Nat) :=
  let A := foldLsbAtOf s
  [(A.cl, 8), (A.u, 24), (A.rp, 24), (A.xp, 24 * (esOf s A.xp (usizeOf s (A.u + 8#64))).length), (addrOf ".LCPI723_0", 32), (addrOf ".LCPI723_1", 16)]

def glueAtOf (s : Stop) : GlueAt :=
  let env := chunkEnvOf s; let u := ptrOf s env.cl; let pend := ptrOf s (u + 8#64); let sl := ptrOf s (u + 16#64)
  { env with u, cp := ptrOf s u, pend, sl, sp := ptrOf s sl, bp := fun i ↦ ptrOf s (pend + BitVec.ofNat 64 (48 * i + 8)) }

/-- The pending weight `i`. -/
def glueB (s : Stop) (i : Fin 2) : List E :=
  let A := glueAtOf s
  esOf s (A.bp i) (usizeOf s (A.pend + BitVec.ofNat 64 (48 * i + 16)))

/-- The scalar `i`. -/
def glueS (s : Stop) (i : Fin 2) : E := (esOf s (glueAtOf s).sp 2).getD i 0

/-- **`glue`'s job on the record.** -/
def glueOf (s : Stop) : ChunkJob := glueJob (glueAtOf s) (glueB s) (glueS s) (usizeOf s (glueAtOf s).cp) (chunkLen s)

def glueRd (s : Stop) : List (BitVec 64 × Nat) :=
  let A := glueAtOf s
  [(A.cl, 8), (A.u, 24), (A.cp, 8), (A.pend, 96), (A.sl, 16), (A.sp, 48), (A.bp 0, 24 * (glueB s 0).length), (A.bp 1, 24 * (glueB s 1).length), (addrOf ".LCPI690_0", 32), (addrOf ".LCPI690_1", 16)]

/-! ## The premises, by their parts -/

/-- The chain's bytes, then `rd`. -/
def chunkReads (J : ChunkJob) (rd : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := (J.data, 8) :: (J.e, 16) :: (J.v, 24) :: rd

def chunkOut (J : ChunkJob) : BitVec 64 × Nat := (J.base, J.sz * J.n)

/-- `ChunkInv`, but for `Src`; `rd`: the bytes of `Rd`. -/
def chunkParts (J : ChunkJob) (rd : List (BitVec 64 × Nat)) (s : Stop) : Parts :=
  [("data", fun _ ↦ wordAtB s J.data 8 J.e.toNat), ("the closure", fun _ ↦ wordAtB s J.e 8 J.cl.toNat), ("the view", fun _ ↦ wordAtB s (J.e + 8#64) 8 J.v.toNat),
    ("the buffer", fun _ ↦ wordAtB s J.v 8 J.base.toNat), ("the width", fun _ ↦ wordAtB s (J.v + 8#64) 8 J.w), ("the length", fun _ ↦ wordAtB s (J.v + 16#64) 8 J.n), ("0 < width", fun _ ↦ decide (0 < J.w)),
    ("no wrap", fun _ ↦ noWrapB J.data 8 && noWrapB J.e 16 && noWrapB J.v 24), ("the buffer is mapped", fun _ ↦ mappedAtB s J.base (J.sz * J.n)),
    ("the buffer fits", fun _ ↦ decide (J.base.toNat + J.sz * J.n < 2 ^ 64)), ("the buffer is apart from what a claim reads", fun _ ↦ regionsApartB [chunkOut J] (chunkReads J rd))]

/-- `ClaimPre` but for the invariant, `GotSeen` and `ClaimOf`, with `S` bytes of stack. -/
def chunkClaimParts (J : ChunkJob) (rd : List (BitVec 64 × Nat)) (S : Nat) (s : Stop) : Parts :=
  let c := claimOf s; let tasks := (J.n + J.w - 1) / J.w
  [("RDI", fun _ ↦ s.reg .rdi == J.data), ("StackOk", fun _ ↦ stackB s S), ("RSP is 8 modulo 16", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)),
    ("the stack is off the job's bytes", fun _ ↦ offStackB s S (chunkOut J :: chunkReads J rd)), ("WORKER_ID", fun _ ↦ wordAtB s (ownCell s) 8 c.worker), ("DF", fun _ ↦ dfB s),
    ("the runtime's GOT slots", fun _ ↦ runtimeSyms.all fun l ↦ wordAtB s (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat && noWrapB (gotAddr l) 8),
    ("the stack is off them", fun _ ↦ offStackB s S runtimeGotRanges), ("start < stop", fun _ ↦ decide (c.start < c.stop)), ("stop ≤ tasks", fun _ ↦ decide (c.stop ≤ tasks)), ("worker < T", fun _ ↦ decide (c.worker < s.threadCount))]

/-- The job's words in the pool are this job's. A job of one chunk runs on the caller's thread and is not published: the check is for a job of more. -/
def poolJobParts (J : ChunkJob) (entry : Int64) (s : Stop) : Parts :=
  let j := poolJobOf s
  [("the job is published", fun _ ↦ decide (j.data = J.data ∧ j.tasks = (J.n + J.w - 1) / J.w ∧ j.entry = entry))]

/-- `foldLsbJob`'s `Src`. -/
def foldLsbParts (s : Stop) : Parts :=
  let A := foldLsbAtOf s; let xs := esOf s A.xp (usizeOf s (A.u + 8#64))
  [("u", fun _ ↦ wordAtB s A.cl 8 A.u.toNat), ("x", fun _ ↦ wordAtB s A.u 8 A.xp.toNat), ("the length of x", fun _ ↦ wordAtB s (A.u + 8#64) 8 xs.length), ("r's address", fun _ ↦ wordAtB s (A.u + 16#64) 8 A.rp.toNat),
    ("r", fun _ ↦ bytesB s A.rp (scalarOf s A.rp).toBytes), ("x's scalars", fun _ ↦ noWrapB A.xp (24 * xs.length) && esAtB s A.xp xs), ("2 n ≤ |x|", fun _ ↦ decide (2 * chunkLen s ≤ xs.length)),
    ("no wrap of the closure's words", fun _ ↦ noWrapB A.cl 8 && noWrapB A.u 24 && noWrapB A.rp 24),
    (".LCPI723_0", fun _ ↦ bytesB s (addrOf ".LCPI723_0") (shuffle ++ shuffle) && decide ((addrOf ".LCPI723_0").toNat % 32 = 0)), (".LCPI723_1", fun _ ↦ bytesB s (addrOf ".LCPI723_1") shuffle && decide ((addrOf ".LCPI723_1").toNat % 16 = 0))]

/-- `glueJob`'s `Src`. -/
def glueParts (s : Stop) : Parts :=
  let A := glueAtOf s
  [("u", fun _ ↦ wordAtB s A.cl 8 A.u.toNat), ("the width's address", fun _ ↦ wordAtB s A.u 8 A.cp.toNat), ("the pending claims", fun _ ↦ wordAtB s (A.u + 8#64) 8 A.pend.toNat), ("the scalars' slice", fun _ ↦ wordAtB s (A.u + 16#64) 8 A.sl.toNat),
    ("the closure's width", fun _ ↦ wordAtB s A.cp 8 (usizeOf s A.cp)), ("the scalars' address", fun _ ↦ wordAtB s A.sl 8 A.sp.toNat), ("two scalars", fun _ ↦ wordAtB s (A.sl + 8#64) 8 2),
    ("the scalars", fun _ ↦ noWrapB A.sp 48 && esAtB s A.sp [glueS s 0, glueS s 1])] ++
  ([0, 1] : List (Fin 2)).map (fun (i : Fin 2) ↦ (s!"the pending weight {i}", fun _ ↦ wordAtB s (A.pend + BitVec.ofNat 64 (48 * i.val + 8)) 8 (A.bp i).toNat && wordAtB s (A.pend + BitVec.ofNat 64 (48 * i.val + 16)) 8 (glueB s i).length &&
      (noWrapB (A.bp i) (24 * (glueB s i).length) && esAtB s (A.bp i) (glueB s i)) && decide (chunkLen s ≤ (glueB s i).length))) ++
  [("no wrap of the closure's words", fun _ ↦ noWrapB A.cl 8 && noWrapB A.u 24 && noWrapB A.cp 8 && noWrapB A.pend 96 && noWrapB A.sl 16),
    (".LCPI690_0", fun _ ↦ bytesB s (addrOf ".LCPI690_0") (shuffle ++ shuffle) && decide ((addrOf ".LCPI690_0").toNat % 32 = 0)), (".LCPI690_1", fun _ ↦ bytesB s (addrOf ".LCPI690_1") shuffle && decide ((addrOf ".LCPI690_1").toNat % 16 = 0))]

end

end

end ProverX64V3Clmul.Runtime.RealRun
