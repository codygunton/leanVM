module

public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import Spec.Prover.Columns

/-!
# A cut of `build` on a record: what holds since its start

`s0` is the build's start (`m0`), `s` a later point of the same thread (`d`).

**The ghosts.** `Stop.quiet`: the stop whose other threads have no stack in the program's hands, so that the workers' stacks are the runtime's in `Stop.σP`: a worker's code writes its stack between the
two stops, and `PastLAt.same` gives no other room for these writes. `σ0`, `σ`: `Stop.σP` at the two stops; `l`: the lines at `s`; `fr` (`freedOf`): the blocks that are live at `s0`, no worker's line,
and not live at `s`; `Ex`: `TABLES`' 56 bytes. `inp`, `col`, `pad`, `nInputs`, `nLog`, `padLen`: from the registers and the frame at `s` (`cutArgs`).

- `pastParts`: `PastLAt none rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d`, by its fields.
- `jobByteB`: `JobByte` for the bytes of a region. `looseB`: `LooseF` for them.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64 LeanVM.Parameters
open LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-- The stop with the other threads' stacks as the runtime's memory. -/
def Stop.quiet (s : Stop) : Stop := { s with threads := s.threads.map fun t ↦ if t.tid == s.tid then t else { t with stackLo := 0, stackHi := 0 } }

section
variable [Kraken.Labels]

/-- The blocks live at `s0`, no worker's line, that are not live at `s`. -/
def freedOf (s0 s : Stop) : List (BitVec 64 × Nat) := (goneOf (s0.liveBV.getD []) (s.liveBV.getD [])).filter fun b ↦ !(lineRanges s0).contains b

/-- `LooseF` for each byte of the region: it is in no data region but the runtime's at `s0`, and off the threads' variables and the live blocks but the workers' lines and `fr`. -/
def looseB (R : Rec) (s0 : Stop) (fr : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Bool :=
  let taken := lineRanges s0 ++ fr
  runtimeOrFreshB R s0 r && regionsApartB [r] ((s0.liveBV.getD []).filter fun b ↦ !(apartB r.1 r.2 b.1 b.2 || taken.contains b)) && regionsApartB [r] s0.tlsRanges

/-- Where the memory may differ (`PastLAt.same`), but the runtime's and what is unmapped. -/
def cutFree (R : Rec) (s0 : Stop) (S : Nat) (fr : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  let rsp := s0.reg .rsp
  [(rsp - BitVec.ofNat 64 S, S), (rsp - 8#64, 2888 + 8), (s0.tbs 0 + addrOf inTaskDtpoffLabel, 1), powTablesRange] ++ poolLateRanges R s0 ++ cellRanges s0 s0.threadCount ++ lineRanges s0 ++ fr

/-- The bytes of the region are data memory at `s` and as at `s0`, but in the regions `free`. -/
def sameOffB (s0 s : Stop) (free : List (BitVec 64 × Nat)) (a : BitVec 64) (n : Nat) : Bool :=
  let has := fun (g : Region) ↦ decide (g.base ≤ a.toNat) && decide (a.toNat + n ≤ g.base + g.size)
  match s0.dataRegions.find? has, s.dataRegions.find? has with
  | some g0, some g => let i0 := a.toNat - g0.base; let i := a.toNat - g.base; allBelow (fun j ↦ g0.get (i0 + j) == g.get (i + j) || inRegionsB free (a.toNat + j)) n
  | _, _ => allBelow (fun j ↦ (let b := byteAt s0.dataRegions (a + BitVec.ofNat 64 j).toNat; b.isSome && byteAt s.dataRegions (a + BitVec.ofNat 64 j).toNat == b) || inRegionsB free (a.toNat + j)) n

/-- **`PastLAt none rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d`**, by its fields; `taken`: `a.taken`. -/
def pastParts (R : Rec) (s0 s : Stop) (S : Nat) (taken : List (BitVec 64 × Nat)) : Parts :=
  let live0 := s0.liveBV.getD []; let live := s.liveBV.getD []; let own0 := s0.ownRanges R; let fr := freedOf s0 s; let T := s0.threadCount; let free := cutFree R s0 S fr
  [("rt: RtAt", fun _ ↦ rtPreB R s 8), ("rt: PoolReady", fun _ ↦ poolReadyB R s && s.startedB),
    ("rt: the pool is at its place", fun _ ↦ decide (s.threadCount = T ∧ s.pool = s0.pool ∧ s.workers = s0.workers ∧ s.workerIdCell = s0.workerIdCell)),
    ("rt: the pool's memory is the start's", fun _ ↦ (poolRanges s).all (poolRanges s0).contains), ("rt: the threads are the same", fun _ ↦ s.threads.map (·.fsBase) == s0.threads.map (·.fsBase) &&
      (List.range s0.threads.length).all fun i ↦ s.started i == s0.started i && (!s.started i || s.threadRec i == s0.threadRec i)),
    ("live, sub: a freed block is one that the build takes", fun _ ↦ fr.all taken.contains), ("own: the runtime's regions", fun _ ↦ (s.ownRanges R).all (runtimeOrFreshB R s0)),
    ("own: the threads' variables", fun _ ↦ s0.tlsRanges.all s.tlsRanges.contains), ("lines", fun _ ↦ (lineRanges s).all fun r ↦ r.2 == 0 || looseB R s0 fr r),
    ("new", fun _ ↦ (goneOf live live0).all (looseB R s0 fr)), ("hole", fun _ ↦ fits s.dataRegions && holeB s),
    ("kept", fun _ ↦ (s0.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); own0.contains r || mappedAtB s r.1 r.2) && liveMappedB s live && s.tlsRanges.all fun r ↦ mappedAtB s r.1 r.2),
    ("same: the program's regions and the stack", fun _ ↦ s0.dataRegions.all fun g ↦ let r := (BitVec.ofNat 64 g.base, g.size); own0.contains r || sameOffB s0 s free r.1 r.2),
    ("same: the live blocks", fun _ ↦ live0.all fun b ↦ sameOffB s0 s free b.1 b.2), ("same: the threads' variables", fun _ ↦ s0.tlsRanges.all fun r ↦ sameOffB s0 s free r.1 r.2)]

/-- `JobByte S σ0 T pool wp cell sc m0 l σ d` for each byte of the region. -/
def jobByteParts (R : Rec) (s0 s : Stop) (S : Nat) (r : BitVec 64 × Nat) : Parts :=
  [("mapped", fun _ ↦ mappedAtB s r.1 r.2), ("off the pool's bytes", fun _ ↦ regionsApartB [r] (poolRanges s0 ++ dispatchRanges s0 ++ [panicRange] ++ workerRanges R s0)),
    ("off the runtime", fun _ ↦ offOwnB R s r && gotApartB r.1 r.2 && regionsApartB [r] (cellRanges s s.threadCount ++ lineRanges s)), ("off the stack", fun _ ↦ regionsApartB [r] [(s0.reg .rsp - BitVec.ofNat 64 S, S)])]

/-! ## The KECCAK stage's start (1856) -/

/-- `inp`, `col`, `pad`, `nInputs`, `nLog`, `padLen`. -/
structure CutArgs where
  inp : BitVec 64
  col : BitVec 64
  pad : BitVec 64
  nInputs : Nat
  nLog : Nat
  padLen : Nat

def cutArgs (s0 s : Stop) : CutArgs :=
  let at' := fun o ↦ ptrOf s (off (s0.reg .rsp) o)
  { inp := at' 912, col := at' 1680, pad := at' 848, nInputs := (s.reg .r12).toNat, nLog := Nat.log2 (s.reg .rbp).toNat, padLen := usizeOf s (off (s0.reg .rsp) 856) }

/-- A task is past the inputs. -/
def CutArgs.past (A : CutArgs) : Bool := decide ((A.nInputs + 511) / 512 < 2 ^ A.nLog / 512)

def CutArgs.colR (A : CutArgs) : BitVec 64 × Nat := (A.col, 8 * (50 * 2 ^ A.nLog))
def CutArgs.inpR (A : CutArgs) : BitVec 64 × Nat := (A.inp, 200 * A.nInputs)
def CutArgs.padR (A : CutArgs) : BitVec 64 × Nat := (A.pad, 8 * A.padLen)

/-- `At3.padIn`: the padding lanes. The words of the slot `i` are one lane of the zero state after `12 * (i / 25)` rounds (`blockLanesInto_col`: the model's `blockLanesInto` has these values). -/
def padInB (s : Stop) (A : CutArgs) : Bool :=
  !A.past || (List.range 50).all fun i ↦ let v := (Keccak.lane (roundsOf 0 (12 * (i / 25)) zeroState) (i % 25)).toNat
    (List.range 512).all fun k ↦ wordAtB s (A.pad + BitVec.ofNat 64 (8 * (512 * i + k))) 8 v

end

end

end ProverX64V3Clmul.Runtime.RealRun
