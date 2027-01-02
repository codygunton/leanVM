module

public import ProverX64V3Clmul.KeccakGkr.Prove.WalksMidP
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksMid
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopExit
public import ProverX64V3Clmul.Mle.EqTab.Contract
public import ProverX64V3Clmul.KeccakGkr.Prove.Ends

/-!
# `Witness::prove` from `1658` to the layer loop: the states (x86-64)

`MidRunT c pl bl g d`: the run from `1658` on, `P1666`'s with the blocks `bl` in front: `open`'s moved
arguments `a` (the model's `eq` and `AtInstance`, `MovedAt`), the run (`RunT`) with the blocks
`bl ++ a.taken ++ bl2058 g` of positive size and apart, the model's script left to run from the first
claim valued (`claim0M`) at step `0`.

`PEnd c pl bl g d`: `MidRunT` and the frame's values the clone reads: the point, the weights' clone,
`mu` at code offset `1560`.

`P1664`: after `eq_table(&segment)` (directive `1663`): its `Vec` at code offset `576` (ghosts `90`
capacity, `91` buffer, `92` length, directives `1667`, `1670`), a new block of the run (`bl`'s
head) holding `eq_table(segment)`; `segments - 1`, `cv`, the output's value as at `1658`.

The statements the helpers prove (`EqStepStmt`, `ValStmt`, `AllocStmt`, `AllocNullStmt`) are
`Prop`s here, so that each proof lands in its own module.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At at')
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

variable [Kraken.Labels]

/-- **The run from `1658` on**, the blocks `bl` in front of `P1666`'s. -/
def MidRunT (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (bl : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (a : OpenMoved) (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState)
    (sp : Sponge) (pf : List UInt8),
    a.eq = eqM c ∧ a.ai = atM c ∧
    RunT c lines (bl ++ (a.taken ++ bl2058 g)) sp pf pv σc d ∧
    (∀ b ∈ bl ++ (a.taken ++ bl2058 g), 0 < b.2) ∧
    (bl ++ (a.taken ++ bl2058 g)).Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2) ∧
    MovedAt c a 512 360 d.dmem ∧
    Whole c pl a 0 (claim0M c) sp pf

/-- **From `1664` to `1992`**: the run with the blocks `bl g` in front, the point, the weights'
clone and the first claim's `mu`. -/
structure PEnd (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (bl : (Nat → BitVec 64) → List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  /-- The segment's length (ghost `37`, code `488`): the point's length `ptLenS` reads it. -/
  g37 : g 37 = BitVec.ofNat 64 (segment c).length
  run : MidRunT c pl (bl g) g d
  /-- The point (`38` buffer, `39` its capacity `L`). -/
  point : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 38).toNat (pointM c)
  pointLen : (pointM c).length = ptLen c ∧ g 39 = BitVec.ofNat 64 (ptLen c)
  /-- The weights' clone (`43`), `1600` of them. -/
  clone : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 43).toNat c.output.weights
  weightsLen : c.output.weights.length = 1600
  /-- The first claim's `mu` at code offset `1560`. -/
  mu : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (fr c 1560) (firstM c).mu

/-- `eq_table(&segment)`'s block: its buffer (ghost `91`), `24` bytes per entry of its capacity
(`90`). -/
def eqSegBl (g : Nat → BitVec 64) : List Region := [(g 91, 24 * (g 90).toNat)]

/-- The segment's `eq` table. -/
def eqSegM (c : Call) : Array LeanVM.Parameters.E := LeanVM.Prover.eqTable (segment c)

/-- **After `eq_table(&segment)`** (`c1664`): its `Vec` (`90`, `91`, `92`) a new block of the run
holding `eqSegM`, nonzero and `8`-aligned; `segments - 1`, `cv` and the output's value as at
`1658`. -/
structure P1664 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pb : PEnd c pl eqSegBl g d
  eqSeg : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 91).toNat (eqSegM c).toList
  eqLen : g 92 = BitVec.ofNat 64 (eqSegM c).size ∧ (g 90).toNat = (eqSegM c).size
  eqNe : g 91 ≠ 0 ∧ (g 91).toNat % 8 = 0
  g67 : (g 67).toNat = (shM c).segments - 1
  cv : (g 64).toNat = (cvM c).c0.lane.toNat ∧ (g 65).toNat = (cvM c).c1.lane.toNat ∧
    (g 66).toNat = (cvM c).c2.lane.toNat
  value : F192At c.Rd c.m0.dmem (at' (reg c.m0 .r9) 72) c.output.value

end

/-! ## The helpers' statements -/

@[expose] public section

/-- **(a) `eq_table(&segment)`'s call**: from `c1658` (`P1666`), a stop or `c1664` (`P1664`). The
walk is `w1658`; its leaf's checks are `w1658_ok`, `e1664`, `e1664_cov` (`WalksMidP`). -/
def EqStepStmt [Host] : Prop :=
  ∀ {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    {g : Nat → BitVec 64} {st : MachineState},
    Placed WitnessProve.code k → Entry c → Mle.EqTab.EqTableIn ProverX64V3Clmul.Runtime.AllocAbort c.rt c.Sc c.X →
    At1658 k c pl g st →
    Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1664 (P1664 c pl) g' st' (rtRel (RelC c))) st

/-- **(b) The first claim's value**: at `w1669`'s leaf (at `c1724`), the three words the walk stored at code offset `1536` are `cv + e · v`'s limbs, where region `8` holds
`e`, region `4` holds `v` at `72` and the ghosts `64`, `65`, `66` hold `cv`'s limbs. -/
def ValStmt [Kraken.Labels] : Prop :=
  ∀ (env : Env) (e v cv : LeanVM.Parameters.E),
    ((Sym.load 8 0 8).eval env).toNat = e.c0.lane.toNat →
    ((Sym.load 8 8 8).eval env).toNat = e.c1.lane.toNat →
    ((Sym.load 8 16 8).eval env).toNat = e.c2.lane.toNat →
    ((Sym.load 4 72 8).eval env).toNat = v.c0.lane.toNat →
    ((Sym.load 4 80 8).eval env).toNat = v.c1.lane.toNat →
    ((Sym.load 4 88 8).eval env).toNat = v.c2.lane.toNat →
    (env.vars 64).toNat = cv.c0.lane.toNat → (env.vars 65).toNat = cv.c1.lane.toNat →
    (env.vars 66).toNat = cv.c2.lane.toNat →
    ∀ S ∈ [w1669.S0],
      ((wOf S 0 1552).eval env).toNat = (cv + e * v).c0.lane.toNat ∧
      ((wOf S 0 1560).eval env).toNat = (cv + e * v).c1.lane.toNat ∧
      ((wOf S 0 1568).eval env).toNat = (cv + e * v).c2.lane.toNat

/-- **(c) The run across an allocation that hands out a block** (`Allocated`'s success:
`malloc`, `__rust_alloc`, `__rust_alloc_zeroed`), called from the frame (RSP `2000` below the
entry's): the run with the new block `(p, n)` in front. -/
def AllocStmt [Kraken.Labels] : Prop :=
  ∀ {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge}
    {pf : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData} {p : BitVec 64}
    {n : Nat},
    Entry c → RunT c lines bl sp pf pv σc d → rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000 →
    RtPost c.rt c.S σc σ2 (fun _ ↦ False) d d' → Handed c.S σc σ2 (fun _ ↦ False) d d' p n →
    σ2.live = (p, n) :: σc.live → RunT c lines ((p, n) :: bl) sp pf pv σ2 d'

/-- **(c) The run across a failed allocation**: the live blocks unchanged. -/
def AllocNullStmt [Kraken.Labels] : Prop :=
  ∀ {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge}
    {pf : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData},
    Entry c → RunT c lines bl sp pf pv σc d → rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000 →
    RtPost c.rt c.S σc σ2 (fun _ ↦ False) d d' → σ2.live = σc.live →
    RunT c lines bl sp pf pv σ2 d'

end

/-! ## The interface cuts' states and the steps between them -/

@[expose] public section

variable [Kraken.Labels]

/-- The first claim's value (ghosts `96`, `97`, `98`, code `1536`): `claim0M`'s. -/
def Val (c : Call) (g : Nat → BitVec 64) : Prop :=
  (g 96).toNat = (claim0M c).value.c0.lane.toNat ∧ (g 97).toNat = (claim0M c).value.c1.lane.toNat ∧
    (g 98).toNat = (claim0M c).value.c2.lane.toNat

/-- **After `eq`'s buffer's drop** (`c1727`): the run as at `1658`, the first claim's value. -/
structure P1727 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pb : PEnd c pl (fun _ ↦ []) g d
  val : Val c g

/-- The clone's blocks: the weights' copy (`73`, `38400` bytes), the point's (`71`, `24 L`). -/
def firstBl (c : Call) (g : Nat → BitVec 64) : List Region :=
  [(g 73, 38400), (g 71, 24 * ptLen c)]

/-- **The first claim cloned** (`c1765`): the clone's blocks new blocks of the run, nonzero and
`8`-aligned, holding the point (`71`) and the weights (`73`); its `mu` at code offset `1104`
(directive `1764`'s `memcpy`); its value in the cut's words (code `1080`, `cloneVal`). -/
structure P1765 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pb : PEnd c pl (firstBl c) g d
  val : Val c g
  ne71 : g 71 ≠ 0 ∧ (g 71).toNat % 8 = 0
  ne73 : g 73 ≠ 0 ∧ (g 73).toNat % 8 = 0
  ptCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 71).toNat (pointM c)
  wCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 73).toNat c.output.weights
  muCopy : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (fr c 1104) (firstM c).mu

/-- **(S2) From `c1664` to `c1727`**: the bound check of `segments - 1` (a stop past it), the
product into the first claim's value (`ValStmt`), `eq_table(&segment)`'s block freed. Walks
`w1664`, `w1669` and their checks (`WalksMidP`); `c1669e`/`c1669` (`RedConst.At2.withRed`). -/
def S2Stmt [Host] : Prop :=
  ∀ {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    {g : Nat → BitVec 64} {st : MachineState},
    Placed WitnessProve.code k → Entry c → FreeSpec c.rt c.S → ValStmt →
    At2 k c.m0 2008 (OutT c) NoH c1664 (P1664 c pl) g st (rtRel (RelC c)) →
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1727 (P1727 c pl) g' st' (rtRel (RelC c))) st

/-- **(S3) From `c1727` to `c1765`**: `first.clone()`: the point's and the weights' `malloc` (a stop
on a null block) and `memcpy`, then the value moved and `mu`'s `memcpy`. Walks `w1727` to `w1757`
(`WalksMid`). -/
def S3Stmt [Host] : Prop :=
  ∀ {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    {g : Nat → BitVec 64} {st : MachineState},
    Placed WitnessProve.code k → Entry c → MallocSpec c.rt c.S → MemcpySpec c.rt c.S → AllocStmt →
    AllocNullStmt →
    At2 k c.m0 2008 (OutT c) NoH c1727 (P1727 c pl) g st (rtRel (RelC c)) →
    Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1765 (P1765 c pl) g' st' (rtRel (RelC c))) st

/-- **(S4) From `c1765` to the layer loop's head**: `Scratch::new`: `24 / depth` (`divb`, directives
`1780`, `1953`, `div_step`), the table's `__rust_alloc` and the pads' `__rust_alloc_zeroed` (a stop
on a null block or an overflow), then the loop's state (`LoopH`, step `0`): the claim at code
`1032` (`ClaimAt` from `cloneWords`, `cloneVal`, the copies), the scratch at `240` (`ScratchAt`).
Walks `w1765` to `w1965` (`WalksMid`). -/
def S4Stmt [Host] : Prop :=
  ∀ {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    {g : Nat → BitVec 64} {st : MachineState},
    Placed WitnessProve.code k → Entry c → RustAllocSpec c.rt c.S → RustAllocZeroedSpec c.rt c.S →
    AllocStmt → AllocNullStmt →
    At2 k c.m0 2008 (OutT c) NoH c1765 (P1765 c pl) g st (rtRel (RelC c)) →
    Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g' st' (rtRel (RelC c))) st

end

end ProverX64V3Clmul.KeccakGkr.Prove
