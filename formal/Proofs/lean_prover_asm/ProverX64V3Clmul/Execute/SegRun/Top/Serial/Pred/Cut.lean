module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Prep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadCut
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassRows
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge

/-!
# `segments::run`'s serial part (x86-64): the state in `predict`'s loop

`PredAt704`: the machine at the head of `predict`'s loop over the frame's offsets (directive 704, the
template `Serial.pl`), the offsets below `o` done with the arguments `a`. At `o = 0`, `a = []` it is
where the part before (126 to 704) ends; the part from here goes on to `Checks 3` or, by `continue 'loops`, to `Head`.

- `PredM`: what the walks and `predict`'s tests before its loop gave the model;
- `PredG`: the template's ghosts as the model's numbers;
- `PredD`: the `Vec`s' elements in memory;
- `predOwn`: the function's own live blocks, exactly.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk Prediction Arg Start prep predict predictOffset execDriver streamLen)
open ProverX64V3Clmul.Execute.SegRun (CellAt)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegRun.Top

@[expose] public section

/-- The pass so far: from the loop's head at `s`, the walk to `Stop::First` at `y`, iteration 1 at `t`,
iteration 2 at `u`; the loop's stream `ms` of `n` entries; `frame1`'s cells `f1`. -/
structure PredX where
  it : BitVec 64
  s : WalkState GPow
  y : WalkState GPow
  t : WalkState GPow
  u : WalkState GPow
  ms : Nat
  n : Nat
  f1 : List Cell
  es' : List ProverAsm.Model.Trace.Emit
  bl : List Region
  tb : Option GPowHdr

variable [Kraken.Labels]

/-- Iteration 1's start. -/
abbrev PredX.at1 (X : PredX) (c : Ctx) : Start := (execDriver (T := GPow) c.plan).startOf X.t

/-- Iteration 2's start. -/
abbrev PredX.at2 (X : PredX) (c : Ctx) : Start := (execDriver (T := GPow) c.plan).startOf X.u

/-- The prediction with the arguments `a`. -/
def PredX.pred (X : PredX) (c : Ctx) (a : List Arg) : Prediction Arg where
  pc := X.y.2.1.pc
  stream := X.ms
  at2 := X.at2 c
  stride := (X.at2 c).fp - (X.at1 c).fp
  dnf := (X.at2 c).nextFree - (X.at1 c).nextFree
  dcur := List.zipWith (· - ·) (X.at2 c).cursors (X.at1 c).cursors
  args := a

/-- **What the model knows at `predict`'s loop**: the walk to `y`, whose pc is marked; the pass from `y` is
the model's from iteration 2 on (`rest`), its rows so far `rows`; `predict`'s tests before the loop passed (`tests`). -/
structure PredM (c : Ctx) (X : PredX) : Prop where
  cont : Cont c X.s
  rows : PassRows c X.s X.y X.u X.es'
  walk : Walk (execDriver c.plan).toInterp .first X.s (.ok (true, X.y))
  mark : (execDriver (T := GPow) c.plan).mark X.y.2.1.pc = some X.ms
  nLen : X.n = streamLen X.y X.ms
  rest : ∀ q, kAt2 (execDriver c.plan) c.threads X.y.2.1.pc X.ms X.n X.y.2.1.nextFree (X.at1 c) X.f1 X.u q →
    prep (execDriver c.plan) c.threads X.y q
  tests : ∀ a, predict X.y.2.1.pc X.ms (X.at1 c) X.f1.length (X.at2 c) a = a.map (X.pred c)
  fpLt : X.t.2.1.fp < X.u.2.1.fp
  nfLe : X.t.2.1.nextFree ≤ X.u.2.1.nextFree
  f1Len : X.f1.length = X.u.2.1.fp - X.t.2.1.fp
  streams : X.t.2.1.streams.size = X.u.2.1.streams.size
  msLt : X.ms < X.u.2.1.streams.size
  nf0Le : X.y.2.1.nextFree ≤ X.t.2.1.nextFree
  ms32 : X.ms < 2 ^ 32
  /-- `frame1` is at most `LOW` cells. -/
  f1Low : X.f1.length ≤ 2 ^ 16
  /-- The stream is short: the code's 64-bit products and sums do not wrap. A premise of the call (`StreamsShort`). -/
  n47 : X.n ≤ 2 ^ 47

/-- **The ghosts of `predict`'s loop's templates that it does not change**, as the model's numbers. -/
structure PredG (c : Ctx) (X : PredX) (g : Nat → BitVec 64) : Prop where
  pc : (g 47).toNat % 2 ^ 32 = X.y.2.1.pc
  stream : g 51 = BitVec.ofNat 64 X.ms
  n : g 57 = BitVec.ofNat 64 X.n
  nf0 : (g 58).toNat % 2 ^ 32 = X.y.2.1.nextFree
  fp1 : (g 61).toNat / 2 ^ 32 = X.t.2.1.fp
  nf1 : (g 62).toNat % 2 ^ 32 = X.t.2.1.nextFree
  len1 : g 64 = BitVec.ofNat 64 X.t.2.1.streams.size
  flag : (g 101).toNat % 256 = 0
  f1Len : g 102 = BitVec.ofNat 64 X.f1.length
  fp2 : (g 105).toNat / 2 ^ 32 = X.u.2.1.fp
  nf2 : (g 106).toNat % 2 ^ 32 = X.u.2.1.nextFree
  len2 : g 108 = BitVec.ofNat 64 X.u.2.1.streams.size
  lenD : g 132 = BitVec.ofNat 64 X.u.2.1.streams.size
  capD : X.u.2.1.streams.size ≤ (g 141).toNat
  stride : (g 146).toNat % 2 ^ 32 = X.f1.length

/-- **The arguments' elements at `p`** (`ArgsAt`'s, without the header). -/
structure ArgsEl (d : DataMem) (p : BitVec 64) (a : List Arg) : Prop where
  cell : ∀ i (hi : i < a.length), CellAt d (p + BitVec.ofNat 64 (48 * i)) a[i].2.1
  off : ∀ i (hi : i < a.length), WordAt d (p + BitVec.ofNat 64 (48 * i + 32)) 4 a[i].1
  ratio : ∀ i (hi : i < a.length), WordAt d (p + BitVec.ofNat 64 (48 * i + 40)) 8 a[i].2.2.lane.toNat

/-- **The `Vec`s' elements**: iteration 2's cursors (109), the cursors' steps (140), `frame1` (90). -/
structure PredD (c : Ctx) (X : PredX) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  curs : ∀ i (hi : i < (X.at2 c).cursors.length),
    WordAt d (g 109 + BitVec.ofNat 64 (8 * i)) 8 (X.at2 c).cursors[i]
  steps : ∀ i (hi : i < (X.pred c []).dcur.length),
    WordAt d (g 140 + BitVec.ofNat 64 (8 * i)) 8 (X.pred c []).dcur[i]
  cells : ∀ i (hi : i < X.f1.length), CellAt d (g 90 + BitVec.ofNat 64 (32 * i)) X.f1[i]

omit [Kraken.Labels] in
/-- **The function's own live blocks in `predict`'s loop**: iteration 2's cursors, their steps, the arguments,
iteration 1's cursors, `frame1`. -/
def predOwn (X : PredX) (g : Nat → BitVec 64) : List Region :=
  (⟨g 108, g 109⟩ : VecHdr).block 8 ++ (⟨g 141, g 140⟩ : VecHdr).block 8 ++
    (⟨g 150, g 151⟩ : VecHdr).block 48 ++ ((⟨g 64, g 65⟩ : VecHdr).block 8 ++ [(g 90, 32 * X.f1.length)])

omit [Kraken.Labels] in
/-- `predict`'s loop's offsets below `o`: the arguments, or none for a loop that it does not predict. -/
def predTo (X : PredX) (a1 a2 : Start) (o : Nat) : Option (List Arg) :=
  (List.range o).foldl (fun acc o ↦ acc.bind fun args ↦ (predictOffset X.u.1 a1 a2 X.f1 o).map fun a ↦
    args ++ a.toList) (some [])

end

@[expose] public section

/-- **At `predict`'s loop's head** (704, `pl`), the offsets below `o` done with the arguments `a`. -/
structure PredAt704 [Host] (c : Ctx) (X : PredX) (o : Nat) (a : List Arg) (σ : RtState)
    (g : Nat → BitVec 64) (st : MachineState) : Prop where
  at2 : At2 c.k c.m0 frameSize (Out c) NoH pl (fun _ _ ↦ True) g st c.rel
  baseG : BaseG c X.it g
  itEq : X.it = c.σ0.tls 0 + addrOf inTaskDtpoffLabel
  df : st.data.df = false
  sofar : Sofar c σ (X.bl ++ predOwn X g) X.tb st.data.dmem
  apart : Disjoint (X.bl ++ predOwn X g)
  site : PoolAt c σ X.tb (X.bl ++ predOwn X g) st.data.dmem
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads X.u (c.es0 ++ X.es') X.bl X.tb
    (c.virt st.data.dmem)
  model : PredM c X
  ghosts : PredG c X g
  data : PredD c X g st.data.dmem
  oLt : o < X.f1.length
  g156 : g 156 = BitVec.ofNat 64 o
  g157 : g 157 = g 90 + BitVec.ofNat 64 (32 * o + 28)
  args : predTo X (X.at1 c) (X.at2 c) o = some a
  aLen : g 152 = BitVec.ofNat 64 a.length
  aCap : a.length ≤ (g 150).toNat
  aEl : ArgsEl st.data.dmem (g 151) a
  g153 : WordAt st.data.dmem (c.ma + 736#64) 8 (g 153).toNat
  g154 : WordAt st.data.dmem (c.ma + 8#64) 8 (g 154).toNat
  g155 : WordAt st.data.dmem (c.ma + 16#64) 8 (g 155).toNat

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
