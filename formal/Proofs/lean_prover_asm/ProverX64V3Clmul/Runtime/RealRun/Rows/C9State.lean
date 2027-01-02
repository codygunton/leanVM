module

public import ProverX64V3Clmul.Runtime.RealRun.SpecFast
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C8State
public import ProverX64V3Clmul.Runtime.RealRun.LayerAt
public import ProverAsm.Model.KeccakGkr.Stage.LayerAt
public import ProverAsm.Model.KeccakGkr.Stage.OpenAt
public import Bridge.ProverAsm.Statement.Whir.Spec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted

/-!
# C9.13 to C9.17 on a record: the states at the cuts are the specification's

The rows of C9 on `prove_layer` and `open` say what the machine holds at a cut: the state that the specification's own prover has there (`Model/KeccakGkr/Stage/LayerAt.lean`, `OpenAt.lean`). These checks compute that
state from the call's entry, and compare it with the memory at the cut. The input of a layer is the committed column at the entry of `from_committed`, and the claim, the sponge and the proof at the layer's own
entry; that of the opening is the column, the claim and the two claims at the instance point at its entry.

Each check has a control: the state of the next round, or of the round before, does not fit. Nothing here checks the premises of the rows, what a cut keeps (the runtime, the pool, the saved registers), nor who owns a
block.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

namespace C9State

open NativeRustcX64 ProverAsm.Runtime C8State ProverX64V3Clmul.Runtime.RealRun.Rows.W3 ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Balance
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

abbrev layerCode : List Directive := ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code
abbrev openingCode : List Directive := ProverX64V3Clmul.KeccakGkr.OpenOpen.code
abbrev rebuildCode : List Directive := ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code

/-- The `Claim` at `a`. -/
def claimOf (s : Stop) (a : BitVec 64) : KeccakClaim := ⟨eAt s (a + 48#64), (esFrom s (a + 72#64) 16).toList, (vecEs s a).toList, (vecEs s (a + 24#64)).toList⟩

/-- A run of a script from the `ProverState` at `p`. -/
def runAt {α : Type} (s : Stop) (p : BitVec 64) (m : Script α) (k : α → Sponge → List UInt8 → List (String × Bool)) : List (String × Bool) :=
  match psOf s p with
  | none => [("the transcript at the entry", false)]
  | some v => match drive m (fsOf s p) v.proof with
    | some (x, sp, pf) => k x sp pf
    | none => [("the script grinds or commits", false)]

def answer (facts : List (String × Bool)) (what : String) : Verdict × String :=
  let bad := facts.filterMap fun p ↦ if p.2 then none else some p.1
  (verdictOf bad.isEmpty (", ".intercalate bad), s!"{facts.length} facts; {what}")

def word' (s : Stop) (o : Nat) : Nat := word s (s.reg .rsp + BitVec.ofNat 64 o)
def frame (s : Stop) (o : Nat) : BitVec 64 := s.reg .rsp + BitVec.ofNat 64 o

/-! ## The layer -/

/-- What the specification's layer takes: the column at the rebuild's entry `f`, and at the layer's entry `p` the steps, the layer and the claim. -/
structure LayerIn where
  col : Array K
  P : Nat
  d : Nat
  claim : KeccakClaim

def layerIn (f p : Stop) : LayerIn := ⟨layCol f, word p (p.reg .rdx + 64#64) - 4, (p.reg .r8).toNat, claimOf p (p.reg .r9)⟩

def LayerIn.at (i : LayerIn) (r : Nat) : Script LayerState := layerAt (fun n ↦ i.col.getD n 0) i.P i.d i.claim r

/-- The claim after `r + 1` rounds: the last round's polynomial at its challenge (`value_round`). -/
def LayerIn.valued (i : LayerIn) (r : Nat) : Script (LayerState × E) := (i.at r).bind fun x ↦
  let g := packRound (sumE (keccakInstanceWeights x.s)) i.claim.weights.toArray x.st
  (packRounds i.claim x.s ((i.claim.point.drop r).take 1) x.st).bind fun y ↦ .ret (⟨x.s, x.rs ++ y.1, y.2⟩, LeanVM.Protocol.Verifier.polyEval g (y.1.getD 0 0))

def onLayer (key p x : String) (f : LayerIn → (p x : Stop) → List (String × Bool)) : Premise :=
  { name := s!"+ {key}", stops := ["f", p, x], proved := false, check := fun c ↦ c.at "f" fun e ↦ c.at p fun s ↦ c.at x fun t ↦
      let i := layerIn e s
      answer (("the claim's shape", i.claim.point.length == i.P + 1 && i.claim.weights.length == 1600) :: f i s t) s!"layer {i.d}, {i.P + 4} variables" }

/-- After `r` rounds: the transcript, the point at 1432, the claim's value at 1888. -/
def roundFacts (i : LayerIn) (p s : Stop) (r : Nat) : List (String × Bool) := runAt p (p.reg .rsi) (i.valued (r - 1)) fun (x, v) sp pf ↦
  sameTranscript s (p.reg .rsi) sp pf ++ [("the point", sameEs s (frame s 1432) x.rs), ("the value", decide (eAt s (frame s 1888) = v))]

def sentAt (p x : String) : Premise := onLayer "the product polynomial is sent" p x fun i p s ↦
  let m := layerSent (fun n ↦ i.col.getD n 0) i.P i.d i.claim
  runAt p (p.reg .rsi) m (fun _ sp pf ↦ sameTranscript s (p.reg .rsi) sp pf) ++
    [fitsNot "the state after the next draw" [0, 3] (runAt p (p.reg .rsi) (i.at 1) fun _ sp pf ↦ sameTranscript s (p.reg .rsi) sp pf)]

def roundsAt' (p x : String) (r : Nat) : Premise := onLayer s!"the state after {r} rounds" p x fun i p s ↦
  roundFacts i p s r ++ [fitsNot "the state after a round less" [0, 3, 4] (roundFacts i p s (r - 1))]

/-- All rounds are done: the transcript, the point, the last row, whose address is at 464. -/
def rowAt (p x : String) : Premise := onLayer "the table's last row" p x fun i p s ↦ runAt p (p.reg .rsi) (i.at i.claim.point.length) fun x sp pf ↦
  let row := (esFrom s (BitVec.ofNat 64 (word' s 464)) 1600).toList
  sameTranscript s (p.reg .rsi) sp pf ++ [("the point", sameEs s (frame s 1432) x.rs), ("the row", decide (row = x.row)), ("control: the row of a round before does not fit",
    runAt p (p.reg .rsi) (i.at (i.claim.point.length - 1)) (fun y _ _ ↦ [("", !decide (row = y.row))]) |>.all (·.2))]

/-- The return: the transcript and the next claim, at the result. -/
def layerReturn (p x : String) : Premise := onLayer "the layer's return" p x fun i p s ↦ runAt p (p.reg .rsi) (layerProve (fun n ↦ i.col.getD n 0) i.P i.d i.claim) fun c sp pf ↦
  let c' := claimOf s (p.reg .rdi)
  sameTranscript s (p.reg .rsi) sp pf ++ [("the next value", decide (c'.value = c.value)), ("the next instance weights", decide (c'.mu = c.mu)), ("the next point", decide (c'.point = c.point)), ("the next weights", decide (c'.weights = c.weights)),
    ("control: it is not the claim at the entry", !decide (c'.point = i.claim.point) && !decide (c'.weights = i.claim.weights))]

/-! ## The opening -/

/-- What the specification's opening takes, at the entry `o` of `open`. The weights of the two claims at the instance point are those of the `AtInstance` there. -/
def openIn (o : Stop) : OpenInput :=
  let arg := fun k ↦ BitVec.ofNat 64 (word o (o.reg .rsp + BitVec.ofNat 64 (8 * k)))
  let col := (ksOf o (o.reg .r8) (o.reg .r9).toNat).toArray; let cw := vecEs o (arg 3 + 24#64); let bw := vecEs o (arg 3 + 48#64)
  ⟨fun n ↦ col.getD n 0, (o.reg .rdx).toNat - 4, claimOf o (arg 1), vecEs o (arg 2), fun s z ↦ cw.getD (64 * s + z) 0, fun s z ↦ bw.getD (64 * s + z) 0⟩

def onOpening (key x : String) (f : OpenInput → (o x : Stop) → List (String × Bool)) : Premise :=
  { name := s!"+ {key}", stops := ["o", x], proved := false, check := fun c ↦ c.at "o" fun o ↦ c.at x fun s ↦ let i := openIn o; answer (f i o s) s!"{i.P + 4} variables" }

/-- The two claims at the instance point (`InstanceAt`), and the sizes. -/
def instanceB : Premise := onOpening "the claims at the instance point are the specification's" "o" fun i o _ ↦
  let arg := fun k ↦ BitVec.ofNat 64 (word o (o.reg .rsp + BitVec.ofNat 64 (8 * k)))
  let sums := esFrom o (vecPtr o (arg 3)) (2 * word o (arg 3 + 16#64)); let a := stepSums i.col (i.P + 4) i.committedW; let b := stepSums i.col (i.P + 4) i.blockW
  [("the sizes", sums.size == 2 * 2 ^ (i.P + 4) && (o.reg .r9).toNat == 64 * 2 ^ (i.P + 4) && i.eq.size == 2 ^ (i.P + 4) && word o (arg 3 + 40#64) == 4096 && word o (arg 3 + 64#64) == 4096),
    ("the claim's shape", i.claim.point.length == i.P + 1 && i.claim.weights.length == 1600), ("the sums", allBelow (fun x ↦ decide (sums.getD (2 * x) 0 = a.getD x 0) && decide (sums.getD (2 * x + 1) 0 = b.getD x 0)) (2 ^ (i.P + 4)))]

def stepFacts (i : OpenInput) (o s : Stop) (r : Nat) : List (String × Bool) := runAt o (o.reg .rsi) (i.openSteps r) fun x sp pf ↦
  let n := 2 ^ (i.P + 4 - r)
  sameTranscript s (o.reg .rsi) sp pf ++ [("γ", decide (eAt s (frame s 736) = x.gamma)), ("the point", sameEs s (frame s 328) x.rs), ("the number of rows", (s.reg .r13).toNat == n),
    ("the rows", decide ((esFrom s (BitVec.ofNat 64 (word' s 16)) (4 * n)).toList = x.rows n))]

def stepAt (x : String) (r : Nat) : Premise := onOpening s!"the head of the step round {r}" x fun i o s ↦ stepFacts i o s r ++ [fitsNot "the state of the next round" [0, 3, 5, 6, 7] (stepFacts i o s (r + 1))]

/-- The steps' point where the slots begin, by the address at 80 and the length at 120. -/
def stepPoint (s : Stop) (rs : List E) : String × Bool := ("the steps' point", decide ((esFrom s (BitVec.ofNat 64 (word' s 80)) (min (word' s 120) 64)).toList = rs))

def split (s : Stop) (p q : Nat) : E := let k := fun o ↦ K.ofLane (UInt64.ofNat (word' s o)); E.ofLimbs (k p) (k (p + 8)) (k q)

def stepsDone : Premise := onOpening "the step rounds are done" "o303" fun i o s ↦ runAt o (o.reg .rsi) (i.openSteps (i.P + 4)) fun x sp pf ↦
  sameTranscript s (o.reg .rsi) sp pf ++ [("γ", decide (eAt s (frame s 736) = x.gamma)), stepPoint s x.rs, ("the first weight", decide (split s 64 168 = (x.rows 1).getD 0 0)), ("the second weight", decide (split s 240 568 = (x.rows 1).getD 1 0))]

def slotFacts (i : OpenInput) (o s : Stop) (r : Nat) : List (String × Bool) := runAt o (o.reg .rsi) (i.openSlots r) fun x sp pf ↦
  let n := 2 ^ (qkeccakSlotBits - r)
  sameTranscript s (o.reg .rsi) sp pf ++ [("the slots' point", sameEs s (frame s 88) x.rs), ("the lengths", (s.reg .r13).toNat == 64 * n && (s.reg .r12).toNat == 64 * n), ("the slices", decide ((esFrom s (s.reg .r14) (64 * n)).toList = x.slotSlices n)),
    ("the weights", decide ((esFrom s (s.reg .rax) (64 * n)).toList = x.slotWeights n)), stepPoint s x.steps.rs]

def slotAt (x : String) (r : Nat) : Premise := onOpening s!"the head of the slot round {r}" x fun i o s ↦ slotFacts i o s r ++ [fitsNot "the state of the next round" [0, 3, 4, 5, 6, 7] (slotFacts i o s (r + 1))]

def slotsDone : Premise := onOpening "the slot rounds are done, no slice is sent" "o446" fun i o s ↦ runAt o (o.reg .rsi) (i.openSlots qkeccakSlotBits) fun x sp pf ↦
  sameTranscript s (o.reg .rsi) sp pf ++ [("64 slices", (s.reg .r13).toNat == 64), ("the slices", decide ((esFrom s (s.reg .r14) 64).toList = x.slices)),
    ("the slots' point", (s.reg .rbp).toNat == 6 && decide ((esFrom s (s.reg .r12) 6).toList = x.rs)), stepPoint s x.steps.rs]

def openingReturn : Premise := onOpening "the opening's return" "o=ret" fun i o s ↦ runAt o (o.reg .rsi) i.openSent fun x sp pf ↦
  sameTranscript s (o.reg .rsi) sp pf ++ [("the point", sameEs s (o.reg .rdi) x.point), ("the slices", sameEs s (o.reg .rdi + 24#64) x.slices), ("the number of challenges", x.point.length == i.P + 10)]

/-! ## The hand-over -/

/-- **The call of `pcs::open`**, from the input alone: the transcript after the whole Keccak stage, the ring claim, the commitment's place. -/
def handOver : Premise := onState "the ring claim at the call of pcs::open" "c" fun e _ b s ↦
  let W := e.W
  C8State.run e ((tableStart W.layout W.cols).bind fun y ↦ let ts := inputsOf e y.1 y.2; (tableSumcheckA y.1.point ts).bind fun c ↦
      (keccakStageRun (fun n ↦ (W.cols.getD qkeccak #[]).getD n 0) (W.layout.tableLogHeights.getD opKeccak 0) (tableClaim c.1 (ts.getD opKeccak default)))) fun o sp proof ↦
    let ring := s.reg .r9; let claim := vecPtr s ring
    sameTranscript s (s.reg .rdi) sp proof ++ [("the addresses", s.reg .rdi == xF b 960 && ring == xF b 848 && s.reg .rsi == xF b 1344), ("one claim", word s (ring + 16#64) == 1),
      ("the offset", word s (ring + 24#64) == ProverAsm.Statement.Whir.ringBlock W.layout.stackLog W.layout), ("the point", sameEs s claim o.point), ("the slices", sameEs s (claim + 24#64) o.slices),
      ("the out-of-domain claim", sameEs s (s.reg .rsi + 168#64) e.z && decide (eAt s (s.reg .rsi + 200#64) = e.value))]

end

end C9State

@[expose] public section

open C8State C9State W3

/-- **The states of C9.13 and C9.14 at the cuts**, on the first and on the last of the twelve layers. The theorem named is one of the model alone: the rows themselves are not in the repository yet. -/
def rowC9Layer : Row := W3.Row.gid {
  id := "C9.13:states"
  thm := "ProverAsm.Model.KeccakGkr.Stage.layerAt_spec"
  work := ["C9.13", "C9.14"]
  stops := [atD "f" rebuildCode 0] ++ [("p", 1), ("l", 12)].flatMap fun (p, n) ↦ [if n = 1 then atD p layerCode 0 else afterDn p layerCode 0 "f" n, afterDn s!"{p}1" layerCode 1239 p 1, afterDn s!"{p}2" layerCode (labelIdx layerCode ".LProverProveLayer_375") p 1,
    afterDn s!"{p}3" layerCode 6709 p 1, afterDn s!"{p}4" layerCode 6709 p 2, afterDn s!"{p}5" layerCode (labelIdx layerCode ".LProverProveLayer_783") p 1, retOf p]
  premises := ["p", "l"].flatMap fun p ↦ [sentAt p s!"{p}1", roundsAt' p s!"{p}2" 4, roundsAt' p s!"{p}3" 5, roundsAt' p s!"{p}4" 6, rowAt p s!"{p}5", layerReturn p s!"{p}=ret"] }

/-- **The states of C9.16 and C9.17 at the cuts of `open`**, likewise. -/
def rowC9Opening : Row := W3.Row.gid {
  id := "C9.16:states"
  thm := "ProverAsm.Model.KeccakGkr.Stage.openSent_moves"
  work := ["C9.16", "C9.17"]
  stops := [atD "o" openingCode 0, afterDn "o0" openingCode (labelIdx openingCode ".LOpenOpen_208") "o" 1, afterDn "o4" openingCode (labelIdx openingCode ".LOpenOpen_208") "o" 5, afterDn "o303" openingCode (labelIdx openingCode ".LOpenOpen_303") "o" 1,
    afterDn "z0" openingCode (labelIdx openingCode ".LOpenOpen_426") "o" 1, afterDn "z5" openingCode (labelIdx openingCode ".LOpenOpen_426") "o" 6, afterDn "o446" openingCode (labelIdx openingCode ".LOpenOpen_446") "o" 1, retOf "o"]
  premises := [instanceB, stepAt "o0" 0, stepAt "o4" 4, stepsDone, slotAt "z0" 0, slotAt "z5" 5, slotsDone, openingReturn] }

/-- **The ring claim of C9.17 at the call of `pcs::open`**, on the records whose stack is small. -/
def rowC9Ring : Row := W3.Row.gid {
  id := "C9.17:ring"
  thm := "ProverAsm.Model.KeccakGkr.Stage.keccakStageRun_moves"
  work := ["C9.17:SlicePcsHandoff"]
  stops := [C8State.atCall, atBalance, atD "c" pcsOpenCode 0]
  premises := [handOver] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
