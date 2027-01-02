module

public import ProverX64V3Clmul.Runtime.RealRun.CutAt
public import ProverX64V3Clmul.Runtime.RealRun.ProveAt
public import ProverX64V3Clmul.Runtime.RealRun.Rseq
public import ProverX64V3Clmul.KeccakGkr.Prove.TailAt267

/-!
# `Witness::prove` at directive 267

`s0` is its entry, `s` the stop at 267 on the same thread, both as `Stop.quiet` (the other threads' stacks are the runtime's, `CutState.lean`), `s` as recorded; a premise that fails there only for the kernel's `rseq` bytes is answered as one of the masked stop (`offRseq`).

- `cutGhost`: a ghost from 18 on, read at the cut's own places: the base of a label region, else the first register, else the first word that the cut says holds it, or it less a constant.
- `runParts`: `RunAt`, the run's state from the entry on, for the blocks `bl` and the sponge `sp'`; the lines and the runtime's state are those of the record at `s`.
- `p267Parts`: `P267`. The model's values (the segment's challenges and the sponge after them, the first claim's point and weights, the instance's `eq` table, the committed weights) are computed by the model
  from the entry's memory and compared with the words at `s`.

With `cutParts` and `provePre_of` these give `At267` (`at267_of`, `ProveCutAtOf.lean`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement.TranscriptTier (psSize)
open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Sponge rateScalars)

@[expose] public section

section
variable [Host]

/-- What `x` adds to the ghost `j`, if it is the ghost less a constant. -/
def varOff (j : Nat) : Sym → Option Nat
  | .var i => if i = j then some 0 else none
  | .bin .sub .W64 (.var i) (.lit n) => if i = j then some n else none
  | _ => none

/-- The ghost `j` of the cut `A`, `b` the bases of the regions that no such ghost names. -/
def cutGhost (s : Stop) (A : Cut2) (b : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  match A.labels.find? fun p ↦ (A.rs[p.2]?).any (·.1 == j) with
  | some p => (Kraken.Labels.label! p.1).toBitVec
  | none => match A.regs.findSome? fun p ↦ (varOff j p.2).map fun n ↦ s.reg p.1 + BitVec.ofNat 64 n with
    | some x => x
    | none => (A.words.findSome? fun w ↦ (varOff j w.v).map fun n ↦ BitVec.ofNat 64 (wordVal s (b w.r + BitVec.ofNat 64 w.off) 8) + BitVec.ofNat 64 n).getD 0

/-- The ghosts at 267. -/
def g267 (s0 s : Stop) : Nat → BitVec 64 := fixG s0 2008 (cutGhost s c267 (baseAt (c267.regions (fixG s0 2008 fun _ ↦ 0))))

/-! ## The run -/

/-- `Disp.W`, with the threads' bytes only for two threads or more. -/
def outW (R : Rec) (s : Stop) : List (BitVec 64 × Nat) := (if 2 ≤ s.threadCount then poolRanges s ++ lateRanges R s else []) ++ [dIt s] ++ dLines s

/-- The threads are the same, and each that runs at `s` ran at `s0`. -/
def threadsSameB (s0 s : Stop) : Bool :=
  decide (s.threadCount = s0.threadCount ∧ s.pool = s0.pool ∧ s.workers = s0.workers ∧ s.workerIdCell = s0.workerIdCell) && s.threads.map (·.fsBase) == s0.threads.map (·.fsBase) &&
    (List.range s0.threadCount).all fun i ↦ s.started i == s0.started i && (!s.started i || (s.threadRec i == s0.threadRec i && (decide (s0.threadCount < 2) || wordAtB s0 (onceAddr s0.workers i) 4 0)))

/-- **`FsAt`** of the sponge `sp` at `a`: its bytes are those that `StateBytes` gives `sp`. (They do not hold the rate's lanes of its state, so `fsOf` need not read `sp` back.) -/
def spongeIsB (s : Stop) (a : BitVec 64) (sp : Sponge) : Bool := decide (sp.pending.length ≤ rateScalars) && bytesB s a (fsBytes sp (spareOf s a))

/-- **`RunAt`** by its clauses; `v` the transcript at the entry. -/
def runParts (R : Rec) (s0 s : Stop) (S : Nat) (v : PsView) (bl : List (BitVec 64 × Nat)) (sp : Sponge) : Parts :=
  let n := S + proveFrame; let a := s0.reg .rdx; let ps := (a, psSize); let stk := (s0.reg .rsp - BitVec.ofNat 64 n, n + 8); let live := s.liveBV.getD []
  [("the runtime at the cut", fun _ ↦ rtPreB R s 8), ("the threads are the same", fun _ ↦ threadsSameB s0 s && fits s.dataRegions), ("kept", fun _ ↦ keptOutB R s0 s (lineRanges s0)),
    ("same", fun _ ↦ sameOutB R s0 s ([stk, ps] ++ outW R s0)), ("own", fun _ ↦ (s.ownRanges R).all (runtimeOrFreshB R s0) && s0.tlsRanges.all s.tlsRanges.contains),
    ("blocks", fun _ ↦ bl.all fun b ↦ live.contains b && looseB R s0 [] b), ("blOff", fun _ ↦ regionsApartB bl (dSh R s) && regionsApartB bl (ps :: v.heap.blocks)), ("disp", fun _ ↦ dispAtB R s),
    ("lines", fun _ ↦ (lineRanges s).all fun r ↦ r.2 == 0 || looseB R s0 [] r), ("stackX", fun _ ↦ regionsApartB (stk :: ps :: v.heap.blocks) (dSh R s)), ("ps", fun _ ↦ psAtB R s a v), ("sponge", fun _ ↦ spongeIsB s a sp),
    ("ids", fun _ ↦ (List.range s0.threadCount).all fun i ↦ let w := s0.tbs i + addrOf workerIdDtpoffLabel
      i == 0 || !s0.started i || wordVal s0 w 8 != i || wordAtB s w 8 i),
    ("new blocks", fun _ ↦ live.all fun b ↦ (s0.liveBV.getD []).contains b || looseB R s0 [] b)]

/-! ## The model's values -/

/-- `SliceAt 24 8 (F192At _) … a xs`. -/
def sliceEB (s : Stop) (a : BitVec 64) (xs : List E) : Bool :=
  decide (a ≠ 0) && decide (a.toNat % 8 = 0) && noWrapB a (24 * xs.length) && mappedAtB s a (24 * xs.length) && decide (eqEsOf s a xs.length = xs)

/-- A `Vec`'s length word `x` is `n`, within its capacity `cap`. -/
def lenB (x cap : BitVec 64) (n : Nat) : Bool := decide (x = BitVec.ofNat 64 n ∧ n ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)

/-- The model's shape. -/
def shOf (s0 : Stop) : ProverAsm.Model.KeccakGkr.Shape := ⟨at8 s0 (s0.reg .rsi) 64, at8 s0 (s0.reg .rsi) 72⟩

/-- The segment's challenges, and the sponge after them. -/
def segOf (s0 : Stop) : List E × Sponge := ProverAsm.Statement.Commit.X64.sampledN (fsOf s0 (s0.reg .rdx)) (shOf s0).segLog

def pointOf (s0 : Stop) : List E := (outputOf s0 (s0.reg .r9)).instance.drop 4 ++ (segOf s0).1

def firstOf (s0 : Stop) : LeanVM.Protocol.Verifier.KeccakClaim := ProverAsm.Model.KeccakGkr.firstClaim ((outputOf s0 (s0.reg .r9)).instance.take 4) (pointOf s0) (outputOf s0 (s0.reg .r9)).weights

def eqOf (s0 : Stop) : Array E := LeanVM.Prover.eqTable (outputOf s0 (s0.reg .r9)).instance

def cwOf (s0 : Stop) : Array E := ProverAsm.Model.KeccakGkr.slotWeights (shOf s0) (firstOf s0) 1 ((shOf s0).segments - 1)

def ptLenOf (s0 : Stop) : Nat := (shOf s0).nLog - 4 + (segOf s0).1.length

/-- `tailBl`. -/
def tailBlOf (s0 : Stop) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  (g 38, 24 * ptLenOf s0) :: (g 43, 38400) :: (g 52, 24 * (g 51).toNat) :: (g 61, 24 * (g 60).toNat) :: if (shOf s0).segLog = 0 then [] else [(g 36, 24 * (g 35).toNat)]

/-- **`P267`** by its fields, without `run`. -/
def p267Parts (s0 s : Stop) (g : Nat → BitVec 64) : Parts :=
  let rd := proveRd s0; let o := s0.reg .r9; let bl := tailBlOf s0 g
  [("df", fun _ ↦ dfB s), ("g30", fun _ ↦ decide (g 30 = BitVec.ofNat 64 (shOf s0).depth)), ("g31", fun _ ↦ decide (g 31 = BitVec.ofNat 64 (shOf s0).nLog)), ("disj", fun _ ↦ disjointB bl),
    ("seg", fun _ ↦ sliceEB s (g 36) (segOf s0).1), ("segLen", fun _ ↦ lenB (g 37) (g 35) (segOf s0).1.length), ("segCap0", fun _ ↦ decide ((shOf s0).segLog = 0 → g 35 = 0)),
    ("point", fun _ ↦ sliceEB s (g 38) (pointOf s0)), ("pointLen", fun _ ↦ decide ((pointOf s0).length = ptLenOf s0 ∧ g 39 = BitVec.ofNat 64 (ptLenOf s0))),
    ("clone", fun _ ↦ sliceEB s (g 43) (outputOf s0 o).weights), ("weightsLen", fun _ ↦ decide ((outputOf s0 o).weights.length = 1600)),
    ("mu", fun _ ↦ sliceEB s (s0.reg .rsp - BitVec.ofNat 64 2008 + BitVec.ofNat 64 1576) (firstOf s0).mu),
    ("eq", fun _ ↦ sliceEB s (g 52) (eqOf s0).toList), ("eqLen", fun _ ↦ lenB (g 53) (g 51) (eqOf s0).size),
    ("cw", fun _ ↦ sliceEB s (g 61) (cwOf s0).toList), ("cwLen", fun _ ↦ lenB (g 62) (g 60) (cwOf s0).size),
    ("bw", fun _ ↦ sliceEB s0 (g 54) (outputOf s0 o).blockWeights.toList && insideB (g 54) (24 * (outputOf s0 o).blockWeights.toList.length) rd), ("bwLen", fun _ ↦ decide (g 55 = BitVec.ofNat 64 (outputOf s0 o).blockWeights.size)),
    ("inst", fun _ ↦ sliceEB s0 (g 41) (outputOf s0 o).instance && insideB (g 41) (24 * (outputOf s0 o).instance.length) rd), ("g56", fun _ ↦ decide (g 56 = BitVec.ofNat 64 (24 / (shOf s0).depth))),
    ("bws", fun _ ↦ decide ((outputOf s0 o).blockWeights.size = 64 * 2 ^ (shOf s0).slotLog)), ("blPos", fun _ ↦ bl.all fun b ↦ decide (0 < b.2))]

/-! ## The premises -/

/-- `Out` at the cut, besides the runtime's memory. -/
def out267 (R : Rec) (s0 : Stop) (S : Nat) : List (BitVec 64 × Nat) := (s0.reg .rsp - BitVec.ofNat 64 (S + proveFrame), S - 8) :: outW R s0

end

/-- A premise of `At267` at the stops `e` (the entry) and `id`; `f`: the parts that give it. The recorded stop is checked first; if only the kernel's `rseq` bytes make it fail, the answer says so (`Stop.offRseq`).
No part at all is a failure: then the name of the field is wrong. -/
def cut267Premise (key e id : String) (f : [Host] → Rec → Stop → Stop → Nat → PsView → Parts) : Premise :=
  { name := key, stops := [e, id], check := fun c ↦ c.at e fun s0 ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let s0 := s0.quiet; let S := buildStack s0 - proveFrame
      if decide (2 ≤ s0.threadCount) && !s0.startedB then (.notChecked "a worker has not started: its record is not known", "")
      else match psOf s0 (s0.reg .rdx) with
        | none => (.fails s!"no ProverState at {(s0.reg .rdx).toNat}", "")
        | some v => s.quiet.offRseq s0 fun s ↦
          let g := g267 s0 s; let parts := f c.rcd s0 s S v; let bad := parts.filter fun p ↦ !p.2 ()
          (verdictOf (!parts.isEmpty && bad.isEmpty) s!"fail: {bad.map (·.1)} of {parts.length}; {cutMatchWhy s c267 g}",
            s!"S = {S}; the ghosts from the cut's words: depth {g 30}, n_log {g 31}, segment {g 35} {g 36} {g 37}, point {g 38} {g 39}, instance {g 41}, weights {g 43}, eq {g 51} {g 52} {g 53}, block weights {g 54} {g 55}, \
              segments {g 56}, committed weights {g 60} {g 61} {g 62}; {(s0.liveBV.getD []).length} and {(s.liveBV.getD []).length} live blocks; the other threads' stacks are the runtime's") }

/-- The field `p` of `At2` at 267. -/
def at267Premise (key e id p : String) : Premise :=
  cut267Premise key e id fun R s0 s S v ↦ (cutParts R s0 s 2008 c267 (g267 s0 s) (out267 R s0 S) (lineRanges s0 ++ v.heap.proof.block 1)).filter (·.1 == p)

/-- The place of the code. -/
def at267Pc (key e id : String) : Premise := cut267Premise key e id fun _ _ s _ _ ↦ [("pc", fun _ ↦ (placeOf ProverX64V3Clmul.KeccakGkr.WitnessProve.code).any fun k ↦ pcB s (k + 267))]

/-- `P267`. -/
def p267Premise (key e id : String) : Premise :=
  cut267Premise key e id fun R s0 s S v ↦ let g := g267 s0 s; runParts R s0 s S v (tailBlOf s0 g) (segOf s0).2 ++ p267Parts s0 s g

end

end ProverX64V3Clmul.Runtime.RealRun
