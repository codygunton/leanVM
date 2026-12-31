module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.Builder
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Alloc

/-!
# The keyed checks of the builder, the sponge and the `ProverState`

`Builder.lean`, `Transcript.lean` and `Alloc.lean`'s checks, as premises named by the key (`run.py premises CONSTANT`). Each takes the
stop `e`, the key `k`, and the register `rg` that holds the object.

- `builderAtK`, `builderPK`, `builderLiveK`: `BuilderAt m.dmem p lanes st np up ups fp` with `lanes = 4` (the tier's batch width) and the
  ghosts read off the builder (`bviewOf`); a property of those ghosts; the builder's non-empty buffers are live blocks of `σ`.
- `claimOnceK`, `onceErrnoK`, `errnoNotOwnedK`: the `Once` word and the claim vtable.
- `fsAtK`, `noGroundK`, `scalarK`, `proverStateK`, `rcFsDisjointK`: the sponge at a register, its `ground`, the scalar's three words, the
  `ProverState`, and the disjointness of the stack, the round constants, the sponge and one buffer.
- `regionsK`: `Regions σ m S rs` by `regionsB`; `regionsRoK`: `RegionsRo σ m S rs ts` by `regionsRoAtB`; `gotAtK`: `GotAt`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.TranscriptTier LeanVM.Parameters

@[expose] public section

/-- The tier's batch width, `lanes()` of `x86v3clmul`. -/
def tierLanes : Nat := 4

/-- The builder's ghosts at the register's value. -/
def bviewAt (rg : Stop → BitVec 64) (s : Stop) : BView := bviewOf s (rg s) tierLanes

/-- The ghosts' summary, for the row's output. -/
def bviewText (v : BView) : String :=
  s!"st: {v.st.numLeaves} leaves, cut {v.st.cut}, flags {if v.fp.isSome then "initialized" else "none"}; every node from the cut up written"

def builderAtK (e k : String) (rg : Stop → BitVec 64) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦
      let v := bviewAt rg s
      (verdictOf (builderAtB s (rg s) tierLanes v) (argsText s), bviewText v) }

def builderLiveK (e k : String) (rg : Stop → BitVec 64) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ (verdictOf (builderLiveB c.rcd s (rg s) (bviewAt rg s)) (argsText s), "σ from stop.live") }

def builderPK (e k : String) (rg : Stop → BitVec 64) (f : Stop → BView → Bool) : Premise :=
  atStop e k (fun s ↦ f s (bviewAt rg s)) argsText "the builder's ghosts, read off its words"

@[nospecialize, noinline] def onceErrnoOkL (L : Kraken.Labels) (s : Stop) (S : Nat) (w : BitVec 64) : Bool := @onceErrnoOkB L s S w

@[nospecialize, noinline] def claimOnceVtableAtL (L : Kraken.Labels) (s : Stop) : Bool := @claimOnceVtableAtB L s

@[nospecialize, noinline] def errnoNotOwnedL (L : Kraken.Labels) (R : Rec) (s : Stop) : Bool := notOwnedB R s (@gotAddr L "__errno_location") 8

def claimOnceK (e k : String) : Premise :=
  { name := k, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ (verdictOf (claimOnceVtableAtL (labelsOnce h) s) (argsText s), "") }

def onceErrnoK (e k : String) (rg : Stop → BitVec 64) (o : Nat) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦
      (verdictOf (onceErrnoOkL (labelsOnce h) s libStackW2 (rg s + BitVec.ofNat 64 o)) (argsText s), s!"S = {libStackW2}") }

def errnoNotOwnedK (e k : String) : Premise :=
  { name := k, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ (verdictOf (errnoNotOwnedL (labelsOnce h) c.rcd s) (argsText s), "σ from stop.live") }

/-- `Disjoint [stackRegion m n, (rcAddr, rcSize), (fs, 240), (b, len)]`. -/
@[nospecialize, noinline] def rcFsDisjointL (L : Kraken.Labels) (s : Stop) (n : Nat) (fs b : BitVec 64) (len : Nat) : Bool :=
  disjointB [(s.reg .rsp - BitVec.ofNat 64 n, n + 8), (@ProverAsm.Statement.TranscriptTier.rcAddr L, ProverAsm.Statement.TranscriptTier.rcSize), (fs, 240), (b, len)]

def rcFsDisjointK (e k : String) (n : Nat) (fs b : Stop → BitVec 64) (len : Nat) : Premise :=
  { name := k, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ (verdictOf (rcFsDisjointL (labelsOnce h) s n (fs s) (b s) len) (argsText s), "") }

/-- `FsAt m.dmem fs sponge`, the sponge read off its bytes (`fsOf`); with `noGround`, also `sponge.ground = none`. -/
def fsAtK (e k : String) (rg : Stop → BitVec 64) (noGround : Bool) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦
      let sp := fsOf s (rg s)
      (verdictOf (fsAtB s (rg s) && (!noGround || sp.ground.isNone)) (argsText s), s!"sponge: {sp.pending.length} scalars waiting, ground {sp.ground.isSome}") }

def noGroundK (e k : String) (rg : Stop → BitVec 64) : Premise :=
  atStop e k (fun s ↦ (fsOf s (rg s)).ground.isNone) argsText "the sponge, read off its bytes"

/-- `BytesAt m.dmem xa x.toBytes`: the scalar's three words at the register. -/
def scalarK (e k : String) (rg : Stop → BitVec 64) : Premise :=
  atStop e k (fun s ↦ let xa := rg s; bytesB s xa (E.ofLimbs (K.ofLane (wordOf s xa 0)) (K.ofLane (wordOf s xa 1)) (K.ofLane (wordOf s xa 2))).toBytes)
    argsText "x: the three words at the register"

def regionsK (e k : String) (S : Nat) (rs : Host → Stop → List (BitVec 64 × Nat)) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (regionsB c.rcd s S (rs h s)) (argsText s), s!"S = {S}") }

def regionsRoK (e k : String) (S : Nat) (rs ts : Host → Stop → List (BitVec 64 × Nat)) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (regionsRoAtB c.rcd s S (rs h s) (ts h s)) (argsText s), s!"S = {S}") }

def gotAtK (e k : String) (S : Nat) (rs : Stop → List (BitVec 64 × Nat)) (syms : List String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (gotAtB s S (rs s) syms) (argsText s), s!"S = {S}") }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
