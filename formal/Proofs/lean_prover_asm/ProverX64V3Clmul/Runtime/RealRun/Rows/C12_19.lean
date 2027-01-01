module

public import ProverX64V3Clmul.Runtime.RealRun.Kept
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910

/-!
# C12.19 on a record of two calls

The premises of `readyAfterReturnLate` and `nextWarmEntryAfterLate` (`Shim/C12/NextCallTarget.lean`) on the trace `twice`: one process that calls Prove two times from one thread, with the same input.

**Three stops**: `call`, the first entry; `ret1`, the first call's return; `call2`, the second entry. **The workers stand still during the whole first
call** (`alone`), as a scheduler may let them: the dispatcher does all work itself, and no worker has started at its return. They run between `ret1` and `call2`. So the record has late starts, which a free run has
not (there all workers are asleep at `ret1`, and they write nothing up to `call2`). The other traces have one call, so the rows are judged on `twice` alone.

**Ghosts**: `Kept.lean` has those at `ret1`. `mr`: the state at `ret1`. `b`, `x`, `R`, `M0`, `t0`: the first call's, as in the row P.05. `b'`, `x'`, `R'`: the second call's, read in the same way at `call2`.

**The lemmas are in `KeptOf.lean`**: `keptState_of`, `poolNames_of`, `late_of`, `between_of`, `callerInput_of`, `callOff_of`. They hold where `TABLE` is not built, as on `twice`. With a built table a true
check is `not checked`.

**`Between` is two steps**: the workers' (`Late`), then the caller's. `m` of `readyAfterReturnLate` is the memory between them, which no stop has: it is `call2`'s with the caller's stack as at `ret1`.

**Not checked**: the runtime's invariant, a model choice; that `TABLE`'s bytes, if it is built, are those of the model's table.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64

@[expose] public section

def twoCallStops : List StopReq :=
  [{ id := "call", sym := some proveSym, directive := some 0 }, { id := "ret1", after := some "call", ret := true, alone := true }, { id := "call2", sym := some proveSym, directive := some 0, nth := 2 }]

/-- The names of the parts that are false. -/
def falseParts (ps : Parts) : String := ", ".intercalate ((ps.filter fun p ↦ !p.2 ()).map (·.1))

/-- The answer of a check by parts. `cold`: `TABLE` is not built, which the lemmas need. -/
def partsVerdict (bad : String) (cold : Bool) : Verdict :=
  if !bad.isEmpty then .fails bad else if cold then .holds else .notChecked "open: TABLE is built here, and no check compares its bytes with the model's table"

/-- A check by parts at `ret1`, with the other threads' stacks the runtime's. `table`: its lemma needs that `TABLE` is not built. -/
def atRet (key : String) (table : Bool) (ps : (_ : Host) → List (BitVec 64) → Rec → Stop → Parts) : Premise :=
  { name := key, stops := ["ret1", "call2"], check := fun c ↦ c.at "ret1" fun s0 ↦ c.at "call2" fun s1 ↦ c.onHost fun h ↦ letI : Host := h
    let rs := recordsOf s0 s1; let sp := spawnBlocks rs s0; let s := s0.without sp; let bad := falseParts (ps h rs c.rcd s); let pend := fun (s : Stop) ↦ (othersOf s).filter fun i ↦ !s.started i
    (partsVerdict bad (!table || tableColdB s), s!"{s.poolText c.rcd}; not started at ret1: {pend s}, at call2: {pend s1}; TABLE built: {!tableColdB s}; M: {(heldRanges rs s).length} regions; the spawns' blocks: {sp.map (·.2)}; the recorder held the workers still during the FIRST call only (a schedule, chosen)") }

/-- The second call's objects, which are the caller's at both stops. -/
def laterObjs (s : Stop) : List (BitVec 64 × Nat) := match decodeInput s (s.reg .rdi) with
  | .error _ => []
  | .ok D => laterOwn s D

/-- A check by parts at `ret1` and `call2`. `table`: its lemma needs that `TABLE` is not built. -/
def atBoth (key : String) (table : Bool) (ps : (_ : Host) → List (BitVec 64) → Rec → Stop → Stop → Parts) : Premise :=
  { name := key, stops := ["ret1", "call2"], check := fun c ↦ c.at "ret1" fun s0 ↦ c.at "call2" fun s1 ↦ c.onHost fun h ↦ letI : Host := h
    let rs := recordsOf s0 s1; let sp := spawnBlocks rs s0; let s := s0.without sp; let s2 := s1.without sp; let bad := falseParts (ps h rs c.rcd s s2)
    (partsVerdict bad (!table || tableColdB s2), s!"{lateChanged rs s s2} bytes of LateFree changed; the caller's stack {(callerRange s).1.toNat}, {(callerRange s).2}") }

/-- A check by parts at `call2` that reads the second call's input. The runtime's state there is the one that `Between` ends in. `table`: its lemma needs that `TABLE` is not built. -/
def atCall2 (key : String) (table : Bool) (ps : (_ : Host) → List (BitVec 64) → Rec → Stop → Stop → InputDec → Parts) : Premise :=
  { name := key, stops := ["ret1", "call2"], check := fun c ↦ c.at "ret1" fun s0 ↦ c.at "call2" fun s1 ↦ c.onHost fun h ↦ letI : Host := h
    let rs := recordsOf s0 s1; let sp := spawnBlocks rs s0; let s := s1.without sp
    match decodeInput s (s.reg .rdi) with
    | .error e => (.fails s!"rdi = {(s.reg .rdi).toNat}: {e}", "")
    | .ok D => let bad := falseParts (ps h rs c.rcd (s0.without sp) s D); (partsVerdict bad (!table || tableColdB s), s!"b'.S = {callStack s}, buf = {(outBuf s).1.toNat}, cap = {(outBuf s).2}") }

def keptFields : List String := ["ready", "safe", "map", "image", "hole", "file", "loader", "execFile", "table", "tableApart", "keys", "objects"]
def lateFields : List String := ["rt", "live", "threads", "own", "kept", "same", "hole", "woken", "ids"]

def keptPremises : List Premise := keptFields.map fun f ↦ atRet s!"KeptState.{f}" true fun h rs R s ↦ letI : Host := h; ((keptParts rs R s).lookup f).getD [("no such field", fun _ ↦ false)]

def rtAtPremises : List Premise :=
  [.notChecked "RtAt.Inv" "free: rt.Inv, a model choice", atRet "RtAt.LiveApart & RtAt.GotSlots" false fun h _ R s ↦ letI : Host := h; [("rtPreB", fun _ ↦ rtPreB R s 8)]]

/-- **C12.19**, the state after the workers' writes. -/
def c1219Late : Row where
  id := "C12.19:readyAfterReturnLate"
  thm := "Deployment.C12.Target.readyAfterReturnLate"
  work := ["C12.19"]
  stops := twoCallStops
  traces := ["twice"]
  premises := keptPremises ++ rtAtPremises ++ [
    atHost "ret1" "LinkOk" (fun h _ ↦ letI : Host := h; (linkParts ProverAsm.Contract.Prove.EntryImage.proveImageAll).all (·.2 ())) fun h _ ↦ letI : Host := h
      falseParts (linkParts ProverAsm.Contract.Prove.EntryImage.proveImageAll),
    atHost "ret1" "forall" (fun h s ↦ letI : Host := h; regionsApartB execObjs.readOnly (ProverAsm.Contract.Prove.EntryImage.proveImageAll.writable ++ ProverAsm.Contract.Prove.EntryImage.proveImageAll.cells (s.tbs 0)))
      fun _ _ ↦ "the executor's objects meet the writable image",
    atHost "ret1" "le" (fun h s ↦ letI : Host := h; decide (2 ≤ s.threadCount)) fun h s ↦ letI : Host := h; s!"T = {s.threadCount}",
    atRet "PoolNames" false fun h rs R s ↦ letI : Host := h; namesParts rs R s] ++
    lateFields.map fun f ↦ atBoth s!"Late.{f}" false fun h rs R s s2 ↦ letI : Host := h; ((lateParts rs (laterObjs s2) R s s2).lookup f).getD [("no such field", fun _ ↦ false)]

/-- **C12.19**, the second call's entry. -/
def c1219Next : Row where
  id := "C12.19:nextWarmEntryAfterLate"
  thm := "Deployment.C12.Target.nextWarmEntryAfterLate"
  work := ["C12.19"]
  stops := twoCallStops
  traces := ["twice"]
  premises := [onCallParts "LegalCall" fun _ ↦ true, onCallParts "ExecOnlyAt" fun p ↦ p.startsWith "LinkOk" || p.startsWith "FileAt" || p.startsWith "HeldApart"] ++ keptPremises ++ rtAtPremises ++ [
    atBoth "Between" true fun h rs R s s2 ↦ letI : Host := h
      (namesParts rs R s).map (fun p ↦ (s!"PoolNames: {p.1}", p.2)) ++ (lateParts rs (laterObjs s2) R s s2).flatMap (fun f ↦ f.2.map fun p ↦ (s!"Late.{f.1}: {p.1}", p.2)) ++ (callerParts rs s).map fun p ↦ (s!"CallerKeeps: {p.1}", p.2),
    .notChecked "+ Between: rt.Inv" "free: rt.Inv, a free predicate, after each of the two steps", .notChecked "rt" "free: b'.rt, chosen as b.rt", { placedPremise "Placed" ProverX64V3Clmul.Prove.LeanvmProverProve.code with name := "Placed" },
    atCall2 "CallerInput" false fun h _ R _ s D ↦ letI : Host := h; laterParts R s D,
    atCall2 "forall" true fun h rs _ s s2 D ↦ letI : Host := h
      [("an object of the second call meets a byte that the process keeps", fun _ ↦ regionsApartB (callObjs s2 D) (keptByteRanges rs s ++ execObjs.readOnly)), ("the live blocks changed", fun _ ↦ decide (s2.liveBV = s.liveBV))],
    { name := "+ one thread block", stops := ["call", "ret1", "call2"], check := fun c ↦ c.at "call" fun s ↦ c.at "ret1" fun s0 ↦ c.at "call2" fun s1 ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (s.tbs 0 == s0.tbs 0 && s0.tbs 0 == s1.tbs 0) s!"{(s.tbs 0).toNat}, {(s0.tbs 0).toNat}, {(s1.tbs 0).toNat}", "tb is one ghost for both calls") },
    codeAt proveSym "call2"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
