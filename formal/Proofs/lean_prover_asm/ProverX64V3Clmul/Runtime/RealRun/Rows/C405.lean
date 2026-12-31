module

public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# C4.05 on a record: a claim's loops of `GatheredPass::run`

The theorem (`Deployment.C4.Target.C405`) has the premises of the job (`Site`, `GrowOk`, `LaneOk`, the tasks), of the claim (`ClaimOf`, `Still`), and of the state at the loop's head (`AtOctet`, the runtime's
ghost state).

**Two stops** of one thread:
- `gp_claim`: the closure's entry (directive 0), the first arrival: `m0`, and the dispatch's memory;
- `gp_octet`: directive 941 (`AtOctet.pc`, the octet loop's head), the first arrival after `gp_claim` of the same thread: `st`, with `t = 0`.

**Ghosts**: `k`: the closure's place. `y`, `c`, `D`, `γ`, `line`, `len`: as `GatheredClaim.lean` says. `N`: `claimN`. `D.stop`: `AtStop`.

Only the trace `recursion` has a commitment that is large enough for the gathered pass on the lanes.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun (GJob)

@[expose] public section

def runClosure0Sym : String := "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_"

/-- The ghosts that the entry gives, as text. -/
def claimText [Kraken.Labels] (s : Stop) : String :=
  let y := gjobOf s; let c := claimOf s
  s!"T = {s.threadCount}, claim {c.start}..{c.stop} of worker {c.worker}; D {y.gp.D}, layer {y.gp.layer}, g {y.gp.g}, numNtts {y.gp.numNtts}, firstRow {y.gp.firstRow}, held {y.gp.held}; msg {y.msgPtr.toNat}, " ++
    s!"len {y.len}, nLanes {y.nLanes}, stream {y.stream}, env {y.env.toNat}, pass {y.pass.toNat}, w {y.w.toNat}; tasks {(poolJobOf s).tasks}"

/-- A check at the entry, by its parts. -/
def atClaim (key : String) (parts : Host → Rec → Stop → Parts) : Premise :=
  { name := key, stops := ["gp_claim"], check := fun c ↦ c.at "gp_claim" fun s ↦ c.onHost fun h ↦ letI : Host := h
      let s := s.byWorker
      match (parts h c.rcd s).filter (!·.2 ()) with
      | [] => (.holds, claimText s)
      | bad => (.fails (", ".intercalate (bad.map (·.1))), claimText s) }

/-- A check of the job alone. -/
def onJob (key : String) (f : GJob → Bool) : Premise := atClaim key fun h _ s ↦ letI : Host := h; [(claimText s, fun _ ↦ f (gjobOf s))]

/-- A check at the two stops, by its parts; `text`: the ghosts at the loop's head. -/
def atLoop (key : String) (parts : Host → Rec → Stop → Stop → Parts) : Premise :=
  { name := key, stops := ["gp_claim", "gp_octet"], check := fun c ↦ c.at "gp_claim" fun s0 ↦ c.at "gp_octet" fun s ↦ c.onHost fun h ↦ letI : Host := h
      let s0 := s0.byWorker; let s := s.byWorker; let l := claimLine s0 s
      let g := s!"line = ({l.1.toNat}, {l.2}), len = {claimLen s0 s}, cell = {(claimCell s0).toNat}, rsp0 = {(s0.reg .rsp).toNat}, rsp = {(s.reg .rsp).toNat}, {(s.liveBV.getD []).length} live blocks"
      match (parts h c.rcd s0 s).filter (!·.2 ()) with
      | [] => (.holds, g)
      | bad => (.fails (", ".intercalate (bad.map (·.1))), g) }

/-- The words of the frame, each a part. -/
def framePartsOf (s0 s : Stop) (ws : List (Nat × BitVec 64)) : Parts :=
  ws.map (fun w ↦ (s!"the word at {w.1} is {wordVal s (frOf s0 w.1) 8}, not {w.2.toNat}", fun _ ↦ wordAtB s (frOf s0 w.1) 8 w.2.toNat)) ++ [("the return address", fun _ ↦ retB s0 s)]

/-- **C4.05.** -/
def c405 : Row where
  id := "C4.05"
  thm := "Deployment.C4.Target.C405"
  work := ["C4.05"]
  stops := [
    { id := "gp_claim", sym := some runClosure0Sym, directive := some 0 },
    { id := "gp_octet", sym := some runClosure0Sym, directive := some 941, after := some "gp_claim", sameThread := true }]
  premises := [
    placedPremise "Placed" ProverX64V3Clmul.Ntt.RunClosure0.code, codeAt runClosure0Sym "gp_claim",
    .notChecked "LoopCalls" "contracts of Stage::fill, run_layers and the stage's layers over all states",
    atClaim "Site.ok" fun h R s ↦ letI : Host := h; entryParts R s,
    atClaim "Site.entry" fun h _ s ↦ letI : Host := h; [("the vtable's function", fun _ ↦ decide ((poolJobOf s).entry = Kraken.label! ProverX64V3Clmul.Ntt.RunClosure0.entryLabel))],
    atClaim "Site.data" fun h _ s ↦ letI : Host := h; [("the pool's word", fun _ ↦ decide ((poolJobOf s).data = (gjobOf s).env))],
    atClaim "Site.inv" fun h _ s ↦ letI : Host := h; invParts s (gjobOf s),
    onJob "Site.envNw" fun y ↦ noWrapB y.env 32,
    onJob "Site.passNw" fun y ↦ noWrapB y.pass 193,
    atClaim "Site.bytes" fun h R s ↦ letI : Host := h; siteBytesParts R s (gjobOf s),
    atClaim "Site.tls" fun h _ s ↦ letI : Host := h; let t := addrOf scratchTlsIndexLabel
      [(s!"the index is at {t.toNat}, its word at 8 is {wordVal s (t + 8#64) 8}", fun _ ↦ mappedAtB s t 16 && noWrapB t 16 && wordAtB s (t + 8#64) 8 0)],
    atClaim "Site.dtp" fun h _ _ ↦ letI : Host := h; [("off", fun _ ↦ decide (BitVec.ofNat 64 scratchOff = addrOf scratchDtpoffLabel))],
    onJob "Site.gpOk" fun y ↦ gpOkB y.gp,
    onJob "Site.winNw" fun y ↦ decide (y.winLen ≤ 2 ^ 64),
    atClaim "Site.winOff" fun h _ s ↦ letI : Host := h; [("winOffB", fun _ ↦ winOffB s (gjobOf s))],
    atClaim "Site.cxa" fun h _ _ ↦ letI : Host := h; [("the function is at 0", fun _ ↦ decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0))],
    onJob "Site.room" fun _ ↦ decide (claimBudget + 568 ≤ claimS),
    onJob "GrowOk.room" fun _ ↦ decide (claimBudget + 640 ≤ claimS),
    atClaim "GrowOk.cells" fun h _ s ↦ letI : Host := h; [("cellsGotB", fun _ ↦ cellsGotB s)],
    onJob "GrowOk.small" fun y ↦ decide (y.gp.g ≤ 18),
    onJob "GrowOk.fits" fun y ↦ decide (y.need ≤ 2 ^ 61),
    onJob "LaneOk.ptr" fun y ↦ decide (y.msgPtr ≠ 0#64),
    onJob "LaneOk.eight" fun y ↦ decide (y.gp.numNtts % 8 = 0),
    onJob "LaneOk.pos" fun y ↦ decide (0 < y.gp.numNtts),
    onJob "LaneOk.lanes" fun y ↦ decide (y.nLanes ≤ y.gp.numNtts),
    onJob "LaneOk.data" fun y ↦ decide (0 < y.nLanes),
    onJob "LaneOk.words" fun y ↦ decide (y.len = y.nLanes * y.gp.B),
    onJob "LaneOk.step" fun y ↦ decide (8 ≤ y.gp.step),
    onJob "LaneOk.dim" fun y ↦ decide (y.gp.D ≤ 63),
    onJob "LaneOk.dom" fun y ↦ decide (y.gp.firstRow + y.gp.held ≤ 2 ^ y.gp.D),
    onJob "LaneOk.align" fun y ↦ !y.stream || decide (y.w.toNat % 64 = 0),
    onJob "LaneOk.winRec" fun y ↦ noWrapB y.win windowBytes,
    onJob "LaneOk.base" fun y ↦ noWrapB y.basep 8,
    onJob "LaneOk.ntt" fun y ↦ noWrapB y.ntt nttBytes,
    atClaim "LaneOk.tabs" fun h _ _ ↦ letI : Host := h; transformTables.map fun t ↦ (t.1, fun _ ↦ noWrapB (addrOf t.1) t.2.length && decide ((addrOf t.1).toNat % tableAlign t.1 = 0)),
    atClaim "tasks" fun h _ s ↦ letI : Host := h; [("step / 8", fun _ ↦ decide ((poolJobOf s).tasks = (gjobOf s).gp.step / 8))],
    onJob "le" fun _ ↦ decide (claimBudget + claimN ≤ claimS),
    onJob "forall" fun _ ↦ true,
    atClaim "ClaimOf.lt" fun h _ s ↦ letI : Host := h; [("start < stop", fun _ ↦ decide ((claimOf s).start < (claimOf s).stop))],
    atClaim "ClaimOf.le" fun h _ s ↦ letI : Host := h; [("stop ≤ tasks", fun _ ↦ decide ((claimOf s).stop ≤ (poolJobOf s).tasks))],
    atClaim "ClaimOf.lt#2" fun h _ s ↦ letI : Host := h; [("worker < T, of the arriving thread", fun _ ↦ decide ((claimOf s).worker < s.threadCount) && s.tbs (claimOf s).worker == BitVec.ofNat 64 s.thread.fsBase)],
    atClaim "Still.pre" fun h _ s ↦ letI : Host := h; claimPreParts s,
    atClaim "Still.stk" fun h _ s ↦ letI : Host := h; [("chosen", fun _ ↦ decide (s.reg .rsp = stkOf s (claimOf s).worker))],
    atLoop "Still.mem" fun h _ s0 s ↦ letI : Host := h; stillMemParts s0 s (gjobOf s0) (claimOf s0),
    atLoop "Still.frame" fun h _ s0 s ↦ letI : Host := h; framePartsOf s0 s (bodyWordsOf s0 (gjobOf s0) (claimCell s0)),
    atLoop "le#2" fun h _ s0 s ↦ letI : Host := h; [("need ≤ 8 * len", fun _ ↦ decide ((gjobOf s0).need ≤ 8 * claimLen s0 s))],
    atLoop "AtOctet.pc" fun h _ _ s ↦ letI : Host := h; [("pc", fun _ ↦ (placeOf ProverX64V3Clmul.Ntt.RunClosure0.code).any fun k ↦ pcB s (k + 941))],
    atLoop "AtOctet.rsp" fun _ _ s0 s ↦ [("RSP", fun _ ↦ decide (s.reg .rsp = frOf s0 8))],
    atLoop "AtOctet.df" fun _ _ _ s ↦ [("DF", fun _ ↦ dfB s)],
    atLoop "AtOctet.rax" fun _ _ _ s ↦ [(s!"RAX is {(s.reg .rax).toNat}", fun _ ↦ decide (s.reg .rax = 0#64))],
    atLoop "AtOctet.r15" fun h _ s0 s ↦ letI : Host := h; [("R15", fun _ ↦ decide (s.reg .r15 = (gjobOf s0).pass))],
    atLoop "AtOctet.r12" fun h _ s0 s ↦ letI : Host := h; [("R12", fun _ ↦ decide (s.reg .r12 = (gjobOf s0).ntt))],
    atLoop "AtOctet.loop" fun h _ s0 s ↦ letI : Host := h; let y := gjobOf s0
      framePartsOf s0 s (loopWordsOf s0 y (claimCell s0) (claimLine s0 s)) ++ [("the stream byte", fun _ ↦ wordAtB s (frOf s0 23) 1 (if y.stream then 1 else 0))],
    atLoop "AtOctet.byte" fun _ _ s0 s ↦ [("the word at 240", fun _ ↦ wordAtB s (frOf s0 240) 8 0)],
    atLoop "AtOctet.scr" fun h _ s0 s ↦ letI : Host := h; [("scratchFB", fun _ ↦ scratchFB s (claimCell s0) (claimLine s0 s) (2 ^ 64 - 1) (claimLen s0 s))],
    atLoop "tok" fun h _ s0 s ↦ letI : Host := h; [("chosen", fun _ ↦ decide (tokOf s0 s (claimOf s0).worker = lineTok (claimLine s0 s)))],
    atLoop "GhostOk.RtAt" fun h R _ s ↦ letI : Host := h; [("rtPreB", fun _ ↦ rtPreB R s 8)],
    atLoop "GhostOk.forall" fun h _ s0 s ↦ letI : Host := h; [("tokLiveB", fun _ ↦ tokLiveB s0 s)],
    atLoop "GhostOk.forall#2" fun h _ s0 s ↦ letI : Host := h; [("tokApartB", fun _ ↦ tokApartB s0 s)],
    atLoop "GhostOk.forall#3" fun _ _ _ _ ↦ [],
    atLoop "Solid" fun h R s0 s ↦ letI : Host := h; solidParts R s0 s,
    atLoop "forall#2" fun h R s0 s ↦ letI : Host := h; [("rtMemB", fun _ ↦ (lineTok (claimLine s0 s)).all (rtMemB R s0))]]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
