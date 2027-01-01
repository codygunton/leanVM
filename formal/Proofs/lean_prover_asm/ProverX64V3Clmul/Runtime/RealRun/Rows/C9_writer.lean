module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7R
public import ProverAsm.Witness.X64.Tramp.Interfaces
public import ProverAsm.Witness.X64.Lanes.Contract
public import ProverAsm.Contract.KeccakGkr.BlockLanes
public import ProverAsm.Model.KeccakGkr.Witness.Equiv

/-!
# C9.03 and C9.04: the committed Keccak witness's writers, on a record

- `C9.03` (`BlockLanesBeforePublication`): the entry of `block_lanes_into`, and the entry of `run`'s trampoline, a claim `x` read from RDI, RSI, RDX and the closure's words (`wrOf`). `x.R`, `x.W` are chosen: what the claim reads (its words, the inputs, the padding lanes, the tables), and the column. `S' = 43000`, `S = 44400`.
  Checks of the conclusion: at the first call of `linear` (591) and at the first fence (37) after the entry, on its thread, RSP+112 holds the claim's first task, and RDI and RSI are the frame's first two words.
- `C9.04` (`CommittedWriterReturn`): the build's start, S3's end (1856), then the inline call (2008) or the opening (1921) and the wait's end (1951), then 2009. Checks of the conclusion: the job in the pool at the opening, the generation one higher at 1951, the committed stack's other bytes not read here.
  **Which worker runs which claim is not in the theorem.** The check `+ claims on two threads` reads the first entries of the trampoline after the opening, on any thread: it holds if two of them are on different threads, and is `not checked` if the job has one task only.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3 ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7R
open ProverAsm.Statement.Keccak (linearStack linearTables positionsBytes)
open ProverAsm.Statement.Commit (off)

@[expose] public section

namespace C9Writer

def runCode : List Directive := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code
def padCode : List Directive := ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code

/-- The claim's ghosts, read at the trampoline's entry. -/
structure Wr where
  (data c w dp sl cp pd inp col pad : BitVec 64)
  (written depth nInputs n slots padLen start stop : Nat)

def ptr (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s a 8)

def wrOf (s : Stop) : Wr :=
  let data := s.reg .rdi; let c := ptr s data
  let w := ptr s c; let dp := ptr s (off c 24); let sl := ptr s (off c 32); let cp := ptr s (off c 40); let pd := ptr s (off c 48)
  { data, c, w, dp, sl, cp, pd, inp := ptr s (off c 8), col := ptr s cp, pad := ptr s pd, written := wordVal s w 8, depth := wordVal s dp 8, nInputs := wordVal s (off c 16) 8
    n := wordVal s (off cp 8) 8, slots := wordVal s (off cp 16) 8, padLen := wordVal s (off pd 8) 8, start := (s.reg .rsi).toNat, stop := (s.reg .rdx).toNat }

/-- The environment's words, by their places. -/
def Wr.places (x : Wr) : List (BitVec 64 × Nat) :=
  [(x.data, 8), (x.c, 56), (x.w, 8), (x.dp, 8), (x.sl, 8), (x.cp, 24), (x.pd, 16)]
def Wr.colR (x : Wr) : BitVec 64 × Nat := (x.col, 8 * (x.slots * x.n))
def Wr.inpR (x : Wr) : BitVec 64 × Nat := (x.inp, 200 * x.nInputs)
def Wr.padR (x : Wr) : List (BitVec 64 × Nat) := if x.written < x.n / 512 then [(x.pad, 8 * x.padLen)] else []
def Wr.show (x : Wr) : String :=
  s!"claim [{x.start}, {x.stop}), written {x.written}, depth {x.depth}, nInputs {x.nInputs}, n {x.n}, slots {x.slots}, padLen {x.padLen}, col {x.col}, inp {x.inp}, pad {x.pad}"

abbrev Tab := Label × List UInt8 × Nat

def rdTabs : List Tab :=
  ProverAsm.Witness.X64.Tramp.runTables ++ ProverAsm.Witness.X64.Lanes.lanesTables ++
    (linearTables ++ [(ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes)]).map fun t ↦ (t.1, t.2, ProverAsm.Statement.tableAlign t.1)

def tabR [Kraken.Labels] (t : Tab) : BitVec 64 × Nat := (addrOf t.1, t.2.1.length)

/-- `TablesIn`. -/
def tablesInB [Kraken.Labels] (s : Stop) (ts : List Tab) : Bool :=
  ts.all fun t ↦ bytesB s (addrOf t.1) t.2.1 && noWrapB (addrOf t.1) t.2.1.length && decide ((addrOf t.1).toNat % t.2.2 = 0)

/-- `PadLanes.padVal`: slot `k` of the padding block is lane `k mod 25` of the zero state after `depth · (k / 25)` rounds, in each of its 512 instances (`padVal_of`). -/
def padValB (s : Stop) (x : Wr) : Bool :=
  (List.range x.slots).all fun k ↦
    let w := LeanVM.Semantics.Keccak.lane (LeanVM.Prover.roundsOf 0 (x.depth * (k / 25)) LeanVM.Prover.zeroState) (k % 25)
    (List.range 512).all fun i ↦ wordAtB s (x.pad + BitVec.ofNat 64 (8 * (512 * k + i))) 8 w.toNat

/-- **The check gives `PadLanes.padVal`**: the words of the model's padding block. -/
theorem padVal_of {s : Stop} {x : Wr} {shape : ProverAsm.Model.KeccakGkr.Witness.Shape} (hv : shape.Valid) (hd : shape.depth = x.depth) (hs : shape.slots = x.slots) (h : padValB s x = true) :
    ∀ k < x.slots, ∀ i < 512, ProverAsm.Runtime.WordAt s.data.dmem (x.pad + BitVec.ofNat 64 (8 * (512 * k + i))) 8
      ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto shape.depth #[] none ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col (k * 512 + i)).toNat := by
  intro k hk i hi
  simp only [padValB, List.all_eq_true, List.mem_range] at h
  rw [ProverAsm.Model.KeccakGkr.Witness.blockLanesInto_col hv (fun _ h ↦ by cases h) _ (by omega) hi, hd]
  exact wordAt_of (h k hk i hi)

/-- The ranges are apart. -/
def allOffB (rs rs' : List (BitVec 64 × Nat)) : Bool := regionsApartB (rs.filter (0 < ·.2)) (rs'.filter (0 < ·.2))

def stkS : Nat := 44400
def stkS' : Nat := 43000
def stk (s : Stop) : BitVec 64 × Nat := (s.reg .rsp - BitVec.ofNat 64 stkS, stkS + 8)

def onWr (id key : String) (f : (_ : Host) → Rec → Stop → Wr → Bool) (ghosts : String := "") : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ (verdictOf (f h c.rcd s (wrOf s)) (wrOf s).show, ghosts) }

end C9Writer

open C9Writer

def rowC9_03 : Row :=
  let p := symOf padCode; let e := symOf runCode
  let lin : StopReq := { id := s!"{e}@591=<{e}", sym := some e, directive := some 591, after := some e, sameThread := true }
  let fence : StopReq := { id := s!"{e}@37=<{e}", sym := some e, directive := some 37, after := some e, sameThread := true }
  let contract := fun (k : String) ↦ Premise.notChecked k "a contract over all states"
  let blTabs := ProverAsm.Statement.Build.X64.blockLanesTables
  let slot := fun (s : Stop) ↦ if wordVal s (s.reg .rdx) 8 = 0 then none else some (ptr s (off (s.reg .rdx) 8))
  let slotR := fun (s : Stop) ↦ ProverAsm.Contract.KeccakGkr.slotRegions (slot s)
  let w := fun key f ↦ onWr e key f
  let wg := fun key f g ↦ onWr e key f g
  let task := fun (q : StopReq) (what : String) ↦ ({ name := s!"+ [conclusion] {what}: RSP+112 holds the claim's first task", stops := [e, q.id], check := fun c ↦ c.at e fun s ↦ c.at q.id fun u ↦ (verdictOf (wordAtB u (u.reg .rsp + 112#64) 8 (wrOf s).start) s!"{wordVal u (u.reg .rsp + 112#64) 8} and {(wrOf s).show}", (wrOf s).show) } : Premise)
  { id := "C9.03", thm := "Deployment.C9.Target.BlockLanesBeforePublication", work := ["C9.03"]
    stops := [{ id := p, sym := some p }, { id := e, sym := some e }, lin, fence]
    premises := [placedPremise "c1:Placed" padCode, placedPremise "c1:Placed#2" ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code,
      placedPremise "c1:Placed#3" ProverX64V3Clmul.Keccak.WitnessXor.code, contract "c1:MallocSpec", contract "c1:CallocSpec", contract "c1:FreeSpec", contract "c1:MemcpySpec",
      .notChecked "c1:le" "free: S and S', the model's stacks", .notChecked "c1:le#2" "free: S', the model's stack", .notChecked "c1:le#3" "free: S', the model's stack",
      { name := "c1:pre.BlockLanesPre.RtPre", stops := [p], check := fun c ↦ c.at p fun s ↦ c.onHost fun h ↦ letI : Host := h; (verdictOf (rtPreB c.rcd s stkS) (argsText s), s!"S = {stkS}; {s.σText c.rcd}") },
      atStop p "c1:pre.BlockLanesPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) argsText,
      atStop p "c1:pre.BlockLanesPre.df" dfB fun _ ↦ "df is set",
      atStop p "c1:pre.BlockLanesPre.toNat" (fun _ ↦ true) argsText "depth := rsi, chosen",
      atStop p "c1:pre.BlockLanesPre.lt" (fun s ↦ decide (0 < (s.reg .rsi).toNat)) argsText,
      atStop p "c1:pre.BlockLanesPre.dvd" (fun s ↦ decide (24 % (s.reg .rsi).toNat = 0)) argsText,
      atStop p "c1:pre.BlockLanesPre.SlotAt" (fun s ↦ match slot s with
        | none => wordAtB s (s.reg .rdx) 8 0
        | some b => wordAtB s (s.reg .rdx) 8 1 && wordAtB s (off (s.reg .rdx) 8) 8 b.toNat && wordAtB s (off (s.reg .rdx) 16) 8 12800 && mappedAtB s b 2560000) argsText "slot: read off the tag at rdx",
      atStop p "c1:pre.BlockLanesPre.Mapped" (fun s ↦ mappedAtB s (s.reg .rdx) 24) argsText,
      atStop p "c1:pre.BlockLanesPre.Mapped#2" (fun s ↦ mappedAtB s (s.reg .rdi) 24) argsText,
      regionsK p "c1:pre.BlockLanesPre.Regions" stkS fun _ s ↦ [(s.reg .rdi, 24), (s.reg .rdx, 24)] ++ slotR s,
      atHost p "c1:pre.BlockLanesPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s stkS (blTabs ++ linearTables ++ ProverAsm.Statement.Keccak.keccakFTables)) fun _ ↦ argsText,
      atHost p "c1:pre.BlockLanesPre.RcAt" (fun h s ↦ letI : Host := h; rcAtB s) fun _ ↦ argsText,
      { name := "c1:pre.BlockLanesPre.forall", stops := [p], check := fun c ↦ c.at p fun s ↦ c.onHost fun h ↦ letI : Host := h
          let rs := ProverAsm.Statement.tableRegions (blTabs ++ linearTables) ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]
          (verdictOf (rs.all (fun r ↦ notOwnedB c.rcd s r.1 r.2) && allOffB rs (slotR s)) (argsText s), s.σText c.rcd) },
      .notChecked "c2:rt" "free: rt := x.rt", .notChecked "c2:S" "free: S := x.S",
      placedPremise "c2:Placed" runCode, placedPremise "c2:Placed#2" ProverX64V3Clmul.Keccak.WitnessXor.code,
      wg "c2:Ok.rdi & c2:Ok.rsi & c2:Ok.rdx & c2:Ok.words" (fun _ _ s x ↦ x.places.all fun r ↦ mappedAtB s r.1 r.2) "x is read from RDI, RSI, RDX and the closure's words, so these hold by the choice where the words are data memory",
      .notChecked "+ c1:pre.BlockLanesPre.RtPre: rt.Inv" "free: the runtime's invariant", .notChecked "+ c2:LonePre.rt: rt.Inv" "free: the runtime's invariant",
      w "c2:Ok.claim" fun _ _ _ x ↦ decide (x.start < x.stop),
      w "c2:Ok.stack" fun _ _ s _ ↦ stackB s stkS,
      w "c2:Ok.align" fun _ _ s _ ↦ decide ((s.reg .rsp).toNat % 16 = 8),
      w "c2:Ok.big" fun _ _ _ _ ↦ decide (stkS' + 1400 ≤ stkS),
      .notChecked "c2:Ok.budget" "free: rt.budget",
      w "c2:Ok.noWrap" fun _ _ _ x ↦ x.places.all fun r ↦ noWrapB r.1 r.2,
      w "c2:Ok.wordsOff" fun _ _ s x ↦ allOffB x.places [stk s],
      w "c2:Ok.closure" fun _ _ _ x ↦ noWrapB x.c 56,
      w "c2:Ok.got" fun h _ s _ ↦ letI : Host := h; runtimeSyms.all fun l ↦ slotBoundB s l && noWrapB (gotAddr l) 8 && allOffB [(gotAddr l, 8)] [stk s],
      wg "c2:Ok.offWords" (fun h _ _ x ↦ letI : Host := h; x.places.all fun r ↦ gotApartB r.1 r.2) "x.R has these bytes, by the choice",
      w "c2:Ok.df" fun _ _ s _ ↦ dfB s,
      w "c2:Ok.hn" fun _ _ _ x ↦ decide (x.n = 512 * (x.n / 512)),
      w "c2:Ok.stopLe" fun _ _ _ x ↦ decide (x.stop ≤ x.n / 512),
      w "c2:Ok.colNoWrap" fun _ _ _ x ↦ noWrapB x.colR.1 x.colR.2,
      w "c2:Ok.wordsCol" fun _ _ _ x ↦ allOffB x.places [x.colR],
      w "c2:Ok.colOff" fun h _ s x ↦ letI : Host := h; allOffB [x.colR] [stk s] && gotApartB x.colR.1 x.colR.2,
      .notChecked "c2:Ok.mineW" "free: x.W, chosen with the column",
      w "c2:Ok.colMapped" fun _ _ s x ↦ mappedAtB s x.colR.1 x.colR.2,
      w "c2:Ok.slotsPos" fun _ _ _ x ↦ decide (0 < x.slots),
      wg "c2:Ok.padOk" (fun h _ s x ↦ letI : Host := h; x.padR.all fun r ↦ r.1 != 0 && decide (x.padLen = 512 * x.slots) && noWrapB r.1 r.2 && mappedAtB s r.1 r.2 && allOffB [r] [x.colR, stk s] && gotApartB r.1 r.2 && padValB s x)
        "the words by padVal_of; without padding blocks nothing is asked",
      w "c2:Ok.inpNoWrap" fun _ _ _ x ↦ noWrapB x.inpR.1 x.inpR.2,
      w "c2:Ok.inpMapped" fun _ _ s x ↦ mappedAtB s x.inpR.1 x.inpR.2,
      w "c2:Ok.inpOff" fun h _ s x ↦ letI : Host := h; allOffB [x.inpR] [x.colR, stk s] && gotApartB x.inpR.1 x.inpR.2,
      w "c2:Ok.tables" fun h _ s _ ↦ letI : Host := h; tablesInB s rdTabs,
      w "c2:Ok.tabOff" fun h _ s x ↦ letI : Host := h; allOffB (rdTabs.map tabR) [x.colR, stk s] && (rdTabs.map tabR).all fun r ↦ gotApartB r.1 r.2,
      w "c2:Ok.linStack" fun _ _ _ _ ↦ decide (linearStack ≤ stkS'),
      w "c2:Ok.pdNoWrap" fun _ _ _ x ↦ noWrapB x.pd 16,
      w "c2:Ok.cpNoWrap" fun _ _ _ x ↦ noWrapB x.cp 24,
      wg "c2:Ok.valid" (fun _ _ _ x ↦ decide (512 ≤ x.n) && decide (0 < x.depth) && decide (24 % x.depth = 0)) "x.shape := the log of n, and the depth",
      w "c2:Ok.slots_eq" fun _ _ _ x ↦ decide (x.slots = 25 * (24 / x.depth)),
      wg "c2:Ok.depth_eq" (fun _ _ _ x ↦ decide (x.depth = 12)) "the prover's depth is 12",
      w "c2:Ok.n_eq & c2:Ok.nBlocks_eq" fun _ _ _ x ↦ decide (x.n = 2 ^ Nat.log2 x.n),
      w "c2:Ok.written_eq" fun _ _ _ x ↦ decide (x.written = (x.nInputs + 511) / 512),
      contract "c2:LanesSpec", contract "c2:LinearSpecIn", contract "c2:LoneLib",
      wg "c2:LonePre.rt" (fun h R s _ ↦ letI : Host := h; rtPreB R s stkS) "but rt.Inv, a free predicate; σ0 chosen from the stop",
      .notChecked "c2:LonePre.live" "free: cs := [], K := σ0.live", .notChecked "c2:LonePre.off" "free: cs := []",
      wg "c2:LonePre.use" (fun h R s x ↦ letI : Host := h; (x.places ++ [x.colR, x.inpR] ++ x.padR ++ rdTabs.map tabR).all fun r ↦ mappedAtB s r.1 r.2 && (r.2 == 0 || notOwnedB R s r.1 r.2)) "cs := []; σ0 chosen from the stop",
      w "c2:LonePre.got" fun h _ _ x ↦ letI : Host := h; gotApartB x.colR.1 x.colR.2,
      w "c2:LonePre.hole" fun _ _ s _ ↦ fits s.dataRegions && holeB s,
      .notChecked "c2:c2:le" "free: g, a task of the claim (the checks take x.start)", .notChecked "c2:c2:lt" "free: g, a task of the claim (the checks take x.start)",
{ name := "c2:c2:c2:lt", stops := [e], check := fun c ↦ c.at e fun s ↦
          let x := wrOf s
          if x.start < x.written then (.holds, "g := x.start") else (.notChecked "the claim's first task is a padding block: the theorem speaks of its fence, and of no call of linear", x.show) },
      w "c2:c2:c2:lt#2" fun _ _ _ x ↦ decide (x.depth < 24),
      task lin "the first call of linear", task fence "the first fence at a task's end",
      atStop lin.id "+ [conclusion] the first call of linear: RDI and RSI are the frame's first two words" (fun u ↦ u.reg .rdi == ptr u (u.reg .rsp) && u.reg .rsi == ptr u (u.reg .rsp + 8#64)) argsText] }

def rowC9_04 : Row :=
  let claims := (List.range 8).map fun i ↦ ({ id := s!"claim{i}", sym := some (symOf runCode), after := some "open", nth := i + 1 } : StopReq)
  let r := Row.gid {
    id := "C9.04", thm := "Deployment.C9.Target.CommittedWriterReturn", work := ["C9.04"]
    stops := [atD "build" proveCode 118, afterD "s3" proveCode 1856 "build", afterD "inline" proveCode 2008 "s3", afterD "open" proveCode 1921 "s3"] ++ claims ++
      [afterD "joined" proveCode 1951 "open", afterD "end" proveCode 2009 "s3"]
    premises := placedK ++ buildPreK "build" ++ [placedPremise "Placed#2" runCode, placedPremise "Placed#3" ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code,
      placedPremise "Placed#4" ProverX64V3Clmul.Keccak.WitnessXor.code,
      .notChecked "le" "free: rt.budget and S'', the model's stacks", .notChecked "le#2" "free: S'' and Sd, the model's stacks",
      stackK "le#3" "build" (39656 + 2728 + 768) "Sd + 768, at the least S''", .notChecked "le#4" "free: S'', the model's stack (39656 is the least)",
      .notChecked "DrainSpecMachine" "a contract over all states", .notChecked "LoneLib" "a contract over all states"] ++ cutK "AtT" "s3" 1856 ++ [
      { name := "+ [conclusion] 2009: RSP as at 1856", stops := ["s3", "end"], check := fun c ↦ c.at "s3" fun s ↦ c.at "end" fun u ↦ (verdictOf (u.reg .rsp == s.reg .rsp) s!"{u.reg .rsp}", "") }] }
  let ids := (r.stops.filter fun q ↦ q.sym == some (symOf runCode)).map (·.id)
  let at' := fun (d : Nat) ↦ ((r.stops.find? fun q ↦ q.directive == some d).map (·.id)).getD ""
  let calls := [at' 2008, at' 1921]
  let data := fun (s : Stop) ↦ s.reg .rsp + 928#64
  let tasks := fun (s : Stop) ↦ wordVal s (s.reg .rbp + BitVec.ofNat 64 (poolJob + 16)) 8
  { r with premises := r.premises ++ [
    { name := "+ [conclusion] the call: inline with RDI = RSP + 928 and RSI = 0, or the pool at RBP holds the closure at RSP + 928 and its tasks", stops := calls
      check := fun c ↦ match c.stop (at' 2008), c.stop (at' 1921) with
        | some s, _ => (verdictOf (s.reg .rdi == data s && s.reg .rsi == 0#64 && decide (0 < (s.reg .rdx).toNat)) (argsText s), s!"inline, {s.reg .rdx} tasks")
        | none, some s => (verdictOf (wordAtB s (s.reg .rbp + BitVec.ofNat 64 poolJob) 8 (data s).toNat && decide (0 < tasks s)) (argsText s), s!"on the pool, {tasks s} tasks")
        | none, none => if calls.all c.rcd.missed.contains then (.fails "neither directive 2008 nor 1921 is reached", "") else (.notReached calls, "") },
    { name := "+ [conclusion] the wait's end: RSP as at the opening, the generation one higher", stops := [at' 1921, at' 1951]
      check := fun c ↦ match c.stop (at' 1921), c.stop (at' 1951) with
        | some s, some u =>
          let p := s.reg .rbp
          (verdictOf (u.reg .rsp == s.reg .rsp && wordAtB u p 8 ((wordVal s p 8 + 1) % 2 ^ 64)) s!"{wordVal s p 8} and {wordVal u p 8}", s!"{wordVal s p 8} and {wordVal u p 8}")
        | some _, none => (.fails "the wait does not end", "")
        | none, _ => (.notChecked "the call is inline on this trace", "") },
    { name := "+ claims on two threads or more (not in the theorem)", stops := at' 1921 :: ids
      check := fun c ↦ match c.stop (at' 1921) with
        | none => (.notChecked "the call is inline on this trace", "")
        | some s =>
          let cs := (ids.filterMap c.stop).map fun u ↦ (u.tid, (u.reg .rsi).toNat, (u.reg .rdx).toNat)
          let g := s!"{tasks s} tasks; claims (thread, start, stop): {cs}"
          if 2 ≤ (cs.map (·.1)).eraseDups.length then (.holds, g) else if tasks s ≤ 1 then (.notChecked "the job has one task only", g) else (.fails "all recorded claims are on one thread", g) }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
