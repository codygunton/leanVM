module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.RunEntry
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910

/-!
# What `prove_to_segcuts` gives of C6.02's and C6.09's premises

A record has memory, not the model's run. `prove_to_segcuts` (`Execute/ExecOnce/SegCutsAtRun.lean`) goes from Prove's entry to the launch of the first dispatch of `segments::run`, with the cuts after it
(`DispatchCuts`): the call `c` has `StartPre` and `Layout` at its entry, the workers' join (2131) has `AtRan`, `SiteIn` and `LinksStatic`, and where the model's segments and their merge succeed the run comes to
`finish` (3625) with `AtFin`. A setup of the pool in the call keeps these (`GoesOn`). So the clauses on the model, the decoded plan and the reads of the walk's kits are not read from the record: they are
`by theorem`, and the theorem's premises at Prove's entry are checked on the same record (`callEntry`).

**What this does not cover.** The note of each such answer says it too (`segcutsNote`).

- The first dispatch of the first call only. Later dispatches are not checked.
- The theorem ends in one of several arms. That the run is in the arm of a dispatch, that its stops 2028 and 2131 are the theorem's launch and join, and that no launch came before, is suggested by the record, which has these stops in this
  call. It is not proved.
- At `finish` (3625) the theorem gives `AtFin` only if the model's segments and their merge succeed and the stacks fit (`z.Fit`). The stop at 3625 suggests the first. So C6.02's premise that they succeed (`exists`) is not
  given by the theorem; it is answered by counts over the whole call (`byCounts`), with one step that is not proved.
- The premises of the theorem that no run shows are assumed: the contracts of the C library, and `StartEnds`, the contract of our own `start`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.RunE

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk liveL)

@[expose] public section

/-- The entry of `leanvm_prover_prove`, `segments::run`'s entry, its workers' join, and `finish`'s start: one call. -/
def callStop : StopReq := { id := "call", sym := some proveSym, directive := some 0 }
def runStop : StopReq := { id := "segments_run@0", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 0 }
def setupStop : StopReq := { id := setupId, sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 2028, after := some runStop.id, sameThread := true }
def joinStop : StopReq := { id := "segments_run@2131", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 2131, after := some runStop.id, sameThread := true }
def finStop : StopReq := { id := "segments_run@3625", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 3625, after := some runStop.id, sameThread := true }

section
variable [Kraken.Labels]

/-- The blocks of the `L` outputs at `b`, by their headers: the array; each output's streams, counts, rows, fixups, overlay, links' table and `Vec`s, and lanes. An output that is `None` owns none. Its events and its seeds'
table are not read here. -/
def outsOwn (s : Stop) (b : BitVec 64) (L : Nat) : List Blk := (b, 584 * L) :: (List.range L).flatMap fun j ↦ let o := at' b (584 * j)
  if wordVal s o 8 = 2 ^ 64 - 1 then [] else hdrB s o 40 ++ hdrB s (at' o 24) 4 ++ rowSetB s (at' o 48) ++ hdrB s (at' o 312) 12 ++ ProverAsm.Runtime.HashTable.block 48 (Append.wb s (at' o 408)) (wordVal s (at' o 416) 8) ++ hdrB s (at' o 560) 200

/-- The outputs' blocks at the cut: at the join the array's address is the frame's word `536`, its bytes RBX; at `finish` the words `24` and `16`. -/
def outsAt (a : Stop) (fin : Bool) : List Blk :=
  if fin then outsOwn a (Append.wb a (Fin.fw a 24)) (wordVal a (Fin.fw a 16) 8) else outsOwn a (Append.wb a (Fin.fw a 536)) ((a.reg .rbx).toNat / 584)

/-- `GPowHdr.blocks` of `TABLE`, where it is built. -/
def tableBlks (s : Stop) : List Blk := (tableR s).drop 1

/-- **The clauses of `Sofar` that `baseParts` has not**, for the blocks `lv` that the headers show (the objects' and the outputs'); the plan's shared reads (`c.K.reads`, a part of `RoByte`) are not read. -/
def sofarRest (R : Rec) (e w a : Stop) (fin : Bool) : Parts :=
  let lv := (objB a (ma e) (ra e) (la e) ++ outsAt a fin).filter fun b ↦ decide (b.2 ≠ 0)
  let old := setOf (bl0 e); let live0 := setOf (liveL e ++ madeB e w a); let new := lv.filter fun b ↦ !old.contains (keyOf b); let mine := stk0 e :: objs e ++ lv
  let stat := runRoR ++ segRunRoRegions ++ SegWalk.segPoolRegions; let ro := ProverX64V3Clmul.Execute.ExecOnce.segRunImageRegions ++ [(pl e, 8)]; let tb0 := setOf (tableBlks e)
  let fromFree := fun (b : Blk) ↦ runtimeOrFreshB R e b || (bl0 e).any fun c ↦ insideB b.1 b.2 [c]
  [("sofar.swap.live: lv, the outputs' blocks too", fun _ ↦ let l := setOf (liveL a); lv.all fun b ↦ l.contains (keyOf b)),
    ("sofar.handed", fun _ ↦ new.all fun b ↦ fromFree b && sepB [b] [stk0 e] && noWrapB b.1 b.2),
    ("sofar.fresh: not live at the entry", fun _ ↦ new.all fun b ↦ !live0.contains (keyOf b)), ("sofar.fresh: not the pool's", fun _ ↦ needsNo a lv), ("sofar.fresh: off TABLE and what c.E reads", fun _ ↦ sepB lv (tableR a ++ envR)),
    ("sofar.wOk: not the runtime's", fun _ ↦ mine.all (offOwnB R a)), ("sofar.wOk: mapped", fun _ ↦ mine.all fun r ↦ mappedAtB a r.1 r.2), ("sofar.wOk: off TABLE, c.E's reads and the GOT", fun _ ↦ sepB mine (tableR a ++ envR ++ runtimeGotRanges)),
    ("sofar.image: static at the entry", fun _ ↦ areaB R e ro && sepB ro (walkW e)), ("sofar.image: off TABLE", fun _ ↦ sepB ro (tableR a)), ("sofar.image: the same bytes", fun _ ↦ ro.all fun r ↦ sameBytesB e a r.1 r.2),
    ("sofar.dispOff: off what a dispatch writes", fun _ ↦ sepB stat (siteW R e ++ setupW R e w)), ("sofar.dispOff: off what c.E reads", fun _ ↦ sepB (segRunRoRegions ++ SegWalk.segPoolRegions) envR),
    ("sofar.table", fun _ ↦ builtOrNotB a), ("sofar.tabReads", fun _ ↦ sepB envR (tableR a)), ("sofar.tabSrc", fun _ ↦ (tableBlks a).all fun b ↦ tb0.contains (keyOf b) || fromFree b)]
end

/-- The return of the call of `segments::run`, and the places that the run must not meet inside the call: `finish` a second time, the failed merge (4355), the four entries of a failed allocation. -/
def retStop : StopReq := { id := "segments_run@ret", after := some runStop.id, sameThread := true, ret := true }
def awayStops : List StopReq :=
  [{ finStop with id := "segments_run@3625#2", nth := 2 }, { id := "segments_run@4355", sym := some (symOf ProverX64V3Clmul.Execute.SegmentsRun.code), directive := some 4355, after := some runStop.id, sameThread := true }] ++
    ProverAsm.Statement.allocFailureEntries.map fun l ↦ { id := s!"alloc_failure:{l}", sym := some l, off := some 0, after := some runStop.id }

/-- The place of a stop in the record, whose stops are in the order of their arrival. -/
def placeIn (R : Rec) (q : StopReq) : Option Nat := R.stops.findIdx? fun s ↦ s.ret == q.ret && s.nth == q.nth && (q.ret || (s.sym == q.sym && s.directive == q.directive && s.off == (if q.directive.isSome then s.off else q.off)))

/-- **`exists`, by counts**: in this call of `segments::run` the run comes to `finish` (3625) once, and up to the return it meets neither the failed merge nor a failed allocation. By `ran_atFin` each run from the workers' join comes to one of these
places, and to `finish` with `AtFin`, in which the model's segments and their merge have succeeded. **The step that is not proved:** that the one arrival at 3625 is the state that `ran_atFin` speaks of. So the answer is never `holds`. -/
def byCounts (key : String) : Premise :=
  { name := key, stops := [runStop.id, joinStop.id, finStop.id, retStop.id], proved := false, check := fun c ↦ c.at joinStop.id fun _ ↦ c.at finStop.id fun _ ↦ c.at retStop.id fun _ ↦
      match placeIn c.rcd retStop, placeIn c.rcd finStop with
      | some r, some f =>
        let met := awayStops.filter fun q ↦ !(c.rcd.missed.contains q.id || (placeIn c.rcd q).any fun i ↦ decide (r < i))
        if f < r && met.isEmpty then (.notChecked "partly, by counts: in this call finish (3625) is reached once, and no failed merge (4355) and no failed allocation before the return; not proved: that this arrival is the one of ran_atFin", "")
        else (.notChecked s!"open: met inside the call: {met.map (·.id)}", "")
      | _, _ => (.notReached [retStop.id, finStop.id], "") }

/-- The premises of `prove_to_segcuts` at the stop `call`, by the names of `proveCallPremises`, for one stack `S` of `segments::run`'s callees, the rows' `c.S`. -/
def callAll : List Premise := ((proveCallPremises "B").filter fun p ↦ p.name != "LayoutSecs" && p.name != "Ne").map fun p ↦
  if p.name = "B.contracts.Contracts.RuntimeFits" then stackLe p.name (fun _ ↦ callBudget) fun _ ↦ Fin.cS + 5136 + 2896
  else if p.name = "B.once" then stackLe p.name (fun _ ↦ Fin.cS + 5136 + 2896 + 1696) callStack
  else if p.name = "le#3" then stackLe p.name (fun _ ↦ callSc + 2096 + drainFrame + 232) fun _ ↦ Fin.cS + 2688
  else p

/-- Those that a record shows, and that the run comes to the three cuts in this call. `LayoutSecs` and `Ne` of `proveCallPremises` are no premises of this theorem. -/
def callEntry : List Premise := callAll.filter (·.openReason.isNone) ++
  [placedP "hpl" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code, placedP "hks" ProverX64V3Clmul.Execute.SegmentsRun.code, placedP "hke" ProverX64V3Clmul.Execute.ExecuteMem.code,
    runP runStop.id finStop.id "the run comes to 2028, 2131 and 3625 in this call" "" fun _ _ _ _ _ ↦ []]

/-- What an answer by `prove_to_segcuts` leaves: the premises of the theorem that are assumed, by name, and the link to this run. -/
def segcutsNote : String := s!"first dispatch only, later ones are not checked; not proved: that this run is in the theorem's arm of a dispatch, and, for the cut at 3625, that the model's segments and their merge succeed and z.Fit; assumed: StartEnds (the contract of our own start), {", ".intercalate ((callAll.filter (·.openReason.isSome)).map (·.name))}"

/-- The checks `ps` beside the keys `ks` that the theorem gives: a check of the machine's part of such a key is a `+` check; the others stay. -/
def besides (ks : List String) (ps : List Premise) : List Premise := ps.filterMap fun p ↦
  if !ks.contains p.name then some p else if p.openReason.isSome then none else some { p with name := s!"+ {p.name}: the machine's part" }

/-- The keys `ks`, given by `prove_to_segcuts`. -/
def segcuts (ks : List String) : Premise := .byTheorem (" & ".intercalate ks) "ProverX64V3Clmul.Execute.ExecOnce.prove_to_segcuts" segcutsNote callEntry

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.RunE
