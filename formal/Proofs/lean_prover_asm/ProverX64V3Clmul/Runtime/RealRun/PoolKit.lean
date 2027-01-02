module

public import ProverX64V3Clmul.Runtime.RealRun.Pool
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Runtime.RealRun.RowKit

/-!
# Premises on the pool and the runtime that many rows have

Each takes the premise's key and the stop. The ghosts are those of `Pool.lean`: `Stop.σP`, `Stop.threadCount`, `Stop.pool`, `Stop.workers`, `Stop.workerIdCell`, `Stop.scratches`.

- `rtPrePremise`: `RtPre rt S σ m`, but its invariant. `poolReadyPremise`: `PoolReady`. `rodataPremise`: `RodataSafe`. `regionsRoPremise`: `RegionsRo`. `scratchPremise`: `ScratchPre`. `panicFreePremise`: `PanicFree`.
  `sharedPremise`: `SharedApart`. `scratchStackPremise`: no byte of the scratches is on the stack or the return address.
- `esAtB` (`esAt_of`), `vtablesAtB` (`vtablesAt_of`): the scalars at an address, `VtablesAt`.

A region list can read labels and registers: it is a function of the host and the stop. A premise that fails names the parts or the regions that do.
**When a worker has not started, its record is not known, and the premises that need it are `not checked`.** `onIndex`: a premise on a `tls_index`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Statement.Commit.X64 (VtablesAt)

@[expose] public section

/-- The `n` scalars from `a` at the stop. -/
def esOf (s : Stop) (a : BitVec 64) (n : Nat) : List E :=
  let w := fun (i : Nat) ↦ K.ofLane (UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (8 * i)) 8))
  (List.range n).map fun i ↦ ⟨w (3 * i), w (3 * i + 1), w (3 * i + 2)⟩

/-- The scalars `xs` are at `a`. -/
def esAtB (s : Stop) (a : BitVec 64) (xs : List E) : Bool := bytesB s a (xs.flatMap E.toBytes)

def vtablesAtB [Kraken.Labels] (s : Stop) (vs : List (Label × Label)) : Bool :=
  vs.all fun v ↦ wordAtB s (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! v.2).toBitVec.toNat && noWrapB (addrOf v.1) (vtableCall + 8)

/-- A list of regions, from the host's labels and the stop. -/
abbrev Areas := Host → Stop → List (BitVec 64 × Nat)

/-- For the ghosts: the program has no `tls_index` (`Pool.lean`). -/
def indexText [Kraken.Labels] (R : Rec) : String :=
  if (addrOf inTaskTlsIndexLabel).toNat == R.base then "the …@TLSLD labels are at the load base: the linker relaxed the accesses, and the code never reads these bytes" else ""

/-- A check that needs the pool's ghosts. `parts`: its parts with names, for the text of a failure. -/
def onPool (key id : String) (needsRecords : Bool) (f : (_ : Host) → Rec → Stop → Bool) (parts : (_ : Host) → Rec → Stop → List (String × Bool)) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let g := s.poolText c.rcd
      if needsRecords && decide (2 ≤ s.threadCount) && !s.startedB then
        (.notChecked s!"{((List.range s.threadCount).filter fun i ↦ decide (0 < i) && !s.started i).length} workers have not started: their records are not known", g)
      else if f h c.rcd s then (.holds, g)
      else (.fails (", ".intercalate (((parts h c.rcd s).filter (!·.2)).map (·.1))), g) }

/-- A premise that reads the workers' records (`PoolLive`, `StartReady`), by a check of its own. Where it fails and a worker has not started, whose record is then not known, the answer is `not checked`, and it names what
failed: `σ.thr` of such a worker is the record that the spawn made, and the array has it only when the worker has started. -/
def Premise.onRecords (p : Premise) : Premise := { p with check := fun c ↦ match p.check c, c.host with
  | (.fails v, g), some h => letI : Host := h
    if p.stops.any fun id ↦ (c.stop id).any fun s ↦ decide (2 ≤ s.threadCount) && !s.startedB then
      (.notChecked s!"a worker has not started: its record is not known; with the records that are known these fail: {v}", g)
    else (.fails v, g)
  | r, _ => r }

/-- A check on the `tls_index` of the label `l`. -/
def onIndex (key id : String) (l : Label) (f : (_ : Host) → Stop → Bool) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (f h s) s!"the index is at {addrOf l}", indexText c.rcd) }

/-- `RtPre rt S σ m` for `Stop.σP`, but its invariant (`rtPreP_of`). -/
def rtPrePremise (key id : String) (S : Nat) : Premise := onPool key id false (fun h R s ↦ letI : Host := h; rtPreB R s S) fun _ _ s ↦ [(s!"rtPreB, rsp {s.reg .rsp}, S {S}", false)]

/-- `rtPrePremise` under a key that is all of `RtPre`, its invariant with the rest: a `holds` is partly. -/
def rtPreWholePremise (key id : String) (S : Nat) : Premise := (rtPrePremise key id S).partly "rt.Inv σ m.dmem (free)"

/-- `PoolReady` (`poolReady_of`). -/
def poolReadyPremise (key id : String) : Premise :=
  onPool key id true (fun h R s ↦ letI : Host := h; poolReadyB R s) fun h R s ↦ letI : Host := h
    [("TopologyAt", topologyAtB s), ("PoolAt", decide (s.threadCount < 2) || poolAtB s), ("PoolPre", decide (s.threadCount < 2) || poolPreB R s), ("PoolLive", decide (s.threadCount < 2) || poolLiveB R s),
      ("WORKER_ID = 0", wordAtB s s.workerIdCell 8 0), ("TlsScratch", tlsScratchB R s), ("NoPanic", noPanicB s), ("CellsGot", cellsGotB s), ("LateOff", lateOffB R s),
      (s!"WorkerIdsSet ({s.workerIdsText})", workerIdsSetB s)]

/-- Each region of the list with the check of it alone. -/
def eachArea (f : BitVec 64 × Nat → Bool) (rs : List (BitVec 64 × Nat)) : List (String × Bool) := rs.map fun r ↦ (s!"the {r.2} bytes from {r.1}", f r)

/-- `RodataSafe` of `rs` (`rodataSafe_of`). -/
def rodataPremise (key id : String) (rs : Areas) : Premise :=
  onPool key id false (fun h R s ↦ letI : Host := h; rodataSafeB R s (rs h s)) fun h R s ↦ letI : Host := h; eachArea (fun r ↦ rodataSafeB R s [r]) (rs h s)

/-- `RegionsRo σ m S rs ts` (`regionsRo_of`). -/
def regionsRoPremise (key id : String) (S : Nat) (rs ts : Areas) : Premise :=
  onPool key id false (fun h R s ↦ letI : Host := h; regionsRoB R s S (rs h s) (ts h s)) fun h R s ↦ letI : Host := h
    eachArea (fun r ↦ regionsPB R s S [r]) (rs h s ++ ts h s) ++
      [("the regions that are written are pairwise apart", regionsPB R s S (rs h s)), ("the tables are apart from them", regionsRoB R s S (rs h s) (ts h s))]

/-- `ScratchPre T sc rs` (`scratchPre_of`). -/
def scratchPremise (key id : String) (rs : Areas) : Premise :=
  onPool key id false (fun h _ s ↦ letI : Host := h; scratchPreB s (rs h s)) fun h _ s ↦ letI : Host := h
    eachArea (fun r ↦ scratchPreB s [r]) (rs h s)

/-- `PanicFree S rs m` (`panicFree_of`). -/
def panicFreePremise (key id : String) (S : Nat) (rs : Areas) : Premise :=
  onPool key id false (fun h _ s ↦ letI : Host := h; panicFreeB s S (rs h s)) fun h _ s ↦ letI : Host := h
    eachArea (fun r ↦ panicFreeB s S [r]) (rs h s)

/-- `SharedApart σ S pool wp T cell sc rs m ro` (`sharedApart_of`). -/
def sharedPremise (key id : String) (S : Nat) (rs ro : Areas) : Premise :=
  let f := fun (h : Host) (R : Rec) (s : Stop) (rs : List (BitVec 64 × Nat)) ↦ letI : Host := h; sharedApartB R s S rs (ro h s)
  onPool key id true (fun h R s ↦ fits s.dataRegions && f h R s (rs h s)) fun h R s ↦ letI : Host := h
    [("StartReady", startReadyB R s), ("with no region", f h R s [])] ++ eachArea (fun r ↦ f h R s [r]) (rs h s)

/-- `∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p` (`offStack_of`). -/
def scratchStackPremise (key id : String) (S : Nat) : Premise :=
  onPool key id false (fun h _ s ↦ letI : Host := h; offStackB s S (s.scratches.regions s.threadCount)) fun h _ s ↦ letI : Host := h
    eachArea (fun r ↦ offStackB s S [r]) (s.scratches.regions s.threadCount)

end

public section

theorem esAt_of {s : Stop} {a : BitVec 64} {xs : List E} (h : esAtB s a xs = true) : BytesAt s.data.dmem a (xs.flatMap E.toBytes) := bytes_of h

theorem vtablesAt_of [Kraken.Labels] {s : Stop} {vs : List (Label × Label)} (h : vtablesAtB s vs = true) : VtablesAt s.data.dmem vs := by
  intro v hv
  have := List.all_eq_true.mp h v hv
  rw [Bool.and_eq_true] at this
  exact ⟨wordAt_of this.1, noWrap_of this.2⟩

end

end ProverX64V3Clmul.Runtime.RealRun
