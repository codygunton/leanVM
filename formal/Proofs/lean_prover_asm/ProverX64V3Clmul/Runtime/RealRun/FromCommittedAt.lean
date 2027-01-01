module

public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverAsm.Contract.KeccakGkr.FromCommitted
public import ProverAsm.Model.Orch.Model

/-!
# `FromCommittedPre` at the entry of `Witness::from_committed`

- `fcParts`: **`FromCommittedPre rt S σ T pool wp cell sc sh instances col m`** by its clauses, in the order of the text, but the runtime's invariant (`fromCommittedPre_of`, `FromCommittedAtOf.lean`). The ghosts: the
  runtime's state and the pool's of `Pool.lean`; `sh` from RSI and RDX, `instances` RCX, `col` the R9 words at R8.
- `keccakCallParts`: what ties them to `prove_execution`'s call: the column is the window of `q_keccak` in the committed stack, by the layout that the build had at 118 (`sliceAt_of`, `column_eq`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.KeccakGkr
open ProverAsm.Model.Layout (LayoutRs)

@[expose] public section

section
variable [Kraken.Labels]

/-- The read-only regions. -/
def fcRo : List (BitVec 64 × Nat) := tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The regions of `FromCommittedPre`. -/
def fcRegions (s : Stop) : List (BitVec 64 × Nat) :=
  [(s.reg .rdi, 88), (s.reg .r8, 8 * (s.reg .r9).toNat)] ++ tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The read-only data that `RodataSafe` names. -/
def fcSafe : List (BitVec 64 × Nat) :=
  tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++ [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel]

def fcParts (R : Rec) (s : Stop) (S : Nat) : Parts :=
  let nLog := (s.reg .rsi).toNat; let depth := (s.reg .rdx).toNat; let n := (s.reg .rcx).toNat; let size := (s.reg .r9).toNat; let scr := s.scratches.regions s.threadCount
  [("df", fun _ ↦ dfB s), ("eq_hMod", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)), ("RtPre", fun _ ↦ rtPreB R s S), ("PoolReady", fun _ ↦ poolReadyB R s),
    ("Valid", fun _ ↦ decide (9 ≤ nLog) && decide (0 < depth) && decide (depth ∣ 24)), ("le", fun _ ↦ decide (nLog < 64) && decide (n ≤ 2 ^ nLog)), ("KsAt", fun _ ↦ ksMemB s (s.reg .r8) size),
    ("le#2", fun _ ↦ decide (nLog < 64) && decide (25 * 2 ^ nLog ≤ size)), ("lt", fun _ ↦ decide (2560000 * writtenOf n < 2 ^ 63)), ("Mapped", fun _ ↦ mappedAtB s (s.reg .rdi) 88),
    ("TablesAt", fun _ ↦ tablesAtB s S fromCommittedTables), ("forall", fun _ ↦ fcAligns.all fun a ↦ decide ((addrOf a.1).toNat % a.2 = 0)), ("VtablesAt", fun _ ↦ vtablesAtB s fromCommittedVtables),
    ("RcAt", fun _ ↦ rcAtB s), ("Mapped#2", fun _ ↦ mappedAtB s (addrOf inTaskTlsIndexLabel) 16), ("WordAt", fun _ ↦ wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0),
    ("WordAt#2", fun _ ↦ wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0), ("Regions", fun _ ↦ regionsPB R s S (fcRegions s)), ("ScratchPre", fun _ ↦ scratchPreB s (fcRegions s)),
    ("PanicFree", fun _ ↦ panicFreeB s S (fcRegions s ++ scr)), ("RodataSafe", fun _ ↦ rodataSafeB R s fcSafe), ("SharedApart", fun _ ↦ fits s.dataRegions && sharedApartB R s S (fcRegions s) fcRo),
    ("forall#2", fun _ ↦ offStackB s S scr), ("HoleUnmapped", fun _ ↦ fits s.dataRegions && holeB s)]

/-- The clauses that need each worker's record. -/
def fcNeedsRecords : List String := ["PoolReady", "SharedApart"]

def fcText (R : Rec) (s : Stop) : String :=
  s!"S = {buildStack s}, sh = ({(s.reg .rsi).toNat}, {(s.reg .rdx).toNat}), instances = {(s.reg .rcx).toNat}, col: the {(s.reg .r9).toNat} words at {(s.reg .r8).toNat}; {s.poolText R}"

/-- What fails in `Regions`: the pairs that share a byte, and the regions that are wrong alone. -/
def fcWhy (R : Rec) (s : Stop) (S : Nat) (p : String) : String :=
  if p == "Regions" then ", ".intercalate (((eachArea (fun r ↦ regionsPB R s S [r]) (fcRegions s) ++ overlaps (fcRegions s)).filter (!·.2)).map (·.1)) else fcText R s

end

/-- **The clause `p` of `FromCommittedPre`** at the stop `id`, `S` the thread's mapped stack. -/
def fcPremise (key id p : String) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      if fcNeedsRecords.contains p && decide (2 ≤ s.threadCount) && !s.startedB then (.notChecked "a worker has not started: its record is not known", fcText c.rcd s)
      else (verdictOf (((fcParts c.rcd s (buildStack s)).lookup p).any (· ())) (fcWhy c.rcd s (buildStack s) p), fcText c.rcd s) }

/-! ## The call -/

/-- The window of `q_keccak` in the layout. -/
def keccakWindow (L : LayoutRs) : Nat × Nat := let p := (L.placements.getD LeanVM.Protocol.Verifier.qkeccak none).getD default; (p.index, p.variableCount)

/-- The committed stack's words, by the layout. -/
def committedOf (L : LayoutRs) : Nat := L.shape.nLanes <<< (L.shape.mu - 6)

/-- Where the committed stack is, by the column's address at the entry `e`. -/
def stackAddrOf (e : Stop) (L : LayoutRs) : BitVec 64 := e.reg .r8 - BitVec.ofNat 64 (8 * (keccakWindow L).1)

/-- **The premises of the call**: `c` at the call, `e` at the entry, `L` the layout that the build had. -/
def keccakCallParts (c e : Stop) (L : LayoutRs) : Parts :=
  let (i, v) := keccakWindow L; let a := stackAddrOf e L
  [("rdi", fun _ ↦ decide (e.reg .rdi = c.reg .rsp + 480#64)), ("the window is in the stack", fun _ ↦ decide (v < 64) && decide (i + 2 ^ v ≤ committedOf L)), ("rbx", fun _ ↦ decide ((c.reg .rbx).toNat = i)),
    ("SliceAt", fun _ ↦ decide (a ≠ 0) && decide (a.toNat % 8 = 0) && ksMemB c a (committedOf L)), ("r8", fun _ ↦ decide (e.reg .r8 = a + BitVec.ofNat 64 (8 * i))),
    ("sh", fun _ ↦ decide ((e.reg .rsi).toNat = (ProverAsm.Model.Orch.shape (e.reg .rcx).toNat).nLog) && decide ((e.reg .rdx).toNat = (ProverAsm.Model.Orch.shape (e.reg .rcx).toNat).depth)),
    ("col", fun _ ↦ decide (v < 64) && decide ((e.reg .r9).toNat = 2 ^ v) && sameBytesB c e (e.reg .r8) (8 * (e.reg .r9).toNat))]

/-- The clause `p` of `keccakCallParts`; `id0` the build's start. -/
def keccakCallPremise (key id0 id idE p : String) : Premise :=
  { name := key, stops := [id0, id, idE], check := fun x ↦ x.at id0 fun s0 ↦ x.at id fun c ↦ x.at idE fun e ↦
      match layoutOf s0 s0.layoutPtr with
      | none => (.fails s!"no Layout at {s0.layoutPtr.toNat}", "")
      | some L =>
        let g := s!"the layout at 118 has the window {keccakWindow L} in a stack of {committedOf L} words, which is at {(stackAddrOf e L).toNat}; steps = RCX = {(e.reg .rcx).toNat}"
        (verdictOf (((keccakCallParts c e L).lookup p).any (· ())) s!"rbx {c.reg .rbx}, r8 {e.reg .r8}, r9 {e.reg .r9}, rsi {e.reg .rsi}, rdx {e.reg .rdx}, rdi {e.reg .rdi}, rsp {c.reg .rsp}", g) }

end

end ProverX64V3Clmul.Runtime.RealRun
