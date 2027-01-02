module

public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Builder
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# Premises on the frame of a fragment, and `commit_keeping`'s and `ood_sample`'s entry states

- `fragmentFramePremise` (`fragmentFrame_of`): `FragmentFrame` for `Stop.σP`.
- `commitPrePremises`: `CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m`, a check for each conjunct, `msg` the words of the message in memory.
- `oodEntryPremises`: `OodEntry S σ T pool wp cell sc msg sponge proof pv p m`.
- `oodPrePremises`: `OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m`, the ghosts read off the `ProverState`.

`Stop.frameWord` and `Stop.frameAt` are `frameWord` and `frameAt` of the statement (`frameWord_eq`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Statement.TranscriptTier (panicCountAddr)

@[expose] public section

/-! ## The frame -/

/-- The 8-byte number `k` bytes above RSP. -/
def Stop.frameWord (s : Stop) (k : Nat) : Nat := wordVal s (s.reg .rsp + BitVec.ofNat 64 k) 8

/-- The address `k` bytes above RSP. -/
def Stop.frameAt (s : Stop) (k : Nat) : BitVec 64 := s.reg .rsp + BitVec.ofNat 64 k

/-- `StackOffLive (s.σP R) a n`: each live block apart from the `n` bytes from `a`. -/
def stackOffLiveB (R : Rec) (s : Stop) (a : BitVec 64) (n : Nat) : Bool := regionsApartB (s.σ R).live [(a, n)]

/-- The frame's `size` bytes from RSP with the 8 below. -/
def frameRange (s : Stop) (size : Nat) : BitVec 64 × Nat := (s.reg .rsp - BitVec.ofNat 64 8, size + 8)

/-- The parts of `FragmentFrame` with their names. -/
def fragmentFrameParts [Kraken.Labels] (R : Rec) (s : Stop) (S size : Nat) (rs ro : List (BitVec 64 × Nat)) : List (String × Bool) :=
  let f := frameRange s size
  [("8 ≤ rsp", decide (8 ≤ (s.reg .rsp).toNat)), ("NoWrap", noWrapB (s.reg .rsp) size), ("Mapped", mappedAtB s (s.reg .rsp) size),
    ("the frame is not the runtime's", offOwnB R s f), ("the frame is off the scratches", scratchPreB s [f]),
    ("SharedApart", sharedApartB R s S (f :: rs) ro), ("GotApart", gotApartB f.1 f.2),
    ("the scratches are off the stack", offStackB s S (s.scratches.regions s.threadCount)), ("StackOffLive", stackOffLiveB R s f.1 f.2)]

/-- `FragmentFrame` for `Stop.σP`. -/
def fragmentFrameB [Kraken.Labels] (R : Rec) (s : Stop) (S size : Nat) (rs ro : List (BitVec 64 × Nat)) : Bool :=
  (fragmentFrameParts R s S size rs ro).all (·.2)

/-- `FragmentFrame σ pool wp cell T sc S size rs m ro` (`fragmentFrame_of`). -/
def fragmentFramePremise (key id : String) (S size : Nat) (rs ro : Areas) : Premise :=
  onPool key id true (fun h R s ↦ letI : Host := h; fits s.dataRegions && fragmentFrameB R s S size (rs h s) (ro h s)) fun h R s ↦ letI : Host := h
    fragmentFrameParts R s S size (rs h s) (ro h s) ++ eachArea (fun r ↦ sharedApartB R s S [r] (ro h s)) (rs h s)

/-- `KsAt d a (ksOf s a n)`: the memory is there, and the words are read off it. -/
def ksMemB (s : Stop) (a : BitVec 64) (n : Nat) : Bool := noWrapB a (8 * n) && mappedAtB s a (8 * n)

/-- The pairs of the list that share a byte, for the text of a failure. -/
def overlaps : List (BitVec 64 × Nat) → List (String × Bool)
  | [] => []
  | r :: rs => (rs.filter fun t ↦ !apartB r.1 r.2 t.1 t.2).map (fun t ↦ (s!"the {r.2} bytes from {r.1} and the {t.2} from {t.1} overlap", false)) ++ overlaps rs

/-- `Regions σ m S rs` for `Stop.σP` (`regionsP_of`). -/
def regionsPremise (key id : String) (S : Nat) (rs : Areas) : Premise :=
  onPool key id false (fun h R s ↦ letI : Host := h; regionsPB R s S (rs h s)) fun h R s ↦ letI : Host := h
    eachArea (fun r ↦ regionsPB R s S [r]) (rs h s) ++ overlaps (rs h s)

/-- The regions `rs` are data memory. -/
def mappedPremise (key id : String) (rs : Areas) : Premise :=
  onPool key id false (fun h _ s ↦ (rs h s).all fun r ↦ mappedAtB s r.1 r.2) fun h _ s ↦ eachArea (fun r ↦ mappedAtB s r.1 r.2) (rs h s)

/-- `RegionsApart rs ts` (`regionsApart_of`). -/
def apartPremise (key id : String) (rs ts : Areas) : Premise :=
  onPool key id false (fun h _ s ↦ regionsApartB (rs h s) (ts h s)) fun h _ s ↦ eachArea (fun r ↦ regionsApartB (rs h s) [r]) (ts h s)

/-! ## `commit_keeping` in `prove_execution` -/

/-- The words of `prove_execution`'s frame that the entry reads. -/
def frameText (s : Stop) : String :=
  s!"rsp {s.reg .rsp}, message {s.frameWord 1832} with {s.frameWord 1840} words, log_n {s.frameWord 1992}, log_inv_rate {s.frameWord 136}"

/-- `(proveCommitLoc.msg m, 8 * msg.length)`. -/
def commitMsg (s : Stop) : BitVec 64 × Nat := (BitVec.ofNat 64 (s.frameWord 1832), 8 * s.frameWord 1840)

/-- `proveCommitLoc.results` (`commitResults_eq`). -/
def commitResults (s : Stop) : List (BitVec 64 × Nat) :=
  [(s.frameAt 2688, 32), (s.frameAt 2792, nttBytes), (s.frameAt 2720, codewordBytes), (s.frameAt 2880, 8), (s.frameAt 2840, cutTreeBytes)]

/-- `proveCommitLoc.frame` (`commitFrame_eq`). -/
def commitFrame (s : Stop) : List (BitVec 64 × Nat) :=
  [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8), (240, 40), (296, 8), (320, 72), (480, 328),
    (1264, 40), (1344, 328), (1712, 48)].map fun r ↦ (s.frameAt r.1, r.2)

/-- `CommitPre`'s read-only regions but the round constants: the tables and the vtables. -/
def commitRo [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables))

/-- `CommitPre`'s `ro`, the regions that no code writes. -/
def commitRoAreas : Areas := fun h _ ↦ letI : Host := h
  commitRo ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

/-- `CommitPre`'s `rs`. -/
def commitAreas : Areas := fun h s ↦ letI : Host := h
  commitMsg s :: commitResults s ++ commitRo ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

/-- **`CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m`** at the stop `e`, `m` its state and `msg` the words at `1832(%rsp)`. The keys begin with `pre`. -/
def commitPrePremises (pre e : String) (S : Nat) : List Premise :=
  let frame : Areas := fun _ s ↦ commitFrame s; let all : Areas := fun h s ↦ commitAreas h s ++ commitFrame s
  [ atStop e (pre ++ "df") dfB fun _ ↦ "df is set",
    atStop e (pre ++ "eq_hMod") (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 0)) frameText,
    fragmentFramePremise (pre ++ "FragmentFrame") e S 2888 all commitRoAreas,
    rtPrePremise (pre ++ "RtPre") e S,
    poolReadyPremise (pre ++ "PoolReady") e,
    atStop e (pre ++ "liveIn") (fun s ↦ fits s.dataRegions && decide (s.reg .rbp = BitVec.ofNat 64 (2 ^ 61 - 1) ∧ s.frameWord 920 = 2 ^ 63 - 8 ∧
        s.frameWord 1992 ≤ 64 ∧ s.frameWord 1840 = s.frameWord 2000 * 2 ^ (s.frameWord 1992 - 6)))
      fun s ↦ s!"rbp {s.reg .rbp}, 920: {s.frameWord 920}, blocks {s.frameWord 2000}, {frameText s}",
    atHost e (pre ++ "TablesAt") (fun h s ↦ letI : Host := h; tablesAtB s S commitTables) fun _ ↦ frameText,
    atHost e (pre ++ "VtablesAt") (fun h s ↦ letI : Host := h; vtablesAtB s (commitVtables ++ transformVtables)) fun _ ↦ frameText,
    atHost e (pre ++ "ClaimOnceVtableAt") (fun h s ↦ letI : Host := h; claimOnceVtableAtB s) fun _ ↦ frameText,
    atHost e (pre ++ "RcAt") (fun h s ↦ letI : Host := h; rcAtB s) fun _ ↦ frameText,
    atStop e s!"{pre}KsAt & {pre}msgLen" (fun s ↦ ksMemB s (commitMsg s).1 (s.frameWord 1840)) frameText "msg: the words at 1832(%rsp), as many as 1840(%rsp) says",
    atStop e (pre ++ "lt") (fun s ↦ decide (6 < s.frameWord 1992)) frameText,
    atStop e (pre ++ "le") (fun s ↦ decide (1 ≤ s.frameWord 136)) frameText,
    atStop e (pre ++ "le#2") (fun s ↦ decide (s.frameWord 1992 - 6 + s.frameWord 136 ≤ 57)) frameText,
    { name := pre ++ "exists", stops := [e], check := fun c ↦ c.at e fun s ↦
        let n := s.frameWord 1840; let q := 2 ^ (s.frameWord 1992 - 6)
        (verdictOf (decide (s.frameWord 1992 ≤ 64) && decide (n = n / q * q ∧ 1 ≤ n / q ∧ n / q ≤ 64)) (frameText s), s!"nLanes = {n / q}; {frameText s}") },
    regionsRoPremise (pre ++ "RegionsRo") e S (fun _ s ↦ commitMsg s :: commitResults s) commitRoAreas,
    mappedPremise (pre ++ "forall") e fun _ s ↦ commitResults s,
    mappedPremise (pre ++ "forall#2") e frame,
    apartPremise (pre ++ "RegionsApart") e frame commitAreas,
    scratchPremise (pre ++ "ScratchPre") e all,
    panicFreePremise (pre ++ "PanicFree") e S fun h s ↦ all h s ++ s.scratches.regions s.threadCount,
    rodataPremise (pre ++ "RodataSafe") e fun h _ ↦ letI : Host := h; commitRo ++ [(panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)],
    atStop e (pre ++ "HoleUnmapped") (fun s ↦ fits s.dataRegions && holeB s) frameText,
    atHost e (pre ++ "OnceErrnoSlot") (fun h s ↦ letI : Host := h
      mappedAtB s (gotAddr "__errno_location") 8 && noWrapB (gotAddr "__errno_location") 8 && offStackB s S [(gotAddr "__errno_location", 8)])
      fun _ _ ↦ "__errno_location's GOT slot is not mapped, wraps or is on the stack" ]

/-! ## `ood_sample` in `prove_execution` -/

/-- `OodPre`'s `ro`, `oodRo` of the entry. -/
def oodRoAreas : Areas := fun h _ ↦ letI : Host := h
  tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]

/-- `IN_TASK`'s byte. -/
def inTaskByte (h : Host) (s : Stop) : BitVec 64 × Nat := letI : Host := h; (s.tbs 0 + addrOf inTaskDtpoffLabel, 1)

/-- The `ProverState`'s ghosts, `proveOodLoc.ps` its address: the proof's `Vec`. -/
def proofHdr (s : Stop) : TranscriptTier.VecHdr := hdrOf s (s.frameAt 960 + BitVec.ofNat 64 TranscriptTier.proofOff)

/-- `startR`: the proof's block, the message, `IN_TASK`, and the read-only regions. -/
def startAreas : Areas := fun h s ↦ (proofHdr s).block 1 ++ commitMsg s :: inTaskByte h s :: oodRoAreas h s

/-- `TlsIndexAt`. -/
def tlsIndexAtB (s : Stop) (a : BitVec 64) : Bool := mappedAtB s a 16 && noWrapB a 16 && wordAtB s (a + 8#64) 8 0

/-- The sponge and the proof, for the ghosts column. -/
def stateText (s : Stop) : String :=
  let a := s.frameAt 960; let h := proofHdr s
  s!"sponge: the 240 bytes at 960(%rsp), {(fsOf s a).pending.length} scalars wait; proof: {lenOf s (a + BitVec.ofNat 64 TranscriptTier.proofOff)} bytes at {h.ptr.toNat}, capacity {h.cap.toNat}"

/-- **`OodEntry S σ T pool wp cell sc msg sponge proof pv p m`** at the stop `e`: `sponge`, `proof`, `pv` and `p` as the `ProverState` at `960(%rsp)` holds them. -/
def oodEntryPremises (pre e : String) (S : Nat) : List Premise :=
  let ps := fun (s : Stop) ↦ s.frameAt 960
  [ { name := pre ++ "ps", stops := [e], check := fun c ↦ c.at e fun s ↦
        (verdictOf (match psOf s (ps s) with
          | some v => psAtB c.rcd s (ps s) v && v.openings.isEmpty && v.heap.slots.isEmpty && decide (v.heap.openings.cap = 0)
          | none => false) (stateText s), stateText s) },
    atStop e (pre ++ "ground") (fun s ↦ (fsOf s (ps s)).ground.isNone) stateText,
    atHost e (pre ++ "tables") (fun h s ↦ letI : Host := h; tablesAtB s S oodTables) fun _ ↦ frameText,
    atHost e (pre ++ "vtables") (fun h s ↦ letI : Host := h; vtablesAtB s (mleEvalVtables ++ fillEqVtables)) fun _ ↦ frameText,
    onIndex (pre ++ "worker") e workerIdTlsIndexLabel fun h s ↦ letI : Host := h; tlsIndexAtB s (addrOf workerIdTlsIndexLabel),
    rodataPremise (pre ++ "safe") e oodRoAreas,
    fragmentFramePremise (pre ++ "frame") e S 2888 startAreas oodRoAreas,
    regionsRoPremise (pre ++ "regs") e S (fun h s ↦ (s.frameAt 8, 2880) :: commitMsg s :: inTaskByte h s :: (proofHdr s).block 1) oodRoAreas,
    scratchPremise (pre ++ "scratch") e startAreas,
    onIndex (pre ++ "inTask") e inTaskTlsIndexLabel fun h s ↦ letI : Host := h
      wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0 && wordAtB s (inTaskByte h s).1 1 0 ]

/-- `proveOodLoc.regions m buf cap0 stack.length`. -/
def oodArgs (s : Stop) : List (BitVec 64 × Nat) :=
  [(s.frameAt 960, 288), ((proofHdr s).ptr, (proofHdr s).cap.toNat), (BitVec.ofNat 64 (s.frameWord 160), 8 * (s.reg .r14).toNat), (s.frameAt 2360, stackClaimBytes)]

/-- `proveOodLoc.frame` (`oodFrame_eq`). -/
def oodFrame (s : Stop) : List (BitVec 64 × Nat) :=
  [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)].map fun r ↦ (s.frameAt r.1, r.2)

/-- `OodPre`'s `rw`. -/
def oodRw : Areas := fun h s ↦ oodArgs s ++ [inTaskByte h s]

/-- `OodPre`'s `rs`: the regions of `rw` and `ro`. -/
def oodAreas : Areas := fun h s ↦ letI : Host := h
  oodArgs s ++ tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
    [inTaskByte h s] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]

/-- `InlineDispatchPre S σ T pool wp sc (mleEvalVtables ++ fillEqVtables) m`, its parts (`inlineDispatch_of`). -/
def inlineParts (h : Host) (R : Rec) (s : Stop) (S : Nat) : List (String × Bool) := letI : Host := h
  [("RodataSafe", rodataSafeB R s (vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel])),
    ("the scratches are off the stack", offStackB s S (s.scratches.regions s.threadCount)), ("Mapped", mappedAtB s (addrOf inTaskTlsIndexLabel) 16),
    ("the index's offset", wordAtB s (addrOf inTaskTlsIndexLabel + 8#64) 8 0), ("IN_TASK", wordAtB s (inTaskByte h s).1 1 0)]

/-- **`OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m`** at the stop `e`: `sponge`, `proof`, `buf` and `cap0` as the `ProverState` at
`960(%rsp)` holds them, `stack` the R14 words at `160(%rsp)`. -/
def oodPrePremises (pre e : String) (S : Nat) : List Premise :=
  let ps := fun (s : Stop) ↦ s.frameAt 960; let len := fun (s : Stop) ↦ (s.reg .r14).toNat
  let text := fun (s : Stop) ↦ s!"rsp {s.reg .rsp}, stack {s.frameWord 160} with {len s} words, log_n {s.frameWord 120}; {stateText s}"
  let vec := fun (s : Stop) ↦ ps s + BitVec.ofNat 64 TranscriptTier.proofOff
  let all : Areas := fun h s ↦ oodAreas h s ++ oodFrame s
  [ atStop e (pre ++ "df") dfB fun _ ↦ "df is set",
    atStop e (pre ++ "eq_hMod") (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 0)) text,
    fragmentFramePremise (pre ++ "FragmentFrame") e S 2888 all oodRoAreas,
    rtPrePremise (pre ++ "RtPre") e S,
    poolReadyPremise (pre ++ "PoolReady") e,
    atStop e (pre ++ "liveIn") (fun s ↦ fits s.dataRegions && decide (s.reg .rbp = BitVec.ofNat 64 (s.frameWord 1696) ∧ s.reg .r13 = BitVec.ofNat 64 (s.frameWord 136)))
      fun s ↦ s!"rbp {s.reg .rbp}, 1696: {s.frameWord 1696}, r13 {s.reg .r13}, 136: {s.frameWord 136}",
    atHost e (pre ++ "TablesAt") (fun h s ↦ letI : Host := h; tablesAtB s S oodTables) fun _ ↦ text,
    atHost e (pre ++ "VtablesAt") (fun h s ↦ letI : Host := h; vtablesAtB s (mleEvalVtables ++ fillEqVtables)) fun _ ↦ text,
    atHost e (pre ++ "RcAt") (fun h s ↦ letI : Host := h; rcAtB s) fun _ ↦ text,
    atStop e (pre ++ "StateAt") (fun s ↦ fsAtB s (ps s)) text,
    atStop e (pre ++ "ground") (fun s ↦ (fsOf s (ps s)).ground.isNone) text,
    atStop e (pre ++ "ProofBytesAt") (fun s ↦ let h := proofHdr s; match bytesVecOf s (vec s) with
      | some (_, bs) => usizeAtB s (off (ps s) 240) h.cap.toNat && usizeAtB s (off (ps s) 248) h.ptr.toNat && usizeAtB s (off (ps s) 256) bs.length &&
          decide (bs.length ≤ h.cap.toNat ∧ h.cap.toNat < 2 ^ 63 ∧ h.ptr ≠ 0) && noWrapB h.ptr bs.length && bytesB s h.ptr bs
      | none => false) text,
    atStop e (pre ++ "UsizeAt") (fun s ↦ usizeAtB s (off (ps s) 240) (proofHdr s).cap.toNat) text,
    atStop e (pre ++ "UsizeAt#2") (fun s ↦ usizeAtB s (off (ps s) 264) 0) text,
    atStop e (pre ++ "exists") (fun s ↦ usizeAtB s (off (ps s) 272) (wordVal s (off (ps s) 272) 8)) text,
    atStop e (pre ++ "UsizeAt#3") (fun s ↦ usizeAtB s (off (ps s) 280) 0) text,
    atStop e (pre ++ "mem") (fun s ↦ decide (((proofHdr s).ptr, (proofHdr s).cap.toNat) ∈ (s.liveBV).getD [])) text,
    atStop e (pre ++ "le") (fun s ↦ decide (lenOf s (vec s) ≤ (proofHdr s).cap.toNat)) text,
    atStop e s!"{pre}KsAt & {pre}stackLen" (fun s ↦ ksMemB s (BitVec.ofNat 64 (s.frameWord 160)) (len s)) text "stack: the R14 words at 160(%rsp)",
    atStop e (pre ++ "le#2") (fun s ↦ decide (1 ≤ len s)) text,
    atStop e s!"{pre}le#3 & {pre}le#4 & {pre}le#5" (fun s ↦ decide (1 ≤ s.frameWord 120) && decide (s.frameWord 120 ≤ 63) && decide (len s ≤ 2 ^ s.frameWord 120)) text,
    atStop e (pre ++ "Mapped") (fun s ↦ mappedAtB s (s.frameAt 2360) stackClaimBytes) text,
    regionsRoPremise (pre ++ "RegionsRo") e S oodRw oodRoAreas,
    mappedPremise (pre ++ "forall") e fun _ s ↦ oodFrame s,
    apartPremise (pre ++ "RegionsApart") e (fun _ s ↦ oodFrame s) oodAreas,
    scratchPremise (pre ++ "ScratchPre") e all,
    panicFreePremise (pre ++ "PanicFree") e S fun h s ↦ all h s ++ s.scratches.regions s.threadCount,
    rodataPremise (pre ++ "RodataSafe") e fun h _ ↦ letI : Host := h; tableRegions oodTables ++ [(panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)],
    onPool (pre ++ "InlineDispatchPre") e false (fun h R s ↦ letI : Host := h; (inlineParts h R s S).all (·.2)) fun h R s ↦ inlineParts h R s S,
    rodataPremise (pre ++ "RodataSafe#2") e fun h _ ↦ letI : Host := h; tlsIndexRegions [addrOf workerIdTlsIndexLabel],
    onIndex (pre ++ "TlsIndexAt") e workerIdTlsIndexLabel fun h s ↦ letI : Host := h; tlsIndexAtB s (addrOf workerIdTlsIndexLabel) ]

end

public section

theorem sum_lt (f : Nat → UInt8) : ∀ n, ((List.range n).map fun u ↦ (f u).toNat * 256 ^ u).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    have h := sum_lt f n
    have hf : (f n).toNat < 256 := (f n).toNat_lt
    have hm : (f n).toNat * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.pow_succ]
    omega

/-- Digit `i` in base 256. -/
theorem sum_digit (f : Nat → UInt8) : ∀ n i, i < n → ((List.range n).map fun u ↦ (f u).toNat * 256 ^ u).sum / 256 ^ i % 256 = (f i).toNat
  | n + 1, i, hi => by
    have h := sum_lt f n
    have hf : (f n).toNat < 256 := (f n).toNat_lt
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    obtain hlt | rfl : i < n ∨ i = n := by omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by omega⟩
      rw [show (f (i + 1 + k)).toNat * 256 ^ (i + 1 + k) = (f (i + 1 + k)).toNat * 256 ^ k * 256 * 256 ^ i by
        rw [Nat.pow_add, Nat.pow_succ]; ac_rfl, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_right]
      exact sum_digit f _ i (by omega)
    · rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt h, Nat.zero_add, Nat.mod_eq_of_lt hf]

/-- Byte `i` of the word that eight bytes make. -/
theorem byte_of_sum (f : Nat → UInt8) {i : Nat} (hi : i < 8)
    (hl : i < (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat ((List.range 8).map fun u ↦ (f u).toNat * 256 ^ u).sum)).length) :
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat ((List.range 8).map fun u ↦ (f u).toNat * 256 ^ u).sum))[i] = f i := by
  have hlt := sum_lt f 8
  have hd := sum_digit f 8 i hi
  generalize ((List.range 8).map fun u ↦ (f u).toNat * 256 ^ u).sum = v at *
  have hv : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq hlt (by norm_num))
  have hsh : 8 * i % 2 ^ 64 % 64 = 8 * i := by omega
  apply UInt8.toNat_inj.mp
  simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    UInt64.toNat_ofNat', hv, hsh, Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_mul]; exact hd

theorem ksBytes_of_words {d : DataMem} : ∀ (ws : List K) (a : BitVec 64),
    (∀ j (h : j < ws.length), BytesAt d (a + BitVec.ofNat 64 (8 * j)) (K.toBytes ws[j])) → BytesAt d a (ws.flatMap K.toBytes)
  | [], _, _ => fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | w :: ws, a, h => by
    have hl : (K.toBytes w).length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    have ih := ksBytes_of_words ws (a + 8#64) fun j hj ↦ by
      have := h (j + 1) (by simpa using hj)
      rwa [show a + BitVec.ofNat 64 (8 * (j + 1)) = a + 8#64 + BitVec.ofNat 64 (8 * j) by rw [Nat.mul_add, BitVec.ofNat_add]; bv_omega] at this
    intro i hi
    rw [List.flatMap_cons] at hi
    simp only [List.flatMap_cons]
    by_cases h8 : i < 8
    · have := h 0 (by simp) i (by simpa [hl] using h8)
      rw [List.getElem_append_left (by omega)]
      simpa using this
    · have := ih (i - 8) (by simp only [List.length_append, hl] at hi; omega)
      rw [List.getElem_append_right (by omega)]
      rw [show a + 8#64 + BitVec.ofNat 64 (i - 8) = a + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2; omega] at this
      simpa only [hl] using this

theorem ksMem_of {s : Stop} {a : BitVec 64} {n : Nat} (h : ksMemB s a n = true) : KsAt s.data.dmem a (ksOf s a n) := by
  simp only [ksMemB, Bool.and_eq_true] at h
  have hl : (ksOf s a n).length = n := by simp [ksOf]
  refine ⟨by rw [hl]; exact noWrap_of h.1, ksBytes_of_words _ _ fun j hj ↦ ?_⟩
  rw [hl] at hj
  have hf : fits s.dataRegions = true := by have := h.2; rw [mappedAtB, Bool.and_eq_true] at this; exact this.1
  have hm := mappedAt_of h.2
  have hx : (ksOf s a n)[j] = K.ofLane (UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (8 * j)) 8)) := by simp [ksOf]
  intro i hi
  have hi8 : i < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have hb := hm (8 * j + i) (by omega)
  rw [show a + BitVec.ofNat 64 (8 * j + i) = a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i by rw [BitVec.ofNat_add, BitVec.add_assoc]] at hb
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
  have hv : (byteAt s.dataRegions (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat).getD 0 = b := by
    rw [Stop.dmem_data, toMem_get? hf] at hb; rw [hb]; rfl
  rw [hb, ← hv]
  congr 1
  simp only [hx, K.toBytes]
  exact (byte_of_sum (fun u ↦ (byteAt s.dataRegions (a + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 u).toNat).getD 0) hi8 _).symm

theorem frameWord_eq {s : Stop} (hf : fits s.dataRegions = true) (k : Nat) : X64.frameWord s.data k = s.frameWord k := wordOf_data hf _ _

theorem frameAt_eq (s : Stop) (k : Nat) : X64.frameAt s.data k = s.frameAt k := rfl

theorem fragmentFrame_of [Kraken.Labels] {R : Rec} {s : Stop} {S size : Nat} {rs ro : List (BitVec 64 × Nat)}
    (hf : fits s.dataRegions = true) (h : fragmentFrameB R s S size rs ro = true) :
    FragmentFrame (s.σP R) s.pool s.workers s.workerIdCell s.threadCount s.scratches S size rs s.data ro := by
  simp only [fragmentFrameB, fragmentFrameParts, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq, and_true] at h
  obtain ⟨h8, hw, hm, ho, hs, hsh, hg, hst, hl⟩ := h
  refine ⟨h8, noWrap_of hw, mappedAt_of hm, fun i hi ↦ ⟨offOwn_add ho i hi, fun hin ↦ ?_⟩, sharedApart_of hf hsh, gotApart_of hg,
    fun p hp hin ↦ ?_, fun b hb ↦ ?_⟩
  · exact scratchPre_of hs _ hin ⟨_, List.mem_singleton_self _, by
      show (s.reg .rsp - BitVec.ofNat 64 8 + BitVec.ofNat 64 i - (s.reg .rsp - BitVec.ofNat 64 8)).toNat < size + 8
      rw [show s.reg .rsp - BitVec.ofNat 64 8 + BitVec.ofNat 64 i - (s.reg .rsp - BitVec.ofNat 64 8) = BitVec.ofNat 64 i by bv_omega]
      exact lt_of_le_of_lt (by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _) hi⟩
  · exact offStack_of hst p hin hp
  · have := (Bool.and_eq_true .. ▸ hl).2
    have hab := List.all_eq_true.mp this b hb
    rw [List.all_cons, List.all_nil, Bool.and_true] at hab
    exact apart_of hab

theorem commitResults_eq (s : Stop) : proveCommitLoc.results s.data = commitResults s := rfl

theorem commitFrame_eq (s : Stop) : proveCommitLoc.frame s.data = commitFrame s := rfl

theorem oodFrame_eq (s : Stop) : proveOodLoc.frame s.data = oodFrame s := rfl

theorem commitMsg_eq {s : Stop} (hf : fits s.dataRegions = true) : (proveCommitLoc.msg s.data, 8 * proveCommitLoc.msgLen s.data) = commitMsg s := by
  simp only [proveCommitLoc, commitMsg, frameWord_eq hf]

theorem inlineDispatch_of {h : Host} {R : Rec} {s : Stop} {S : Nat} (hc : (inlineParts h R s S).all (·.2) = true) :
    letI : Host := h; InlineDispatchPre S (s.σP R) s.threadCount s.pool s.workers s.scratches (mleEvalVtables ++ fillEqVtables) s.data := by
  let : Host := h
  simp only [inlineParts, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at hc
  exact ⟨rodataSafe_of hc.1, offStack_of hc.2.1, mappedAt_of hc.2.2.1, wordAt_of hc.2.2.2.1, wordAt_of hc.2.2.2.2⟩

end

end ProverX64V3Clmul.Runtime.RealRun
