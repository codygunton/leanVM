module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2RowsMore
public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import ProverX64V3Clmul.Ntt.Replicate.Contract
public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverAsm.Contract.Commit.CallerMem

/-!
# The keyed checks of `transform`'s entry (C4.04, C4.06, C4.07)

**The stacks.** `WholeParts` (`Transform/WholeParts.lean`) binds the model's stacks: `Sg + 1384 ≤ S` and `rt.budget + 2384 ≤ Sg`, so `S` is at least
`3768 + rt.budget`; the rows took `S = libStackW2 = 2048` before, for which no `Sg` exists. The row now chooses: the library's stack
`rt.budget = libStackW2` (as in the other rows), `Sr = Sc = St = libStackW2`, `Sg = rt.budget + 2384`, `Ss = Sg - 160`, and `S` (`tfS`) the least that
the five bounds on `S` allow. The bounds are then checks on these values, and every state check is at `tfS`.

**The entry.** `Call.Entry` at `transform`'s entry, the parts that the record decides: the direction flag, RSP modulo 16, `RtPre` and `PoolReady` on
`Stop.σP`, the tables and vtables, `fsz ≤ c.S`, the stack argument's word apart from the source and the result, and the words of the arguments that
`TransformPre` ties to the registers (`tfArgs`: the window at RDX, the source at R8, `start` in RCX, the table's dimension at `rsi + 40`, the sink's
vtable the stack argument).

`callerMemParts` is `CallerMem c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.inTask c.m0` clause by clause, `dispatchOffParts` `DispatchOff`. The keys
`Entry.itOk` to `Entry.vt` but `Entry.sink` follow from these two and `Pre c` by the lemmas of `Transform/WholePre.lean` (`itOk_of_mem`,
`offShared_of`, `inlShared_of_mem`, `scratchTls_of`, `passShared_of`, `inTaskTls_of`, `midRo_of`, `vtOff_of`, and `Call.Entry.of_clauses` for the
rest): the check is of `CallerMem` and `DispatchOff`; the lemmas take `Pre c` too, whose clauses on the job `c.j` are free. No lemma turns the
`Bool`s into `CallerMem` yet. `Entry.clear` is `IN_TASK`'s byte read.

`tfPreParts` are the state clauses of `TransformPre`'s `∃ ev tb, …`, the buffers `ev`, `tb` the table's in memory: the clause also has
`SinkAdmissible`, a contract on the sink's code with the job `c.j`, so the key stays `not checked` and the state clauses are a `+` line.

What stays open, and why: `Entry.pre.pre.Ready`, `forall`, `forall#2`, `forall#3` and `Entry.sink` speak of the sink's job `c.j`, its bytes `c.J`
and heap `c.H`, ghosts that no run fixes (C4.06's `readJobP`, `readJ` are the theorem's choice).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit (callerRo passTable passArms)

@[expose] public section

/-! ## The stacks -/

/-- `rt.budget`, `Sr`, `Sc`, `St`: the library's stack, as in the other rows. -/
def tfBudget : Nat := libStackW2
def tfSg : Nat := tfBudget + 2384
def tfSs : Nat := tfSg - 160

/-- `c.S`: the least that `tlmStack`, `claimStack`, `replTls`, `replBound` and the frame allow. -/
def tfS : Nat :=
  max (tfSg + 1384) (max (ProverX64V3Clmul.Ntt.Replicate.replStack tfBudget + drainFrame + 176 + 624)
    (max (ProverX64V3Clmul.Ntt.Transpose.tlmStack tfBudget + 624) (max (tfBudget + 176 + 624) ProverX64V3Clmul.Ntt.Transform.fsz)))

def tfStackText : String :=
  s!"rt.budget = Sr = Sc = St = {tfBudget}, Sg = {tfSg}, Ss = {tfSs}, S = {tfS}"

/-- The stack bounds of `WholeParts` (`pre` is `Parts.` or `WholeParts.`), on the chosen values. -/
def tfStackPremises (e pre : String) : List Premise :=
  let B := tfBudget
  let k := fun (name : String) (b : Bool) ↦ atStop e (pre ++ name) (fun _ ↦ b) (fun _ ↦ tfStackText) s!"the row's choice: {tfStackText}"
  [ k "tlmStack" (decide (ProverX64V3Clmul.Ntt.Transpose.tlmStack B + 624 ≤ tfS)),
    k "claimStack" (decide (tfSg + 1384 ≤ tfS)),
    k "replRoom" (decide (B ≤ B)),
    k "replTls" (decide (B + 176 + 624 ≤ tfS)),
    k "replBound" (decide (ProverX64V3Clmul.Ntt.Replicate.replStack B + drainFrame + 176 + 624 ≤ tfS)),
    k "sinkStack" (decide (tfSs + 160 ≤ tfSg)),
    k "room" (decide (B + 2384 ≤ tfSg)) ]

/-! ## The arguments -/

/-- `transform`'s arguments as the entry holds them. -/
structure TfArgs where
  win : BitVec 64
  w : BitVec 64
  len : Nat
  numNtts : Nat
  firstRow : Nat
  src : BitVec 64
  msgPtr : BitVec 64
  msgLen : Nat
  nLanes : Nat
  N : Nat
  start : Nat
  vt : BitVec 64

def tfArgs (s : Stop) : TfArgs :=
  let win := s.reg .rdx; let src := s.reg .r8
  { win, w := BitVec.ofNat 64 (wordVal s win 8), len := wordVal s (win + 8#64) 8, numNtts := wordVal s (win + 16#64) 8,
    firstRow := wordVal s (win + 24#64) 8, src, msgPtr := BitVec.ofNat 64 (wordVal s (src + 8#64) 8), msgLen := wordVal s (src + 16#64) 8,
    nLanes := wordVal s (src + 24#64) 8, N := wordVal s (s.reg .rsi + 40#64) 8, start := (s.reg .rcx).toNat,
    vt := BitVec.ofNat 64 (wordVal s (s.reg .rsp + 8#64) 8) }

def TfArgs.rows (a : TfArgs) : Nat := if a.numNtts = 0 then 0 else a.len / a.numNtts

def TfArgs.text (a : TfArgs) : String :=
  s!"win {a.win.toNat}, w {a.w.toNat}, len {a.len}, numNtts {a.numNtts}, windowRows {a.rows}, firstRow {a.firstRow}, N {a.N}, start {a.start}, " ++
    s!"src {a.src.toNat}, msgPtr {a.msgPtr.toNat}, msg.length {a.msgLen}, nLanes {a.nLanes}, sink vtable {a.vt.toNat}"

/-- `a.regions (reg m .rdi) (reg m .rsi) ev tb`, `ev` and `tb` the table's buffers in memory. -/
def tfRegions (s : Stop) (a : TfArgs) : List (BitVec 64 × Nat) :=
  [(s.reg .rdi, 48), (a.win, windowBytes), (a.w, 8 * a.len), (a.src, 32), (a.msgPtr, 8 * a.msgLen)] ++
    nttRegions (s.reg .rsi) (vecPtr s (s.reg .rsi)) (vecPtr s (off (s.reg .rsi) 24)) a.N

/-! ## `CallerMem` and `DispatchOff` -/

/-- `CallerByte S σ T pool wp cell sc a m q` for each byte `q` of `r`. -/
def callerByteParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) (a : TfArgs) (r : BitVec 64 × Nat) : List (String × Bool) :=
  [ ("mapped", mappedAtB s r.1 r.2), ("not own", offOwnB R s r), ("no GOT slot", gotApartB r.1 r.2), ("off the stack", offStackB s S [r]),
    ("in no scratch", regionsApartB [r] (s.scratches.regions s.threadCount)), ("not the source", apartB r.1 r.2 a.src 32),
    ("not the window's words", apartB r.1 r.2 a.w (8 * a.len)), ("none of DispatchReads/WorkerMem", regionsApartB [r] (readsRanges R s)) ]

/-- `PassTableAt`: the gathered pass's jump table. -/
def passTableB [Kraken.Labels] (s : Stop) : Bool :=
  noWrapB (addrOf passTable) 16 && (List.range passArms.length).all fun i ↦
    let a := addrOf passTable + BitVec.ofNat 64 (4 * i)
    mappedAtB s a 4 && decide ((BitVec.ofNat 32 (wordVal s a 4)).signExtend 64 + addrOf passTable = addrOf (passArms.getD i ""))

/-- **`CallerMem`**, clause by clause, at `transform`'s entry with `S` bytes of stack. -/
def callerMemParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) : List (String × Bool) :=
  let a := tfArgs s; let it := inTaskB s; let arg := s.reg .rsp + 8#64; let T := s.threadCount
  let sub := fun (pre : String) (ps : List (String × Bool)) ↦ ps.map fun (x, b) ↦ (s!"{pre}: {x}", b)
  sub "arg" (callerByteParts R s S a (arg, 8)) ++
  [ ("argSource", apartB arg 8 a.src 32), ("argResult", apartB arg 8 (s.reg .rdi) 48) ] ++
  sub "inTask" (callerByteParts R s S a (it, 1)) ++
  [ ("itArg", regionsApartB [(it, 1)] [(arg, 8)]),
    ("itArgs", regionsApartB [(it, 1)] (tfRegions s a ++ tableRegions transformTables)),
    ("itRo", decide (T < 2) || regionsApartB threadRoRanges [(it, 1)]) ] ++
  (callerRo.flatMap fun r ↦ sub s!"ro ({r.1.toNat}, {r.2})" (callerByteParts R s S a r ++ [("not IN_TASK's", regionsApartB [r] [(it, 1)])])) ++
  [ ("inTaskIndex", tlsIndexAtB s (addrOf inTaskTlsIndexLabel)), ("scratchIndex", tlsIndexAtB s (addrOf scratchTlsIndexLabel)),
    ("table", passTableB s), ("record", mappedAtB s a.win windowBytes),
    ("lanes", decide (a.numNtts ≤ 4096)), ("msgNe", decide (a.msgPtr ≠ 0)), ("winNe", decide (a.w ≠ 0)),
    ("dtpoff", decide (BitVec.ofNat 64 s.scratches.off = addrOf scratchDtpoffLabel)),
    ("cxa", decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)) ]

/-- **`DispatchOff S σ T pool wp sc m`**: no scratch byte on the stack, and with two threads or more the `call` slots of `transform`'s vtables off all
that the call and the pool's threads write. -/
def dispatchOffParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) : List (String × Bool) :=
  let T := s.threadCount
  ("DispatchOff.scr", offStackB s S (s.scratches.regions T)) ::
    transformVtables.map fun v ↦
      let r := (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8)
      (s!"DispatchOff.vt {v.1}", decide (T < 2) || (offOwnB R s r && offStackB s S [r] && regionsApartB [r] (s.scratches.regions T) &&
        apartB r.1 r.2 (s.reg .r8) 32 && regionsApartB [r] (poolRanges s) && regionsApartB [r] (lateRanges R s)))

/-- The ghosts `b` and `w` of `keepArgs m0 msg b w buf`: `2^(N - b)` rows a window, from row `2^(N - b) · (w - 1)`. -/
def keepB (a : TfArgs) : Nat := a.N - Nat.log2 a.rows
def keepW (a : TfArgs) : Nat := (if a.rows = 0 then 0 else a.firstRow / a.rows) + 1

/-- What `keepArgs m0 msg b w buf` fixes of the entry's arguments: the window at `320`, the source at `240` and the sink's data at `296` of one frame, the sink's vtable, and the window's rows for `b`, `w`. -/
def keepParts [Kraken.Labels] (s : Stop) : List (String × Bool) :=
  let a := tfArgs s
  [ ("the window, RDX = R8 + 80", decide (a.win = a.src + 80#64)), ("the sink's data, R9 = R8 + 56", decide (s.reg .r9 = a.src + 56#64)),
    ("the sink's vtable", decide (a.vt = addrOf ProverAsm.Statement.Commit.X64.commitSinkVtableLabel)),
    ("windowRows = 2^(N - b), b ≤ 1", decide (a.rows = 2 ^ (a.N - keepB a) ∧ keepB a ≤ 1)),
    ("0 < w ≤ 2^b, firstRow = windowRows * (w - 1)", decide (0 < keepW a ∧ keepW a ≤ 2 ^ keepB a ∧ a.firstRow = a.rows * (keepW a - 1))) ]

/-- The state clauses of `TransformPre`'s `∃ ev tb, …` but `SinkAdmissible`, `ev` and `tb` the table's buffers in memory. -/
def tfPreParts [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) : List (String × Bool) :=
  let a := tfArgs s; let T := s.threadCount; let rs := tfRegions s a; let ts := tableRegions transformTables
  [ ("NttAt", nttAtB s (s.reg .rsi) a.N),
    ("WindowAt", usizeAtB s a.win a.w.toNat && usizeAtB s (a.win + 8#64) a.len && usizeAtB s (a.win + 16#64) a.numNtts &&
      usizeAtB s (a.win + 24#64) a.firstRow && mappedAtB s (a.win + 32#64) 1 && noWrapB a.w (8 * a.len) && decide (a.w.toNat % 8 = 0) &&
      mappedAtB s a.w (8 * a.len) && decide (a.len = a.rows * a.numNtts)),
    ("1 ≤ start ≤ N ≤ 63", decide (1 ≤ a.start ∧ a.start ≤ a.N ∧ a.N ≤ 63)),
    ("windowRows = 2^N or 2^(N-1) and rebuilds", decide (a.rows = 2 ^ a.N) || (decide (a.rows = 2 ^ (a.N - 1)) && (let ds := planDeepStart T a.N a.numNtts a.start; let maxG := planFit (2 ^ 17) a.numNtts
        decide (a.start < ds ∧ a.numNtts % 8 = 0 ∧ 3 ≤ a.N - a.start - min (ds - a.start) maxG ∧ ds - a.start ≤ maxG)))),
    ("firstRow % windowRows = 0, firstRow + windowRows ≤ 2^N", decide (a.rows ≠ 0 ∧ a.firstRow % a.rows = 0 ∧ a.firstRow + a.rows ≤ 2 ^ a.N)),
    ("the source", usizeAtB s a.src 3 && usizeAtB s (a.src + 8#64) a.msgPtr.toNat && usizeAtB s (a.src + 16#64) a.msgLen &&
      usizeAtB s (a.src + 24#64) a.nLanes && mappedAtB s a.msgPtr (8 * a.msgLen) &&
      decide (a.msgLen = a.nLanes * 2 ^ (a.N - a.start) ∧ 0 < a.nLanes ∧ a.nLanes ≤ a.numNtts)),
    ("the sink's data ≠ 0, the stack argument mapped", decide (s.reg .r9 ≠ 0) && mappedAtB s (s.reg .rsp + 8#64) 8),
    ("the sink's vtable slot", mappedAtB s (a.vt + BitVec.ofNat 64 vtableCall) 8),
    ("the result mapped", mappedAtB s (s.reg .rdi) 48),
    ("RegionsRo", regionsRoB R s S rs ts), ("ScratchPre", scratchPreB s (rs ++ ts)),
    ("PanicFree", panicFreeB s S (rs ++ ts ++ s.scratches.regions T)),
    ("RodataSafe", rodataSafeB R s (ts ++ [(TranscriptTier.panicCountAddr, 8)])),
    ("SharedApart", sharedApartB R s S (rs ++ ts) ts) ]

/-- A check of the parts `ps` at the stop `e`, under the keys `name`: a failure names the parts that fail. -/
def partsPremise (name e : String) (ps : Host → Rec → Stop → List (String × Bool)) (ghosts : String) : Premise :=
  { name, stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
      let bad := (ps h c.rcd s).filter (!·.2)
      (if bad.isEmpty then .holds else .fails (", ".intercalate (bad.map (·.1))), s!"{ghosts}; {(tfArgs s).text}; {s.poolText c.rcd}") }

/-- The keys of `Call.Entry` that follow from `CallerMem`, `DispatchOff` and `Pre c`. -/
def entryMemKeys : String :=
  " & ".intercalate (["itOk", "arg", "offShared", "pub", "tp", "inl", "tls", "inTaskTls", "pass", "caller", "callerPool", "mid", "vt"].map ("Entry." ++ ·))

/-- The entry premises of `Call.Entry` at the stop `e` that the record decides, at the stack `S`. -/
def transformEntry (e : String) (S : Nat := tfS) : List Premise :=
  [ dfK e "Entry.pre.pre.df",
    rspK e "Entry.pre.pre.eq_hMod" 8,
    rtPrePremise "Entry.pre.pre.RtPre" e S,
    poolReadyPremise "Entry.pre.pre.PoolReady" e,
    atHost e "Entry.pre.pre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s S transformTables) fun _ s ↦ s!"rsp {s.reg .rsp}, S = {S}",
    atHost e "Entry.pre.pre.VtablesAt" (fun h s ↦ letI : Host := h; vtablesAtB s transformVtables) fun _ s ↦ s!"rsp {s.reg .rsp}",
    atStop e "Entry.pre.stack" (fun _ ↦ decide (ProverX64V3Clmul.Ntt.Transform.fsz ≤ S)) (fun _ ↦ s!"fsz {ProverX64V3Clmul.Ntt.Transform.fsz}, S {S}"),
    atStop e "Entry.pre.argSrc" (fun s ↦ apartB (s.reg .rsp + 8#64) 8 (s.reg .r8) 32) argsText "the stack argument's word at rsp + 8",
    atStop e "Entry.pre.argRes" (fun s ↦ apartB (s.reg .rsp + 8#64) 8 (s.reg .rdi) 48) argsText "the stack argument's word at rsp + 8",
    atStop e "Entry.lanes" (fun s ↦ decide (wordVal s (s.reg .rdx + 16#64) 8 ≤ 4096)) argsText "numNtts: the window's word at rdx + 16",
    atStop e "Entry.msgNe" (fun s ↦ decide (wordVal s (s.reg .r8 + 8#64) 8 ≠ 0)) argsText "msgPtr: the source's word at r8 + 8",
    atStop e "Entry.winNe" (fun s ↦ decide (wordVal s (s.reg .rdx) 8 ≠ 0)) argsText "w: the window's word at rdx",
    partsPremise entryMemKeys e (fun h R s ↦ letI : Host := h; callerMemParts R s S ++ dispatchOffParts R s S)
      s!"CallerMem and DispatchOff at S = {S}; the keys follow by the lemmas of WholePre.lean, which take Pre c too",
    atHost e "Entry.clear" (fun h s ↦ letI : Host := h; wordAtB s (inTaskB s) 1 0) fun h s ↦ letI : Host := h; s!"IN_TASK at {(inTaskB s).toNat}",
    .notChecked "Entry.sink" "free: c.j, c.J, c.H (the sink's job, its bytes and heap): SinkOff is InTaskOff, whose slot and inTask clauses speak of them",
    .notChecked "Entry.pre.pre.exists"
      "a contract over all states: the clause has SinkAdmissible, a contract on the sink's code with the free job c.j; its state clauses are the + line",
    Premise.onRecords <| partsPremise "+ Entry.pre.pre.exists: the state clauses of TransformPre's ∃ ev tb (left out: SinkAdmissible, the sink's entry in its vtable slot, and the clauses on J and H)" e (fun h R s ↦ letI : Host := h; tfPreParts R s S)
      s!"S = {S}; ev, tb: the table's buffers at rsi + 8 and rsi + 32" ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
