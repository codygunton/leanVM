module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12

/-!
# C12_09Start: a worker's start on a real run

`ProverAsm.Threads.Start.StartSafe` (`Threads/Start/Statement.lean`): a pool worker that enters `thread_start` with the box
that the pool's setup made (`StartBox`), its fresh thread-locals (`FreshTls`) and the image's words (`ThreadImage`) on its
view runs, or comes to a named end of `StartEnd`: the first generation load of the pool's loop with its registers and
thread-local words (`ready`), or a refused key or a failed allocation. The row checks the premises on the state at
`thread_start`'s entry of the first and the seventh worker to start (`recursion` has eight threads), and, as checks that
are no premises (`+ ready: …`), the facts of `ready` on the same thread's first arrival at the generation load
(`Closure0Closure1Closure12`, directive 51).

The variables, and how each is read from the record:

- `lib`, `G`, `Call`, `Spawn`, `rt`, `L`, `S0`, `Lg`, `R`, `F`: the thread model's; no record fixes them (free).
- `r`, `i`, `n`, `M`: the run, the thread, its start's moment, a later moment: the record's arriving thread, its
  arrival at `thread_start` as `n`, its arrival at the generation load as `M`.
- `t0`: the arriving thread; `t0.tb` is its block of thread-local storage, the FS base (`startTb`).
- `box`: RDI at the entry; `tp`, `dp`: the box's words at `0` and `8`; `p`, `num`: the closure's words at `32` and
  `40`; `wp`: the pool's word at `576`; `x0`: the handle's strong count (the word at `tp`) less the box's reference,
  `1`; `np`, `nl`: the handle's words at `24` and `32` (its name and the name's length); `o`: the other threads'
  references, a ghost of the model (free).
- `rt.budget` is `startBudget` (`2048`) in `StartStack`'s check.

What the theorem claims: `StartSafeAt`, a disjunction (it runs, or an end of `StartEnd`); the `+ ready` checks read
the `ready` end on the real run.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `thread_start`'s label. -/
def startFnLabel : Label := "_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3new12thread_start"

/-- The pool's loop. -/
def loopFnLabel : Label :=
  "_RINvNtNtCs8ZKwes1zzDd_3std3sys9backtrace28___rust_begin_short_backtraceNCNCNvCsbEINLP2WzYj_8parallel4pool0s_0uEB1d_"

/-- std's thread id `ID`'s `@DTPOFF` label. -/
def startIdLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF"

/-- The arriving thread's block of thread-local storage: its FS base. -/
def startTb (s : Stop) : BitVec 64 := BitVec.ofNat 64 s.thread.fsBase

/-- A word at the stop, as a value. -/
def wordB (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s a 8)

/-- The box at RDI, the closure's data. -/
def boxOf (s : Stop) : BitVec 64 := s.reg .rdi
def dpOf (s : Stop) : BitVec 64 := wordB s (boxOf s + 8#64)
def tpOf (s : Stop) : BitVec 64 := wordB s (boxOf s)
def poolOf (s : Stop) : BitVec 64 := wordB s (dpOf s + 32#64)
def numOf (s : Stop) : Nat := wordVal s (dpOf s + 40#64) 8
def wpOf (s : Stop) : BitVec 64 := wordB s (poolOf s + BitVec.ofNat 64 poolWorkers)

/-- **`StartBox`'s words**, the ghosts read from them. -/
def startBoxB [Kraken.Labels] (s : Stop) : Bool :=
  let box := boxOf s; let dp := dpOf s
  wordAtB s box 8 (tpOf s).toNat && wordAtB s (box + 8#64) 8 dp.toNat &&
    wordAtB s (box + 16#64) 8 (addrOf startVtableLabel).toNat && wordAtB s dp 8 0 && wordAtB s (dp + 16#64) 8 0 &&
    wordAtB s (dp + 24#64) 8 0 && wordAtB s (dp + 32#64) 8 (poolOf s).toNat && wordAtB s (dp + 40#64) 8 (numOf s)

/-- **`FreshTls`'s words.** -/
def freshTlsB [Kraken.Labels] (s : Stop) : Bool :=
  let tb := startTb s
  wordAtB s (tb + addrOf currentDtpoffLabel) 8 0 && wordAtB s (tb + addrOf startIdLabel) 8 0 &&
    wordAtB s (tb + addrOf spawnHooksDtpoffLabel) 8 0 && wordAtB s (tb + addrOf spawnHooksDtpoffLabel + 8#64) 1 1

/-- **`ThreadImage`'s words.** -/
def threadImageB [Kraken.Labels] (s : Stop) : Bool :=
  threadSyms.all (slotBoundB s) &&
    wordAtB s (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat &&
    wordAtB s (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat &&
    threadTlsIndexes.all fun l ↦ wordAtB s (addrOf l + 8#64) 8 0

/-- The runtime's GOT slots a worker's start reads beside `threadSyms`' (`Start.startRtSyms`). -/
def startRtSymsR : List Label := ["syscall", "memcpy", "free", "__cxa_thread_atexit_impl", "__tls_get_addr"]

/-- The library calls' stack budget taken in `StartStack`'s check: `rt.budget`. -/
def startBudget : Nat := 2048

/-- `startFrames` of the statement. -/
def startFramesR : Nat := 2048

/-- **`StartStack`'s facts**: the `startDepth` bytes below RSP and the return address mapped, not wrapping, RSP 8
modulo 16. -/
def startStackB (s : Stop) : Bool :=
  let sp := s.reg .rsp; let D := startFramesR + startBudget
  mappedAtB s (sp - BitVec.ofNat 64 D) (D + 8) && decide ((sp - BitVec.ofNat 64 D).toNat + (D + 8) ≤ 2 ^ 64) &&
    sp.toNat % 16 == 8

/-- **`StartTls`'s facts**: each thread-local word the start touches (`startTlsWords`) mapped, not wrapping. -/
def startTlsB [Kraken.Labels] (s : Stop) : Bool :=
  [(currentDtpoffLabel, 8), (startIdLabel, 8), (spawnHooksDtpoffLabel, 9), (workerIdDtpoffLabel, 8),
    (inTaskDtpoffLabel, 1)].all fun (w : Label × Nat) ↦
    mappedAtB s (startTb s + addrOf w.1) w.2 && decide ((startTb s + addrOf w.1).toNat + w.2 ≤ 2 ^ 64)

/-- The handle's name and its length. -/
def npOf (s : Stop) : BitVec 64 := wordB s (tpOf s + 24#64)
def nlOf (s : Stop) : Nat := wordVal s (tpOf s + 32#64) 8

/-- **`StartHandle`'s facts**, with `np` and `nl` read from the handle. -/
def startHandleB (s : Stop) : Bool :=
  let tp := tpOf s; let np := npOf s; let c := min (nlOf s - 1) 15
  mappedAtB s tp 40 && decide (tp.toNat + 40 ≤ 2 ^ 64) && tp.toNat % 8 == 0 && 1 ≤ nlOf s && mappedAtB s np c &&
    decide (np.toNat + c ≤ 2 ^ 64)

/-- **`StartRecord`'s facts**: the workers' array longer than `num`, the record's `Once` word `3`, its handle word
mapped. -/
def startRecordB (s : Stop) : Bool :=
  let wp := wpOf s; let num := numOf s
  mappedAtB s (poolOf s + BitVec.ofNat 64 poolWorkersLen) 8 &&
    decide (num < wordVal s (poolOf s + BitVec.ofNat 64 poolWorkersLen) 8) && wordAtB s (onceAddr wp num) 4 3 &&
    mappedAtB s (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8

/-- **`StartEnd.ready`'s facts** at the generation load `s`, from the entry `s0`. -/
def readyB [Kraken.Labels] (s0 s : Stop) : List (String × Bool) :=
  let tb := startTb s; let tp := tpOf s0; let wp := wpOf s0; let num := numOf s0
  [("rsp", s.reg .rsp == s0.reg .rsp - 376#64), ("r14", s.reg .r14 == poolOf s0), ("r13", s.reg .r13 == 0#64),
    ("tb", tb == startTb s0),
    ("WORKER_ID", wordAtB s (tb + addrOf workerIdDtpoffLabel) 8 num),
    ("IN_TASK", wordAtB s (tb + addrOf inTaskDtpoffLabel) 1 1),
    ("CURRENT", wordAtB s (tb + addrOf currentDtpoffLabel) 8 (tp + 16#64).toNat),
    ("entry", wordAtB s (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 tp.toNat),
    ("Once", wordAtB s (onceAddr wp num) 4 0),
    ("count", mappedAtB s tp 8 && 2 ≤ wordVal s tp 8 && wordVal s tp 8 - 2 + 1 ≤ wordVal s0 tp 8),
    ("DTORS", mappedAtB s (addrOf dtorsKeyLabel) 8 && wordVal s (addrOf dtorsKeyLabel) 8 != 0),
    ("rbx", s.reg .rbx == (Kraken.label! "syscall").toBitVec),
    ("rbp", s.reg .rbp == (Kraken.label! "__errno_location").toBitVec), ("df", dfB s),
    ("w16", wordAtB s (s0.reg .rsp - 376#64 + 16#64) 8 (tb + addrOf currentDtpoffLabel).toNat),
    ("w56", wordAtB s (s0.reg .rsp - 376#64 + 56#64) 8 (3 * num % 2 ^ 64))]

end

public section

theorem startBox_of [Kraken.Labels] {s : Stop} (h : startBoxB s = true) :
    WordAt s.data.dmem (boxOf s) 8 (tpOf s).toNat ∧ WordAt s.data.dmem (boxOf s + 8#64) 8 (dpOf s).toNat ∧
      WordAt s.data.dmem (boxOf s + 16#64) 8 (addrOf startVtableLabel).toNat ∧ WordAt s.data.dmem (dpOf s) 8 0 ∧
      WordAt s.data.dmem (dpOf s + 16#64) 8 0 ∧ WordAt s.data.dmem (dpOf s + 24#64) 8 0 ∧
      WordAt s.data.dmem (dpOf s + 32#64) 8 (poolOf s).toNat ∧ WordAt s.data.dmem (dpOf s + 40#64) 8 (numOf s) := by
  simp only [startBoxB, Bool.and_eq_true] at h
  exact ⟨wordAt_of h.1.1.1.1.1.1.1, wordAt_of h.1.1.1.1.1.1.2, wordAt_of h.1.1.1.1.1.2, wordAt_of h.1.1.1.1.2,
    wordAt_of h.1.1.1.2, wordAt_of h.1.1.2, wordAt_of h.1.2, wordAt_of h.2⟩

theorem freshTls_of [Kraken.Labels] {s : Stop} (h : freshTlsB s = true) :
    WordAt s.data.dmem (startTb s + addrOf currentDtpoffLabel) 8 0 ∧
      WordAt s.data.dmem (startTb s + addrOf startIdLabel) 8 0 ∧
      WordAt s.data.dmem (startTb s + addrOf spawnHooksDtpoffLabel) 8 0 ∧
      WordAt s.data.dmem (startTb s + addrOf spawnHooksDtpoffLabel + 8#64) 1 1 := by
  simp only [freshTlsB, Bool.and_eq_true] at h
  exact ⟨wordAt_of h.1.1.1, wordAt_of h.1.1.2, wordAt_of h.1.2, wordAt_of h.2⟩

theorem threadImage_of [Kraken.Labels] {s : Stop} (h : threadImageB s = true) : ThreadImage s.data.dmem := by
  simp only [threadImageB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun l hl ↦ wordAt_of (h.1.1.1 l hl), wordAt_of h.1.1.2, wordAt_of h.1.2, fun l hl ↦ wordAt_of (h.2 l hl)⟩

end

@[expose] public section

/-- The entry of the `nth` worker to start, and its first generation load after it. -/
def startStops (nth : Nat) : List StopReq :=
  [{ id := s!"thread_start#{nth}", sym := some startFnLabel, nth },
    { id := s!"loop@51=<thread_start#{nth}", sym := some loopFnLabel, directive := some 51,
      after := some s!"thread_start#{nth}", sameThread := true }]

/-- `StartMid.entry`'s facts at the entry `s` (its `pc` the stop's, RDI the box by `boxOf`), each with its name. -/
def startEntryB [Host] (s : Stop) : List (String × Bool) :=
  [("StartBox", startBoxB s), ("StartBox.noWrap", decide ((boxOf s).toNat + 24 ≤ 2 ^ 64)),
    ("StartBox.dpMapped", mappedAtB s (dpOf s) 56), ("StartBox.dpNoWrap", decide ((dpOf s).toNat + 56 ≤ 2 ^ 64)),
    ("FreshTls", freshTlsB s), ("ThreadImage", threadImageB s),
    ("startRtSyms", startRtSymsR.all (slotBoundB s)),
    ("roMapped", (threadTlsIndexes.all fun l ↦ mappedAtB s (addrOf l) 16 && decide ((addrOf l).toNat + 16 ≤ 2 ^ 64)) &&
      mappedAtB s (addrOf startVtableLabel) 32 && decide ((addrOf startVtableLabel).toNat + 32 ≤ 2 ^ 64)),
    ("StartStack", startStackB s), ("StartTls", startTlsB s),
    ("StartHandle", startHandleB s), ("tpNonzero", tpOf s != 0), ("StartRecord", startRecordB s),
    ("poolNoWrap", decide ((poolOf s + BitVec.ofNat 64 poolWorkers).toNat + 16 ≤ 2 ^ 64)),
    ("recordNoWrap",
      decide ((wpOf s + BitVec.ofNat 64 (workerBytes * numOf s + workerThread)).toNat + 12 ≤ 2 ^ 64)),
    ("count", mappedAtB s (tpOf s) 8 && decide (1 ≤ wordVal s (tpOf s) 8)),
    ("workers", mappedAtB s (poolOf s + BitVec.ofNat 64 poolWorkers) 8),
    ("DTORS", mappedAtB s (addrOf dtorsKeyLabel) 8),
    ("dtorsFn", mappedAtB s (addrOf dtorsKeyLabel + 8#64) 8),
    ("gotNoWrap", (threadSyms ++ startRtSymsR).all fun l ↦ decide ((gotAddr l).toNat + 8 ≤ 2 ^ 64)),
    ("vtNoWrap", decide ((addrOf handleVtableLabel + 32#64).toNat + 8 ≤ 2 ^ 64)), ("df", dfB s)]

/-- **`StackGotApart`** (an internal premise of `start_safe`, no premise of the statement): the runtime's GOT slots
(`runtimeSyms`) each apart from the stack's region below RSP. -/
def stackGotApartB [Kraken.Labels] (s : Stop) : Bool :=
  let sp := s.reg .rsp; let D := startFramesR + startBudget; let lo := (sp - BitVec.ofNat 64 D).toNat
  runtimeSyms.all fun l ↦ (gotAddr l).toNat + 8 ≤ lo || lo + (D + 8) ≤ (gotAddr l).toNat

/-- **`StartStackApart`'s regions** that the record fixes (the box, the closure's data, the workers' array, the
record's words, the handle's `ArcInner`, the name's copied bytes, `DTORS`, the thread-local words), each apart from
the stack's region below RSP; the image's words and the layout's blocks (`L` free) are not checked. -/
def stackApartB [Kraken.Labels] (s : Stop) : Bool :=
  let sp := s.reg .rsp; let D := startFramesR + startBudget; let lo := (sp - BitVec.ofNat 64 D).toNat
  let wp := wpOf s; let num := numOf s; let tb := startTb s
  let apart : BitVec 64 × Nat → Bool := fun (a, n) ↦ a.toNat + n ≤ lo || lo + (D + 8) ≤ a.toNat
  [(boxOf s, 24), (dpOf s, 56), (poolOf s + BitVec.ofNat 64 poolWorkers, 16),
    (wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4), (tpOf s, 40),
    (npOf s, min (nlOf s - 1) 15), (addrOf dtorsKeyLabel, 8), (tb + addrOf currentDtpoffLabel, 8),
    (tb + addrOf startIdLabel, 8), (tb + addrOf spawnHooksDtpoffLabel, 9), (tb + addrOf workerIdDtpoffLabel, 8),
    (tb + addrOf inTaskDtpoffLabel, 1)].all apart

/-- **`StartCountApart`'s regions** that the record fixes: the count's 8 bytes at `tp` apart from the kept bytes the
record fixes (the stack's region below RSP, the box, the closure's data, the workers' array, the record's words, the
handle's words at `tp + 16`, the name's copied bytes, the thread-local words); the image's words and `L`'s blocks are
not checked. -/
def countApartB [Kraken.Labels] (s : Stop) : Bool :=
  let sp := s.reg .rsp; let D := startFramesR + startBudget
  let wp := wpOf s; let num := numOf s; let tb := startTb s; let tp := (tpOf s).toNat
  let apart : BitVec 64 × Nat → Bool := fun (a, n) ↦ a.toNat + n ≤ tp || tp + 8 ≤ a.toNat
  [(sp - BitVec.ofNat 64 D, D + 8), (boxOf s, 24), (dpOf s, 56), (poolOf s + BitVec.ofNat 64 poolWorkers, 16),
    (wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4), (tpOf s + 16#64, 24),
    (npOf s, min (nlOf s - 1) 15), (tb + addrOf currentDtpoffLabel, 8),
    (tb + addrOf startIdLabel, 8), (tb + addrOf spawnHooksDtpoffLabel, 9), (tb + addrOf workerIdDtpoffLabel, 8),
    (tb + addrOf inTaskDtpoffLabel, 1)].all apart

/-- The start's thread-local words at the block `tb` (`startTlsWords`). -/
def tlsWordsR [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  let tb := startTb s
  [(tb + addrOf currentDtpoffLabel, 8), (tb + addrOf startIdLabel, 8), (tb + addrOf spawnHooksDtpoffLabel, 9),
    (tb + addrOf workerIdDtpoffLabel, 8), (tb + addrOf inTaskDtpoffLabel, 1)]

/-- Two regions apart, neither wrapping. -/
def apartR (a b : BitVec 64 × Nat) : Bool := a.1.toNat + a.2 ≤ b.1.toNat || b.1.toNat + b.2 ≤ a.1.toNat

/-- Every two regions of a list at different places apart. -/
def pairsApartR : List (BitVec 64 × Nat) → Bool
  | [] => true
  | a :: l => l.all (apartR a) && pairsApartR l

/-- **`StartWordsApart.cells`**: the cells `SPAWN_HOOKS` (16), `WORKER_ID`, `IN_TASK` at the block, pairwise apart. -/
def wordsCellsB [Kraken.Labels] (s : Stop) : Bool :=
  let tb := startTb s
  pairsApartR [(tb + addrOf spawnHooksDtpoffLabel, 16), (tb + addrOf workerIdDtpoffLabel, 8),
    (tb + addrOf inTaskDtpoffLabel, 1)]

/-- **`StartWordsApart.std`**: `CURRENT` and `ID` apart from each other thread-local word. -/
def wordsStdB [Kraken.Labels] (s : Stop) : Bool :=
  match tlsWordsR s with
  | c :: d :: rest => apartR c d && rest.all (apartR c) && rest.all (apartR d)
  | _ => false

/-- The blocks of `startBlocks` that the record fixes: the thread-local words, the record's words, `DTORS`, the
handle's `ArcInner` (the `errno` word's block is `L`'s, free). -/
def wordsBlocksR [Kraken.Labels] (s : Stop) : List (List (BitVec 64 × Nat)) :=
  let wp := wpOf s; let num := numOf s
  [tlsWordsR s, [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)],
    [(addrOf dtorsKeyLabel, 8)], [(tpOf s, 40)]]

/-- Blocks pairwise apart, region by region. -/
def blocksApartR : List (List (BitVec 64 × Nat)) → Bool
  | [] => true
  | x :: l => l.all (fun y ↦ x.all fun r ↦ y.all (apartR r)) && blocksApartR l

/-- **`StartWordsApart.blocks`** on the blocks the record fixes. -/
def wordsBlocksB [Kraken.Labels] (s : Stop) : Bool := blocksApartR (wordsBlocksR s)

/-- `StartImage`'s regions: the GOT slots of `threadSyms` and `startRtSyms`, the worker closure's vtable, the handle
closure's slot, the `tls_index`es and `DTORS`' destructor word. -/
def startImageR [Kraken.Labels] : List (BitVec 64 × Nat) :=
  threadSyms.map (fun l ↦ (gotAddr l, 8)) ++
    startRtSymsR.map (fun l ↦ (gotAddr l, 8)) ++
    [(addrOf startVtableLabel, 32), (addrOf handleVtableLabel + 32#64, 8)] ++
    threadTlsIndexes.map (fun l ↦ (addrOf l, 16)) ++ [(addrOf dtorsKeyLabel + 8#64, 8)]

/-- A region apart from the box's 24 bytes at `b`, neither wrapping. -/
def boxApartR (b : BitVec 64) (r : BitVec 64 × Nat) : Bool :=
  decide (r.1.toNat + r.2 ≤ 2 ^ 64) && (decide (r.1.toNat + r.2 ≤ b.toNat) || decide (b.toNat + 24 ≤ r.1.toNat))

/-- The regions `StartBoxApart` keeps the box apart from: the closure's data, the workers' array, the name's copied
bytes and the image's words (`startImageR`). -/
def boxOthersR [Kraken.Labels] (s : Stop) : List (BitVec 64 × Nat) :=
  [(dpOf s, 56), (poolOf s + BitVec.ofNat 64 poolWorkers, 16), (npOf s, min (nlOf s - 1) 15)] ++ startImageR

/-- **`StartBoxApart`'s regions** that the record fixes: the box's 24 bytes, not wrapping, apart from each of
`boxOthersR`. It gives the premise (`boxApart_of`, `RealRun/C12_09StartOf.lean`). -/
def boxApartB [Kraken.Labels] (s : Stop) : Bool :=
  decide ((boxOf s).toNat + 24 ≤ 2 ^ 64) && (boxOthersR s).all (boxApartR (boxOf s))

/-- **`StartWordsApart.reads`**: each stored region the record fixes apart from the box, the closure's data, the
workers' array, the name's copied bytes and the image's words (`DTORS` among them). -/
def wordsReadsB [Kraken.Labels] (s : Stop) : Bool :=
  let others := [(boxOf s, 24), (dpOf s, 56), (poolOf s + BitVec.ofNat 64 poolWorkers, 16),
    (npOf s, min (nlOf s - 1) 15)] ++ startImageR
  (wordsBlocksR s).all fun x ↦ x.all fun r ↦ others.all (apartR r)

/-- The premises at the entry `e`, and the `ready` checks at `g`. -/
def startChecks (e g : String) : List Premise :=
  [{ name := "StartMid", stops := [e], proved := false,
      check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
        let r := startEntryB s
        (verdictOf (r.all (·.2)) s!"fails: {(r.filter (!·.2)).map (·.1)}",
          s!"StartMid.entry: box {(boxOf s).toNat} = RDI, tb {(startTb s).toNat} = FS base, sp = RSP, " ++
            s!"rt.budget = {startBudget}, c = the word at tp less 1") },
    { atHost e "StartStackApart" (fun h s ↦ letI : Host := h; stackApartB s)
      (fun _ s ↦ s!"sp {(s.reg .rsp).toNat}")
      "L free: the regions the record fixes, the image's words and L's blocks not checked" with proved := false },
    { atHost e "StartCountApart" (fun h s ↦ letI : Host := h; countApartB s)
      (fun _ s ↦ s!"tp {(tpOf s).toNat}")
      "L free: the regions the record fixes, the image's words and L's blocks not checked" with proved := false },
    atHost e "StartBoxApart" (fun h s ↦ letI : Host := h; boxApartB s)
      (fun _ s ↦ s!"box {(boxOf s).toNat}") "the regions the record fixes (boxApart_of)",
    { atHost e "StartWordsApart.cells" (fun h s ↦ letI : Host := h; wordsCellsB s)
      (fun _ s ↦ s!"tb {(startTb s).toNat}") "the image's cells at the worker's block (from ImageLink.cellsApart)" with proved := false },
    { atHost e "StartWordsApart.std" (fun h s ↦ letI : Host := h; wordsStdB s)
      (fun _ s ↦ s!"tb {(startTb s).toNat}") "CURRENT and ID against each thread-local word" with proved := false },
    { atHost e "StartWordsApart.blocks" (fun h s ↦ letI : Host := h; wordsBlocksB s)
      (fun _ s ↦ s!"tp {(tpOf s).toNat}") "L free: the errno word's block not checked" with proved := false },
    { atHost e "StartWordsApart.reads" (fun h s ↦ letI : Host := h; wordsReadsB s)
      (fun _ s ↦ s!"box {(boxOf s).toNat}") "L free: the errno word not checked" with proved := false },
    atStop e "lt" (fun s ↦ mappedAtB s (tpOf s) 8 && decide (wordVal s (tpOf s) 8 + 2 < 2 ^ 63))
      (fun s ↦ s!"count {wordVal s (tpOf s) 8}") "x0 + 1 = the word at tp",
    atHost e "eq_hMod" (fun h _ ↦ letI : Host := h; (addrOf dtorsKeyLabel).toNat % 8 == 0)
      (fun h _ ↦ letI : Host := h; s!"DTORS {(addrOf dtorsKeyLabel).toNat}") "std's DTORS key",
    atHost e "+ StackGotApart: the runtime's GOT slots apart from the stack's region (start_safe's premise)"
      (fun h s ↦ letI : Host := h; stackGotApartB s) (fun _ s ↦ s!"sp {(s.reg .rsp).toNat}")
      "runtimeSyms' slots at their labels",
    { name := "+ ready: StartEnd.ready at the first generation load", stops := [e, g]
      check := fun c ↦ c.at e fun s0 ↦ c.at g fun s ↦ c.onHost fun h ↦ letI : Host := h
        let r := readyB s0 s
        (verdictOf (r.all (·.2)) s!"fails: {(r.filter (!·.2)).map (·.1)}", s!"num {numOf s0}") }]

def rowC12_09Start : Row where
  id := "C12_09Start"
  thm := "ProverAsm.Threads.Start.StartSafe"
  work := ["C12.09"]
  stops := startStops 1 ++ startStops 7
  premises := [
      .notChecked "ThreadsAt.forall" "a statement on the model: the threads of every state that the run reaches",
      .notChecked "ThreadsAt.forall#2" "free: L (the layout's stacks)",
      .notChecked "ThreadsAt.LayoutApart" "free: L (the threads' regions apart: blocks, errno words, rseq areas, stacks, records), discharged at the pool's setup",
      .notChecked "ThreadsAt.TlsIn" "free: L (each block holds the program's thread-locals: at the recorded host, a block of the PT_TLS size 160 by dtpoffIn_recorded)",
      .notChecked "LibModel" "a statement on the model: the library's contracts over all states, at the layout's errno offset",
      .notChecked "OwnApart" "a statement on the model: the library's bytes in every state",
      .notChecked "SpawnOk" "a statement on the model: every spawn of the library (pthread_create), trusted of glibc",
      .notChecked "s" "a statement on the model: the run's first state",
      .notChecked "forall" "free: Lg",
      .notChecked "StartHyp.refl" "free: R (the rely), discharged at the pool's setup",
      .notChecked "StartHyp.trans" "free: R (the rely), discharged at the pool's setup",
      .notChecked "StartHyp.keep" "free: R (the rely), discharged at the pool's setup",
      .notChecked "StartHyp.dtors" "free: R (the rely), discharged at the pool's setup",
      .notChecked "StartHyp.wr" "free: R (the rely), discharged at the pool's setup",
      .notChecked "StartHyp.lib" "free: R and Lg, discharged at the pool's setup",
      .notChecked "StartHyp.mapped" "free: R (the rely), discharged at the pool's setup",
      .notChecked "forall#2" "free: F (apart from the start's writes)",
      .notChecked "StartStackIn" "free: L (the layout's stacks), discharged at the pool's setup",
      .byTheorem "StartTlsFit" "ProverAsm.P03.Recorded.startTlsFit_recorded" "a fact of the program's labels, at the recorded host" [],
      .notChecked "thr" "a statement on the model: the thread's slot in the system's state",
      .notChecked "mode" "a statement on the model: the thread's mode",
      .notChecked "forall#3" "a statement on the model: no thread at a stop before M (StartSafe's window)",
      .notChecked "forall#4" "a statement on the model: the start not ended before M (StartSafe's window)",
      .notChecked "KeepOn" "a statement on the model: the other threads' moves over the run",
      .notChecked "le" "free: o (the other threads' references at 0, at most x0)",
      .notChecked "CountOn" "a statement on the model: the other threads' moves on the count, discharged at the pool's setup",
      .notChecked "BoxOn" "a statement on the model: the other threads' moves on the live box, discharged at the pool's setup",
      .notChecked "BoxNotLib" "a statement on the model: the library's bytes while the box is live, discharged at the pool's setup"] ++
    startChecks "thread_start#1" "loop@51=<thread_start#1" ++
    (startChecks "thread_start#7" "loop@51=<thread_start#7").map fun p ↦
      { p with name := (if p.name.startsWith "+ " then p.name else "+ " ++ p.name) ++ " (the seventh worker)" }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
