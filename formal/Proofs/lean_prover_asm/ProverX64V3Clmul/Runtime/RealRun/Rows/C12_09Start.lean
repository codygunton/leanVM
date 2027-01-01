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
  `1`; `o`: the other threads' references, a ghost of the model (free).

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
    ("DTORS", mappedAtB s (addrOf dtorsKeyLabel) 8 && wordVal s (addrOf dtorsKeyLabel) 8 != 0)]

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

/-- The premises at the entry `e`, and the `ready` checks at `g`. -/
def startChecks (e g : String) : List Premise :=
  [atHost e "StartBox" (fun h s ↦ letI : Host := h; startBoxB s)
      (fun _ s ↦ s!"box {(boxOf s).toNat}, data {(dpOf s).toNat}")
      "box = RDI, tp dp p num wp x0 read from the box, the closure and the pool",
    atHost e "FreshTls" (fun h s ↦ letI : Host := h; freshTlsB s) (fun _ s ↦ s!"tb {(startTb s).toNat}") "tb = FS base",
    atHost e "ThreadImage" (fun h s ↦ letI : Host := h; threadImageB s) (fun _ _ ↦ "a slot, vtable or index word"),
    atStop e "lt" (fun s ↦ mappedAtB s (tpOf s) 8 && decide (wordVal s (tpOf s) 8 + 2 < 2 ^ 63))
      (fun s ↦ s!"count {wordVal s (tpOf s) 8}") "x0 + 1 = the word at tp",
    atStop e "WordAt" (fun s ↦ mappedAtB s (tpOf s) 8 && decide (1 ≤ wordVal s (tpOf s) 8))
      (fun s ↦ s!"tp {(tpOf s).toNat}") "x0 + 1 = the word at tp",
    atStop e "WordAt#2" (fun s ↦ mappedAtB s (poolOf s + BitVec.ofNat 64 poolWorkers) 8)
      (fun s ↦ s!"p {(poolOf s).toNat}") "wp = the word at p + 576",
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
      .notChecked "ErrnoCalls" "a statement on the model: the library's calls of __errno_location over all states",
      .notChecked "OwnApart" "a statement on the model: the library's bytes in every state",
      .notChecked "s" "a statement on the model: the run's first state",
      .notChecked "Fair.threads" "a statement on the model: the scheduler over the run",
      .notChecked "Fair.drains" "a statement on the model: the store buffers over the run",
      .notChecked "forall" "free: Lg",
      .notChecked "le" "a statement on the model: the moments n and M",
      .notChecked "StartHyp" "a statement on the model: the rely R, discharged at the pool's setup",
      .notChecked "forall#2" "free: F (apart from the start's writes)",
      .notChecked "thr" "a statement on the model: the thread's slot in the system's state",
      .notChecked "mode" "a statement on the model: the thread's mode",
      atStop "thread_start#1" "pc" (fun _ ↦ true) (fun _ ↦ "") "the stop is thread_start's entry",
      atStop "thread_start#1" "reg" (fun _ ↦ true) (fun s ↦ s!"{(boxOf s).toNat}") "box = RDI",
      .notChecked "KeepOn" "a statement on the model: the other threads' moves over the run",
      .notChecked "eq" "free: o (the other threads' references at n are x0)",
      .notChecked "CountOn" "a statement on the model: the other threads' moves on the count, discharged at the pool's setup"] ++
    startChecks "thread_start#1" "loop@51=<thread_start#1" ++
    (startChecks "thread_start#7" "loop@51=<thread_start#7").map fun p ↦
      { p with name := (if p.name.startsWith "+ " then p.name else "+ " ++ p.name) ++ " (the seventh worker)" }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
