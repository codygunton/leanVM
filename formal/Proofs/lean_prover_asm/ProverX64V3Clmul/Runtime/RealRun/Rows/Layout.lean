module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1210
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12_09Start
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import ProverX64V3Clmul.Runtime.RealRun.ThreadRegions

/-!
# The threads' layout on the recorded processes (`ThreadsAt`, `StartTlsIn`, `PoolApart`, `OwnApart`, the `errno` word)

The layout `L : PoolLayout` is read from the record as the real process has it, at each recorded stop (`layoutReal`):

- thread `i`: the threads of the stop sorted by thread id; thread `0` is the process's first thread (the dispatcher), the others in the order of their creation (the model's numbers);
- `L.tp i` = `tb` = the thread's `fs_base`: **x86-64's thread pointer, the TCB (`struct pthread`)**; every `@DTPOFF` offset is negative: the thread-locals lie BELOW it;
- `L.tls i` = `(tp - prog, prog)`: the program's own `PT_TLS` block, `prog = 0xa0` (`readelf -l wave0.elf`), ending at the thread pointer;
- `L.stack i`: thread `0`: the mapping that has its RSP (`[stack]`); a worker: glibc puts its static TLS (the program's block, `libgcc_s`' 8 bytes, `libc`'s 0x88) and its `struct pthread` at
  the top of the thread's stack mapping, so its stack is the mapping from its low end to `tp - statics`, `statics = 0x130`;
- the `errno` word is `tp - 0x108`: `libc`'s block is `[tp - 0x130, tp - 0xa8)`, `errno` at `+0x28`; measured too as `rax - fs_base` at each return of `__errno_location` (the last premise);
  `L.errnoOff` is the distance from `tb` (`-0x108`), the library's parameter that `__errno_location` adds to the thread pointer;
- `L.p`, `L.wp`, `L.T`, `L.record i`: as `Pool.lean` reads them, when the pool is up at the stop.

The numbers of `recordedShape` are those of the recorded instance (glibc 2.41, `wave0.elf` linked dynamically against it): the program's `PT_TLS` memsz, the `libgcc_s` and `libc` blocks below it, `errno`'s place.

Each premise is one property on one class of moment, over all the stops of the record that are of that class:

- `start`: a worker's entry into `thread_start` (the pool's setup, one arrival per worker recorded);
- `drain`: the dispatcher's entry into `drain` (a dispatch, the pool complete);
- `later`: any other recorded stop with two or more threads (later dispatches' work);
- `solo`: any recorded stop with one thread (before the pool, or a one-thread process).

Forms of the one line in question: `tb = (L.tls i).1` (the text as written: the block's START) and `tb = (L.tls i).1 + (L.tls i).2` (the block's END); `StartTlsIn L i tb` with the real `tb`, and with `(L.tls i).1` as the proofs use it.

`PoolApart`'s five clauses (`kept`, `stack`, `arr`, `cnt`, `cur`) compare a worker's own footprint (`WorkerOwn`: its loop frame, `Bo j`, the entry word, `exited`) with the other workers' kept bytes, stacks, the array word, the handles' counts and the `CURRENT` cells.
`Bo j` holds the worker's own blocks (its stack, thread-locals, `errno` word, record), so the clauses come down to the pairwise apartness of the threads' and the pool's regions (`apart`) and to where the `CURRENT` cell is (`curStart`, `curEnd`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64

@[expose] public section

def lhx (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The last 24 characters of a symbol. -/
def ltail (x : String) : String := String.ofList (x.toList.drop (x.length - 24))
def lhb (b : BitVec 64) : String := lhx b.toNat
def lrng (r : BitVec 64 × Nat) : String := s!"[{lhb r.1}, +{lhx r.2})"

/-- **The layout**: the fields of `PoolLayout` (`Threads/Design/X64.lean`) that the premises read; `Rows/LayoutOf.lean` has the map to it. -/
structure RLayout where
  p : BitVec 64
  wp : BitVec 64
  T : Nat
  tls : Nat → BitVec 64 × Nat
  stack : Nat → BitVec 64 × Nat
  record : Nat → BitVec 64
  tp : Nat → BitVec 64
  errnoOff : BitVec 64

/-- `startTlsWords`: the thread-local words a worker's start touches (`LayoutOf.lean`: equal to the statement's). -/
def startTlsWordsR : List (Label × Nat) :=
  [(currentDtpoffLabel, 8), (startIdLabel, 8), (spawnHooksDtpoffLabel, 9), (workerIdDtpoffLabel, 8), (inTaskDtpoffLabel, 1)]

/-- The bytes `[a, a + n)` lie in the region `r`. -/
def inside (a : BitVec 64) (n : Nat) (r : BitVec 64 × Nat) : Bool := decide (n ≤ r.2 ∧ (a - r.1).toNat + n ≤ r.2)

section
variable [Kraken.Labels]

/-- The pool is up at the stop: `TOPOLOGY` has two or more threads, `POOL`'s word and the workers' array are mapped. -/
def poolUpB (s : Stop) : Bool :=
  decide (2 ≤ s.threadCount) && decide (s.pool ≠ 0) && mappedAtB s s.pool poolBytes && mappedAtB s s.workers (workerBytes * s.threadCount)

/-- **The layout of the real process at the stop.** -/
def layoutReal (P : TlsShape) (s : Stop) : RLayout :=
  let ts := ths s; let up := poolUpB s
  let tp : Nat → BitVec 64 := fun i ↦ match ts[i]? with | some t => thrPtr t | none => 0
  { p := if up then s.pool else 0
    wp := if up then s.workers else 0
    T := if up then max s.threadCount ts.length else ts.length
    tls := fun i ↦ match ts[i]? with | some t => tlsOf P t | none => (0, 0)
    stack := fun i ↦ match ts[i]? with
      | none => (0, 0)
      | some t =>
        if i == 0 then (BitVec.ofNat 64 t.stackLo, t.stackHi - t.stackLo)
        else (BitVec.ofNat 64 t.stackLo, (tp i - BitVec.ofNat 64 P.statics).toNat - t.stackLo)
    record := fun i ↦ if up && s.started i then s.threadRec i else 0
    tp := tp
    errnoOff := 0 - BitVec.ofNat 64 P.errnoBelow
    }

/-- **The stack a thread may use below RSP**: a worker's start (`startDepth`: `startFrames` 2048 and `rt.budget` 2048), the largest of the budgets. -/
def stackBudget : Nat := 2048 + 2048

/-- A check's failure text, if it fails. -/
abbrev Fact := String × (Unit → Option String)

/-- The first failure over the threads. -/
def perThread (s : Stop) (f : Nat → Thread → Option String) : Option String :=
  let ts := ths s
  (List.range ts.length).findSome? fun i ↦ (ts[i]?).bind (f i)

/-- **The properties at a stop**, each by its key (lazily: only the asked one runs). -/
def layoutFacts (R : Rec) (P : TlsShape) (s : Stop) : List Fact :=
  let L := layoutReal P s; let up := poolUpB s
  let offs := startTlsWordsR.map fun w ↦ (addrOf w.1, w.2)
  let cur := addrOf currentDtpoffLabel; let wid := addrOf workerIdDtpoffLabel
  let tb0 : Nat → BitVec 64 := fun i ↦ (L.tls i).1
  let tbE : Nat → BitVec 64 := fun i ↦ (L.tls i).1 + BitVec.ofNat 64 (L.tls i).2
  let who := fun (i : Nat) (t : Thread) ↦ s!"thread {i} (tid {t.tid}, tp {lhb (thrPtr t)})"
  let errno := fun (t : Thread) ↦ (errnoOf P t).1
  let regs : Nat → Thread → List (String × (BitVec 64 × Nat)) := fun i t ↦
    [(s!"stack {i}", L.stack i), (s!"tls {i}", L.tls i), (s!"errno {i}", (errno t, 4))] ++
      (if L.record i == 0 then [] else [(s!"record {i}", (L.record i, threadBytes))])
  let allRegs : List (String × (BitVec 64 × Nat)) :=
    ((List.range (ths s).length).filterMap fun i ↦ ((ths s)[i]?).map (regs i)).flatten ++
      (if up then [("pool", (L.p, poolBytes)), ("workers array", (L.wp, workerBytes * L.T))] else [])
  let startTls := fun (tb : Nat → BitVec 64) ↦ perThread s fun i t ↦
    (offs.find? fun w ↦ !inside (tb i + w.1) w.2 (L.tls i)).map fun w ↦
      s!"{who i t}: tb = {lhb (tb i)}, the word at tb + {lhb w.1} (+{w.2}) = {lhb (tb i + w.1)} is outside (L.tls i) = {lrng (L.tls i)}"
  let curIn := fun (tb : Nat → BitVec 64) ↦ perThread s fun i t ↦
    if inside (tb i + cur) 8 (L.tls i) then none
    else some s!"{who i t}: CURRENT cell at tb + {lhb cur} = {lhb (tb i + cur)} (tb = {lhb (tb i)}) is outside (L.tls i) = {lrng (L.tls i)}"
  let ownBy := fun (own : BitVec 64 → Nat → Bool) ↦ perThread s fun i t ↦
    let bad := (regs i t).filter fun r ↦ !own r.2.1 r.2.2 && !r.1.startsWith "record"
    if bad.isEmpty then none
    else some s!"{who i t}: has bytes of the runtime's own: {", ".intercalate (bad.map fun r ↦ s!"{r.1} {lrng r.2}")}"
  let ts := ths s
  let workersJ := (List.range ts.length).filter (0 < ·)
  let ownJ : Nat → List (String × (BitVec 64 × Nat)) := fun j ↦ match ts[j]? with
    | some t => (regs j t).filter (fun r ↦ !r.1.startsWith "record" || L.record j != 0) ++
      [("entry", (L.p + BitVec.ofNat 64 poolEntry, 8)), ("exited", (L.p + BitVec.ofNat 64 poolExited, 8))]
    | none => []
  let workerApart := fun (name : String) (cell : Nat → Option (BitVec 64 × Nat)) (others : Nat → Nat → Bool) ↦
    if !up then none else
    (List.range ts.length).findSome? fun i ↦ (cell i).bind fun c ↦
      workersJ.findSome? fun j ↦ if !others i j then none else
        ((ownJ j).find? fun b ↦ !apartB c.1 c.2 b.2.1 b.2.2).map fun b ↦
          s!"{name} of thread {i} {lrng c} meets worker {j}'s {b.1} {lrng b.2}"
  let curCell := fun (tb : Nat → BitVec 64) (i : Nat) ↦ some (tb i + cur, 8)
  let curReal := fun (tb : Nat → BitVec 64) ↦ perThread s fun i t ↦
    if tb i + cur == thrPtr t + cur then none
    else some s!"{who i t}: the model's CURRENT cell {lhb (tb i + cur)} is not the real one {lhb (thrPtr t + cur)}"
  [ ("tbStart", fun _ ↦ perThread s fun i t ↦
      if thrPtr t == tb0 i then none
      else some s!"{who i t}: tb = tp = {lhb (thrPtr t)} but (L.tls i).1 = {lhb (tb0 i)}; (L.tls i) = {lrng (L.tls i)}"),
    ("tbEnd", fun _ ↦ perThread s fun i t ↦
      if thrPtr t == tbE i then none
      else some s!"{who i t}: tb = tp = {lhb (thrPtr t)} but (L.tls i).1 + (L.tls i).2 = {lhb (tbE i)}"),
    ("number", fun _ ↦ perThread s fun i t ↦
      let v := wordVal s (thrPtr t + wid) 8
      let st := up && s.started i
      if decide (i < L.T) && (if i == 0 then v == 0 else if st then v == i else v == i || v == 0) then none
      else some s!"{who i t}: WORKER_ID = {v}, started {st}, L.T = {L.T}"),
    ("stack", fun _ ↦ perThread s fun i t ↦
      let sp := (t.r "rsp").toBitVec
      if inside sp 8 (L.stack i) then none else some s!"{who i t}: rsp {lhb sp} (+8) is outside (L.stack i) = {lrng (L.stack i)}"),
    ("startTlsReal", fun _ ↦ startTls fun i ↦ (L.tp i)),
    ("startTlsStart", fun _ ↦ startTls tb0),
    ("errnoA", fun _ ↦ perThread s fun i t ↦
      if (L.tls i).1 + L.errnoOff == errno t then none
      else some s!"{who i t}: (L.tls i).1 + errnoOff = {lhb ((L.tls i).1 + L.errnoOff)} but the errno word is {lhb (errno t)} (errnoOff = -{lhx P.errnoBelow} from tb)"),
    ("errnoB", fun _ ↦ perThread s fun i t ↦
      if tbE i + L.errnoOff == errno t then none
      else some s!"{who i t}: tb + errnoOff = {lhb (tbE i + L.errnoOff)} but the errno word is {lhb (errno t)}"),
    ("mapped", fun _ ↦ perThread s fun i t ↦
      (regs i t).find? (fun r ↦ !mappedAtB s r.2.1 r.2.2) |>.map fun r ↦ s!"{who i t}: {r.1} {lrng r.2} is not mapped"),
    ("apart", fun _ ↦
      let n := allRegs.length
      (List.range n).findSome? fun a ↦ (List.range n).findSome? fun b ↦
        match allRegs[a]?, allRegs[b]? with
        | some x, some y => if a < b && !apartB x.2.1 x.2.2 y.2.1 y.2.2 then some s!"{x.1} {lrng x.2} meets {y.1} {lrng y.2}" else none
        | _, _ => none),
    ("curStart", fun _ ↦ curIn tb0),
    ("curEnd", fun _ ↦ curIn tbE),
    ("ownRaw", fun _ ↦ ownBy fun a n ↦ (notOwnedB R s a n || insideB a n (s.threadBlocks P)) && regionsApartB [(a, n)] (s.tcbRegions P)),
    ("ownP", fun _ ↦ ownBy fun a n ↦ (offOwnB R s (a, n) || insideB a n (s.threadBlocks P)) && regionsApartB [(a, n)] (s.tcbRegions P)),
    ("paStack", fun _ ↦ workerApart "stack" (fun i ↦ some (L.stack i)) fun i j ↦ i != j),
    ("paArr", fun _ ↦ workerApart "array word" (fun i ↦ if i == 0 then some (L.p + 576#64, 8) else none) fun _ _ ↦ true),
    ("paCnt", fun _ ↦ workerApart "handle count" (fun i ↦ if L.record i == 0 then none else some (L.record i, 8)) fun i j ↦ i != j),
    ("paCurStart", fun _ ↦ (curReal tb0).orElse fun _ ↦ (curIn tb0).orElse fun _ ↦ workerApart "CURRENT cell" (curCell tb0) fun i j ↦ i != j),
    ("paCurEnd", fun _ ↦ (curReal tbE).orElse fun _ ↦ (curIn tbE).orElse fun _ ↦ workerApart "CURRENT cell" (curCell tbE) fun i j ↦ i != j),
    ("stackBudget", fun _ ↦ perThread s fun i t ↦
      let sp := (t.r "rsp").toBitVec; let B := stackBudget
      if inside (sp - BitVec.ofNat 64 B) (B + 8) (L.stack i) then none
      else some s!"{who i t}: the {B} bytes below rsp {lhb sp} and its return slot are not in the usable stack (L.stack i) = {lrng (L.stack i)}"),
    ("sizes", fun _ ↦ perThread s fun i t ↦
      ((regs i t).find? fun r ↦ decide (r.2.2 = 0 ∨ 2 ^ 32 ≤ r.2.2)).map fun r ↦ s!"{who i t}: {r.1} {lrng r.2} is empty or the size of memory") ]

/-- The class of the moment of a stop. -/
def momentOf (s : Stop) : String :=
  if s.sym == some startFnLabel && s.directive == some 0 then "start"
  else if s.sym == some drainSym && s.directive == some 0 then "drain"
  else if 2 ≤ s.threads.length then "later" else "solo"

/-- **The check of one property on one class of moment**, over all stops of the class. -/
def momentVerdict' (R : Rec) (key cls : String) : Verdict × String :=
  let idx := (List.range R.stops.size).filter fun i ↦ (R.stops[i]?).any fun s ↦ cls == "*" || momentOf s == cls
  if idx.isEmpty then (.notReached [cls], "") else
  let bad := idx.filterMap fun i ↦ (R.stops[i]?).bind fun s ↦
    ((layoutFacts R recordedShape s).find? (·.1 == key)).bind fun f ↦ (f.2 ()).map fun m ↦ s!"stop {i} ({ltail (s.sym.getD "?")}, {(ths s).length} threads): {m}"
  let g := s!"{idx.length} {cls} stops, {bad.length} fail; shape prog {lhx recordedShape.prog}, statics {lhx recordedShape.statics}, errno -{lhx recordedShape.errnoBelow}"
  match bad.head? with
  | none => (.holds, g)
  | some m => (.fails m, g)

end

/-- `errno`'s place, as `__errno_location` returned it on the record. -/
def errnoObserved (R : Rec) : Verdict × String :=
  let stops := (R.stops.toList).filter fun s ↦ s.ret && (s.after.getD "").startsWith "__errno_location="
  if stops.isEmpty then (.notReached ["a return of __errno_location"], "") else
  let want := 0 - BitVec.ofNat 64 recordedShape.errnoBelow
  let bad := stops.filter fun s ↦ (s.thread.r "rax").toBitVec - thrPtr s.thread != want
  let g := s!"{stops.length} returns of __errno_location; rax - fs_base = -{lhx recordedShape.errnoBelow} on {stops.length - bad.length}"
  match bad.head? with
  | none => (.holds, g)
  | some s => (.fails s!"tid {s.tid}: rax - fs_base = {lhb ((s.thread.r "rax").toBitVec - thrPtr s.thread)}", g)

/-- The labels as a value, for the checks that read them at each stop (`labelsOnce`). -/
@[nospecialize, noinline] def momentVerdictL (L : Kraken.Labels) (R : Rec) (key cls : String) : Verdict × String :=
  @momentVerdict' L R key cls

/-- The moments of the classes above. -/
def layoutClasses : List String := ["start", "drain", "later", "solo"]

/-- One property on each class of moment. -/
def layoutPremises (key title : String) : List Premise :=
  layoutClasses.map fun cls ↦
    { name := s!"+ {title} @{cls}", stops := [], check := fun c ↦ c.onHost fun h ↦ momentVerdictL (labelsOnce h) c.rcd key cls }

/-- The premise `thmKey` of the theorem, decided by the property `key` over ALL recorded stops, of every class. -/
def layoutKey (key thmKey : String) : Premise :=
  { name := thmKey, stops := [], check := fun c ↦ c.onHost fun h ↦ momentVerdictL (labelsOnce h) c.rcd key "*" }

/-- **`ThreadsAt L S0` on the recorded processes**: the threads of each recorded moment. -/
def layoutThreadsAt : Row where
  id := "LayoutThreadsAt"
  thm := "ProverAsm.Threads.X64.ThreadsAt"
  stops := []
  premises :=
    [ .notChecked "c1:Reach" "free: S (each recorded moment is a state of the run; the + checks read them)",
      .notChecked "c1:thr" "free: i, t (each thread of the record, ranged over by the + checks)",
      .notChecked "c2:thr" "free: i, t (each thread of the record, ranged over by the + checks)" ] ++
    layoutPremises "tbStart" "ThreadsAt: t.tb = (L.tls i).1 (tb at the block's START, as written)" ++
    layoutPremises "tbEnd" "ThreadsAt: t.tb = (L.tls i).1 + (L.tls i).2 (tb at the block's END, the repair)" ++
    layoutPremises "number" "ThreadsAt: i < L.T, and WORKER_ID is the thread's number" ++
    layoutPremises "stack" "ThreadsAt: RSP and RSP + 7 in L.stack i" ++
    layoutPremises "stackBudget" "StackBudget: the startDepth (4096) bytes below RSP and its return slot in the USABLE stack [lo, tb - 0x130) (thread 0: its mapping), not the mapping"

/-- **`StartTlsIn L i tb` on the recorded processes**: each thread, with the real `tb` and with `(L.tls i).1`. -/
def layoutStartTlsIn : Row where
  id := "LayoutStartTlsIn"
  thm := "ProverAsm.Threads.Start.StartTlsIn"
  stops := []
  premises :=
    [ .notChecked "mem" "free: w (each word of startTlsWords, ranged over by the + checks)",
      .notChecked "InRange" "free: q (a byte of the word, ranged over by the + checks)" ] ++
    layoutPremises "startTlsReal" "StartTlsIn L i tb, tb the real thread pointer (t0.tb of StartSafe)" ++
    layoutPremises "startTlsStart" "StartTlsIn L i (L.tls i).1 (tb as LzRun, Stage9 and others use it)"

/-- **`OwnApart (ThreadsOwn L)` on the recorded processes**: the threads' stacks, blocks and `errno` words against the runtime's own and against each other. -/
def layoutOwnApart : Row where
  id := "LayoutOwnApart"
  thm := "ProverAsm.Threads.X64.OwnApart"
  stops := []
  premises :=
    [ .notChecked "Th" "a free predicate" ] ++
    layoutPremises "ownRaw" "OwnApart: stacks, blocks and errno words off the library's own: Stop.σ.own less the threads' blocks (Stop.threadBlocks: the program's TLS block and errno word), plus the workers' struct pthread and the libraries' static TLS (Stop.tcbRegions)" ++
    layoutPremises "ownP" "OwnApart: the same off Stop.σP.own (the named thread-locals taken out too)" ++
    layoutPremises "apart" "the threads' stacks, blocks, errno words, records, the pool and the array are pairwise apart" ++
    layoutPremises "mapped" "the stacks, blocks, errno words and records are mapped" ++
    layoutPremises "sizes" "no region of all memory: each region is non-empty and under 2^32 bytes" ++
    layoutPremises "errnoA" "errno word = (L.tls i).1 + L.errnoOff (ThreadsOwn, IdleBytes)" ++
    layoutPremises "errnoB" "errno word = tb + L.errnoOff, tb at the END (SpawnOk, LibModel's ErrnoCalls)" ++
    [ { name := "+ errno's place: rax - fs_base at each return of __errno_location is -0x108", stops := [],
        check := fun c ↦ errnoObserved c.rcd },
      { name := "+ the program's @DTPOFF offsets lie in [-0xa0, 0) (PT_TLS memsz)", stops := [],
        check := fun c ↦
          match c.rcd.image.dtpoff.find? fun l ↦ decide (l.2 < 2 ^ 64 - recordedShape.prog) with
          | none => (.holds, s!"{c.rcd.image.dtpoff.length} labels")
          | some l => (.fails s!"{l.1}: {lhx l.2}", "") } ]

/-- **`PoolApart L p sp Bo K tp box` on the recorded processes**, the premise `A` of `hapS_of`: its clauses, with `Bo j` the worker's own blocks. -/
def layoutPoolApart : Row where
  id := "LayoutPoolApart"
  thm := "ProverAsm.Threads.Pool.hapS_of"
  stops := []
  premises :=
    [ .notChecked "A.kept" "open: K i and box i (the start's kept bytes) are not recorded; their layout part is in A.stack, A.cnt and A.cur",
      layoutKey "paStack" "A.stack", layoutKey "paArr" "A.arr", layoutKey "paCnt" "A.cnt", layoutKey "paCurStart" "A.cur" ] ++
    layoutPremises "paStack" "PoolApart.stack: L.stack i off every other worker's footprint (its blocks, the entry word, exited)" ++
    layoutPremises "paArr" "PoolApart.arr: the array word off every worker's footprint" ++
    layoutPremises "paCnt" "PoolApart.cnt: the handle's count off every other worker's footprint" ++
    layoutPremises "paCurStart" "PoolApart.cur: the CURRENT cell at blockOf (L.tls i).1 off is the real one, in L.tls i, off the others" ++
    layoutPremises "paCurEnd" "PoolApart.cur: the CURRENT cell at blockOf (the block's END) off is the real one, in L.tls i, off the others" ++
    [ .notChecked "h0S" "open: thread 0's footprint off the stack: a site's obligation, not the layout",
      .notChecked "hDS" "open: drain's writes off the stack: a site's obligation, not the layout",
      .notChecked "Hz" "a free predicate",
      .notChecked "Ne" "free: i, j (ranged over by the + checks)",
      .notChecked "InRange" "free: q (a byte of the stack, ranged over by the + checks)" ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
