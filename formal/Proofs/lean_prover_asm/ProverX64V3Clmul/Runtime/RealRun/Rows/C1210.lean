module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.PoolKit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public import ProverAsm.Runtime.X64.CallRule

/-!
# C12.10 and C12.13 on a record: a pooled site's dispatch head and its join, at `prove_layer`'s site of `skip_sums`

Both theorems are for each site (`DispCode code K`). The instance here is `prove_layer`'s dispatch of `skip_sums` (`KeccakGkr.ProveLayer.skipK`, `skipD`). The other sites are the same row with their own `K`, `D` and symbol.
`execute_once`'s site (`ExecOnce.Disp.eoK`) is no instance that a run shows: it is the first dispatch of a proof, so at its head `TOPOLOGY` is not set and `HeadInv`'s `PubPre` is false; that way is `HeadInvT`'s.

**C12.10** (`Deployment.C12.Target.readyDispatchSelection D k c n Sd Sw`): `Placed code k`, `Sd + drainFrame + 8 ≤ c.S`,
`Sw + 8 ≤ c.S`, `FutexWakeSpec Sw`, and at the head `AtHeadK K k c σ lines n st`.
- **One stop** `sk_head`: directive 2557 of `prove_layer`, the first arrival.
- **Ghosts**: `c : DispCtx`: `base` = RSP - 16 at the head (`AtHeadK.rsp`), `X : DispPool` from `POOL`'s and
  `TOPOLOGY`'s words (`p`, `wp`, `T`) and the threads' `fs_base`s (`tbs`, `it` = `tbs 0 + dtpoff(IN_TASK)`, `cell` = `tbs 0 +
  dtpoff(WORKER_ID)`), `rt`, `S`, `lo` the model's; `n` = RBX at the head (`K.nS`); `σ`, `lines`: as `Pool.lean` reads them.

**C12.13** (`Deployment.C12.Target.joinedDispatchRelease`): at the wait's entry `m` (`drain`'s entry, `retOf m = k + K.back`),
`before` the memory at the head, `o` the state from which the run is asked.
- **Three stops** of one thread: `sk_head` (as above, `before`), `sk_drain` (`drain`'s entry, the first arrival after the head on the same thread: `m`; the other threads stand still between the two, as they may enter the published
  job before this thread comes to `drain`), `sk_release` (directive 2630, `D.un`, the wait's end: the memory that `post` speaks of).
- **`post`'s workers' numbers**: `WorkerIdsSet` at the head and at the release, the two ends of `post`'s
  `WorkerIdsSet T wp tbs before → WorkerIdsSet T wp tbs d`.
- **Ghosts**: `c`, `σ`, `lines` as C12.10, read again at `drain`; `S = 2048`, chosen; `J`, `μ`, `priv`, `offs`, `kn`, `out`, `expected`: the quiet window's invariant and measure, the site's table, the result's bytes: free.

`drain`'s call rule is in the key `DrainPre.eq_hMod` and `DrainPre.df`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The numbers of a site that the row reads: `DispSite`'s, and `DispCode.un`. -/
structure SiteNums where
  head : Nat
  back : Nat
  un : Nat
  fsz : Nat
  data : Nat
  itO : Nat
  vt : Label
  tramp : Label

/-- `skipK`'s and `skipD`'s (`RealRun/C1210Of.lean` has the equalities; the site's module has the walks' data, which the program does not need). -/
def skipN : SiteNums where
  head := 2557
  back := 2611
  un := 2630
  fsz := 74480
  data := 1152
  itO := 40
  vt := ".Lanon.1c3fde9392cb6b7d548c96c127253740.2"
  tramp := ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.entryLabel

def proveLayerSym : String := symOf ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code
def drainSym : String := "_RNvCsbEINLP2WzYj_8parallel5drain"

/-- The stack of a claim, chosen. -/
def skS : Nat := 2048

/-- **C12.10**, at the site of `skip_sums`. -/
def c1210 : Row where
  id := "C12.10"
  thm := "Deployment.C12.Target.readyDispatchSelection"
  work := ["C12.10"]
  stops := [{ id := "sk_head", sym := some proveLayerSym, directive := some skipN.head }]
  premises :=
    let e := "sk_head"
    let text := fun (s : Stop) ↦ s!"rsp {s.reg .rsp} rbx {s.reg .rbx} r13 {s.reg .r13} r14 {s.reg .r14}"
    let frame := fun (s : Stop) (o : Nat) ↦ s.reg .rsp - 16#64 + BitVec.ofNat 64 o
    [ RealRun.placedAt "Placed" e ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code,
      .notChecked "le" "free: the stacks of the model (c.S, Sd), chosen",
      .notChecked "le#2" "free: the stacks of the model (c.S, Sw), chosen",
      .notChecked "FutexWakeSpec" "a contract over all states",
      atHost e "AtHeadK.pc" (fun h s ↦ letI : Host := h; (placeOf ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code).any fun k ↦ pcB s (k + skipN.head)) fun _ s ↦ s!"pc {s.pc}",
      .notChecked "AtHeadK.rsp" "free: c.base, chosen so: RSP - 16",
      atHost e "AtHeadK.it" (fun h s ↦ letI : Host := h; decide (s.reg .r14 = s.tbs 0 + addrOf inTaskDtpoffLabel)) (fun _ ↦ text) "itS is R14",
      .notChecked "AtHeadK.cnt" "free: n, chosen so: RBX",
      atStop e "AtHeadK.nLt" (fun s ↦ decide ((s.reg .rbx).toNat < 2 ^ 64)) text "n = RBX",
      .notChecked "AtHeadK.inv" "open: HeadInv, in parts below (the frame, IN_TASK, WORKER_ID, the pool)",
      atStop e "AtHeadK.df" dfB text,
      atStop e "AtHeadK.regs" (fun s ↦ wordAtB s (frame s 208) 8 (s.reg .r13).toNat) text "headRegs: R13 is the frame's word at 208",
      atHost e "AtHeadK.itW" (fun h s ↦ letI : Host := h; wordAtB s (frame s skipN.itO) 8 (s.tbs 0 + addrOf inTaskDtpoffLabel).toNat) (fun _ ↦ text) "the frame's word itO",
      .notChecked "AtHeadK.zt" "a statement on the model: the site has the default test cI, the left side",
      .notChecked "AtHeadK.nt" "a statement on the model: the site has no test nt, so nothing is asked",
      atStop e "+ HeadInv: RSP is 0 modulo 16, inside the frame" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 0)) text,
      atHost e "+ HeadInv: IN_TASK and WORKER_ID are 0" (fun h s ↦ letI : Host := h; wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 && wordAtB s s.workerIdCell 8 0) fun _ ↦ text,
      poolReadyPremise "+ HeadInv: PoolReady" e ]

/-- **C12.13**, at the site of `skip_sums`. -/
def c1213 : Row where
  id := "C12.13"
  thm := "Deployment.C12.Target.joinedDispatchRelease"
  work := ["C12.13"]
  stops := [
    { id := "sk_head", sym := some proveLayerSym, directive := some skipN.head },
    { id := "sk_drain", sym := some drainSym, directive := some 0, after := some "sk_head", sameThread := true, alone := true },
    { id := "sk_release", sym := some proveLayerSym, directive := some skipN.un, after := some "sk_head", sameThread := true }]
  premises :=
    let d := "sk_drain"
    let at_ := fun (k : String) (f : (_ : Host) → Stop → Bool) ↦ atHost d k f fun _ ↦ argsText
    let pool := fun (k : String) (f : (_ : Host) → Rec → Stop → Bool) ↦ onPool k d true f fun _ _ s ↦ [(argsText s, false)]
    let w := fun (o n v : Nat) (s : Stop) ↦ wordAtB s (s.reg .rdi + BitVec.ofNat 64 o) n v
    let free := fun (why : String) (ks : List String) ↦ ks.map fun k ↦ Premise.notChecked k s!"free: {why}"
    let tasks := fun (s : Stop) ↦ wordVal s (s.reg .rdi + BitVec.ofNat 64 (poolJob + 16)) 8
    let ids := fun (k e : String) ↦ atHost e k (fun h s ↦ letI : Host := h; workerIdsSetB s) (fun h s ↦ letI : Host := h; s.workerIdsText) "T, wp, tbs: Stop.threadCount, Stop.workers, Stop.tbs (workerIdsSet_of)"
    [ at_ "not_DispatchStatics" fun h s ↦ letI : Host := h; regionsApartB [(s.tbs 0 + addrOf inTaskDtpoffLabel, 1)] (dispatchRanges s),
      RealRun.placedAt "Placed" "sk_head" ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code,
      .notChecked "lt" "a statement on the model: the site's constants",
      .notChecked "lt#2" "a statement on the model: the site's constants",
      at_ "le" fun _ s ↦ decide (2 ≤ tasks s),
      .notChecked "le#2" "free: the stacks of the model (c.S, S), chosen",
      .notChecked "FrameOk.S8" "free: c.S, chosen",
      .notChecked "FrameOk.lo" "free: c.lo, chosen so",
      atStop "sk_head" "FrameOk.top" (fun s ↦ decide ((s.reg .rsp - 16#64).toNat + skipN.fsz ≤ 2 ^ 64)) argsText "c.base = RSP - 16 at the head",
      .notChecked "FrameOk.f24" "a statement on the model: the site's constants",
      atStop "sk_head" "FrameOk.al" (fun s ↦ decide ((s.reg .rsp - 16#64).toNat % 16 = 0)) argsText "c.base = RSP - 16 at the head",
      .notChecked "it" "free: c.X.it, chosen so",
      .notChecked "DrainSpecMachine" "a contract over all states",
      poolReadyPremise "PoolReady" "sk_head",
      atStop d "DrainPre.StackOk" (fun s ↦ stackB s (skS + drainFrame)) argsText "S = 2048",
      atStop d "DrainPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) argsText,
      at_ "DrainPre.TopologyAt" fun h s ↦ letI : Host := h; topologyAtB s,
      at_ "DrainPre.NoWrap" fun _ s ↦ noWrapB (s.reg .rdi) poolBytes,
      at_ "DrainPre.WordAt" fun _ s ↦ w poolCounter 8 0 s,
      at_ "DrainPre.JobAt" fun h s ↦ letI : Host := h
        decide (wordVal s (s.reg .rdi + BitVec.ofNat 64 poolJob) 8 ≠ 0) && w poolJob 8 (s.reg .rsp - 8#64 + BitVec.ofNat 64 skipN.data).toNat s &&
          w (poolJob + 8) 8 (addrOf skipN.vt).toNat s && w (poolJob + 16) 8 (tasks s) s && vtablesAtB s [(skipN.vt, skipN.tramp)],
      at_ "DrainPre.WordAt#2" fun h s ↦ letI : Host := h; wordAtB s s.workerIdCell 8 0,
      at_ "DrainPre.lt" fun h s ↦ letI : Host := h; decide (0 < s.threadCount),
      atStop d "DrainPre.df" dfB argsText,
      at_ "reg" fun h s ↦ letI : Host := h; decide (s.reg .rdi = s.pool),
      .notChecked "cell" "free: c.X.cell, chosen so",
      .notChecked "RtAt.Inv" "free: rt.Inv, the runtime's invariant (rt is free)",
      pool "RtAt.LiveApart & RtAt.GotSlots" fun h R s ↦ letI : Host := h; rtPreB R s (skS + drainFrame),
      pool "TlsScratch" fun h R s ↦ letI : Host := h; tlsScratchB R s,
      pool "forall" fun h R s ↦ letI : Host := h
        let stk := (s.reg .rsp - BitVec.ofNat 64 (skS + drainFrame), skS + drainFrame + 8)
        offOwnB R s stk && regionsApartB [stk] (runtimeGotRanges ++ s.scratches.regions s.threadCount),
      at_ "PoolThere.two" fun h s ↦ letI : Host := h; decide (2 ≤ s.threadCount),
      at_ "PoolThere.align" fun _ s ↦ decide ((s.reg .rdi).toNat % 128 = 0),
      at_ "PoolThere.array" fun h s ↦ letI : Host := h; w poolWorkers 8 s.workers.toNat s && w poolWorkersLen 8 s.threadCount s,
      pool "PoolThere.live" fun h R s ↦ letI : Host := h; poolLiveB R s,
      pool "PoolThere.start" fun h R s ↦ letI : Host := h; startReadyB R s,
      at_ "PoolThere.made" fun h s ↦ letI : Host := h; (List.range s.threadCount).all fun i ↦ i == 0 || decide (s.tbs i ≠ 0),
      .notChecked "PoolThere.ids" "open: WorkerIdsOk, no check yet",
      ids "PoolThere.vals" d,
      .notChecked "PoolThere.far" "open: no check yet of the shared bytes against OffRt and the claim's stack",
      pool "PoolThere.apart" fun h _ s ↦ letI : Host := h; regionsApartB (poolRanges s) (dispatchRanges s ++ [panicRange]),
      pool "PoolThere.late" fun h R s ↦ letI : Host := h; lateOffB R s,
      pool "PoolThere.ro" fun h R s ↦ letI : Host := h; regionsApartB threadRoRanges (poolRanges s ++ lateRanges R s),
      .notChecked "PoolThere.vtable" "open: no check yet of the vtable's slot against the stack and the scratches",
      .notChecked "CounterRoom.le" "a statement on the model: 0 ≤ n",
      at_ "CounterRoom.lt" fun h s ↦ letI : Host := h; decide (tasks s + max s.threadCount (tasks s / 4) < 2 ^ 64),
      at_ "JoinAt.entry" fun _ s ↦ w poolEntry 8 0 s,
      at_ "JoinAt.exited" fun _ s ↦ w poolExited 8 0 s,
      at_ "JoinAt.lock" fun _ s ↦ w poolDispatchLock 4 1 s,
      at_ "JoinAt.poison" fun _ s ↦ w (poolDispatchLock + 4) 1 0 s,
      at_ "JoinAt.panicLock" fun _ s ↦ w poolPanicLock 5 0 s,
      at_ "JoinAt.payload" fun _ s ↦ w poolPanicPayload 8 0 s,
      at_ "JoinAt.mapped" fun _ s ↦ mappedAtB s (s.reg .rdi) poolBytes,
      at_ "JoinAt.nw" fun _ s ↦ noWrapB (s.reg .rdi) poolBytes,
      at_ "JoinAt.noPanic" fun h s ↦ letI : Host := h; noPanicB s,
      at_ "JoinAt.panicNw" fun h _ ↦ letI : Host := h; noWrapB (addrOf globalPanicCountLabel) 8,
      .notChecked "WFRo.noWrap" "open: needs the regions of unEnv at the stop",
      .notChecked "WFRo.mapped" "open: needs the regions of unEnv at the stop",
      .notChecked "WFRo.disjointOf" "open: needs the regions of unEnv at the stop",
      at_ "WordAt" fun h s ↦ letI : Host := h; wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 1,
      atHost d "forall#2" (fun h s ↦ letI : Host := h; wordAtB s (s.reg .rsp - 8#64 + BitVec.ofNat 64 skipN.itO) 8 (s.tbs 0 + addrOf inTaskDtpoffLabel).toNat) (fun _ ↦ argsText) "the frame's word itO",
      .notChecked "forall#3" "a statement on the model: the site has lk = false, so nothing is asked" ] ++
    free "out and expected, the result's bytes" ["forall#4"] ++
    free "J, μ, priv: the quiet window's invariant, its measure and the site's own bytes" (["shut", "opens", "same", "mapped", "woken", "others", "quiet", "last"].map ("QuietOpen." ++ ·)) ++
    free "offs, the site's table of slots" (["pool", "pne", "nw", "slotNw", "slotMap", "slotApart"].map ("Ok." ++ ·)) ++
    [ atHost d "retOf" (fun h s ↦ letI : Host := h; (placeOf ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code).any fun k ↦ wordAtB s (s.reg .rsp) 8 (Host.addrOf (k + skipN.back)).toBitVec.toNat) fun _ ↦ argsText ] ++
    free "J" ["forall#5"] ++ free "kn" ["forall#6"] ++
    (["check", "forall#7", "isInstr", "forall#8"].map fun k ↦ Premise.notChecked k "a statement on the model: of the site's code and its table") ++
    [ .notChecked "StopsOk" "a statement on the model: the claims' stops",
      .notChecked "forall#9" "a contract: the claims' safety",
      ids "+ post's WorkerIdsSet T wp tbs before (at the head)" "sk_head", ids "+ post's WorkerIdsSet T wp tbs d (at the release, D.un)" "sk_release" ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
