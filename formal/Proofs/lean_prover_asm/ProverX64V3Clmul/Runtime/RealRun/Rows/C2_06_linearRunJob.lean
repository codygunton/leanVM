module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.State
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C206Run
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure1Closure1
public import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor

/-!
# C2.06:linearRunJob

`Deployment.C2.Target.runJobClaims`: at the build's dispatch, each claim of `witness::run`'s job writes the blocks of its tasks in the column and reads only the job's bytes, and stops only where the allocator fails.

**The stops** (as lane A's `C2.06:run`): `build`, directive 118 of `prove_execution` (the build's start, `m0`), the first arrival; `job`, directive 0 of the job's closure (the claim's entry, `s`), the first arrival after `build`.

**This row is partial**: the placements are checked. `RunOk` and the premises on `e : RunEnv` need `RunEnv` read from the build's frame at `+928` (no check decodes its layout); `PoolThere`, `DrainPre`, `RtAt`, `TlsScratch` (`σ0`, `l`, `fr` from the record) and the column's looseness (`LooseF`) need the pool family for the build (lane A's `buildPreB` is not written). They stay `.todo`. The premises under the claim's own binders (`q`, `c`, `o`, `m`, `slot`, `J₀`, `I`, `m'`, `σ'`, `l'`) are `free`: the conclusion is over all of them.

The variables: the placements `k`, `kL`, `kLin` are the host's; the model's ghosts (`rt`, `σ0`, `σ`, `l`, `fr`, `S`, `S''`, `Sd`) are chosen as in `C2.06:run`; `m0`, `s` are the states at `build` and `job`:

- `rt : Runtime`: the model's ghost
- `S : ℕ`: the model's ghost
- `σ0 : RtState`: the model's ghost
- `σ : RtState`: the model's ghost
- `T : ℕ`: the model's ghost
- `pool : BitVec 64`: the model's ghost
- `wp : BitVec 64`: the model's ghost
- `cell : BitVec 64`: the model's ghost
- `sc : Scratches`: the model's ghost
- `m0 : MachineData`: the model's ghost
- `s : MachineData`: the model's ghost
- `l : ℕ → BitVec 64 × ℕ`: the model's ghost
- `fr : List (BitVec 64 × ℕ)`: the model's ghost
- `k : ℕ`: the model's ghost
- `i : ℕ`: the model's ghost
- `kL : ℕ`: the model's ghost
- `kLin : ℕ`: the model's ghost
- `S'' : ℕ`: the model's ghost
- `Sd : ℕ`: the model's ghost
- `e : RunEnv`: the model's ghost
- `q : BitVec 64`: the model's ghost
- `c : Claim`: the model's ghost
- `q : BitVec 64`: the model's ghost
- `c : Claim`: the model's ghost
- `q : BitVec 64`: the model's ghost
- `q : BitVec 64`: the model's ghost
- `o : MachineState`: the model's ghost
- `m : MachineData`: the model's ghost
- `slot : BitVec 64 → Prop`: the model's ghost
- `out : Int64`: the model's ghost
- `J₀ : MachineState → Prop`: the model's ghost
- `I : MachineState → Prop`: the model's ghost
- `m : MachineData`: the model's ghost
- `m' : MachineData`: the model's ghost
- `σ' : RtState`: the model's ghost
- `l' : ℕ → BitVec 64 × ℕ`: the model's ghost
- `q : BitVec 64`: the model's ghost

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- data:(forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).data = rspOf m0 + ofNat 64 (site3At i).env
- vtable:(forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).vtable = addrOf (site3At i).vt
- tasks:(forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks = (reg s (site3At i).tk).toNat
- small:(forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks < 2 ^ 62
- byte:c1:JobByte S σ0 T pool wp cell sc m0 l σ s q
- byte:c2:¬FrW (site3At i) (rspOf m0) q
- reads:e.J q ∨ CallGot q
- writes:c1:e.J q
- writes:c2:InRange e.col (8 * (e.slots * e.n)) q
- wr:LooseF σ0 T sc fr m0 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q
- run:Eventually (_root_.step1 exe) (fun st => FailStop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m rdi) j st.data.dmem) ∧ (∃ σ' l', DrainEnd Sd T (forEachJob runTrampoline e.data
  (addrOf runVtableLabel) e.nBlocks) 0 e.eff (LateF …
- loc:get? m'.dmem q = get? m.dmem q
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- `prove_execution`. -/
def linProveSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution"

/-- The job's closure of `witness::run`. -/
def linRunSym : String := "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"

def linBuild : String := s!"{linProveSym}@118"
def linJob : String := s!"{linRunSym}@0=<{linBuild}"

/-- The state `s` of the text: `prove_execution`'s state after the head of the dispatch, before the job is run: at directive 1892 (the test of `POOL`, two threads or more) or at 2003 (the inline call), the first arrival after the build's entry on the same thread. -/
def linTest : String := "lin_test1892"
def linTest2 : String := "lin_test2003"

/-- `HoleUnmapped s.dmem` at the state after the head, whichever of the two places the run reaches (`head_run`: "1892 or 2003"): it fails if it fails at one that the run reached, holds if it holds at one, is `not reached` if the run reached none. -/
def linHoleK (name : String) : Premise :=
  { name, stops := [linTest, linTest2], check := fun c ↦
    let ids := [linTest, linTest2]
    let rs := ids.map fun id ↦ c.at id fun s ↦ (verdictOf (fits s.dataRegions && holeB s) "a data region in the hole", "")
    match rs.find? fun r ↦ match r.1 with | .fails _ => true | _ => false with
    | some r => r
    | none =>
      let held := (ids.zip rs).filterMap fun (id, r) ↦ if r.1 == .holds then some id else none
      if held.isEmpty then (.notReached ids, "")
      else (.holds, s!"s: prove_execution's state after the head; holds at {held}; the other of {ids} is not reached") }

/-- A premise on the job's environment `e` and the state `s` after the head: the theorem `at3_head` gives `HeadEnd` and `RunOk` (with `e := env3 (rspOf m0) inp col pad nInputs nLog padLen`, read from the build's frame and registers: `At3.*`) from the entry of C2.06:run.
`only`: the entry's premises that the key needs (`toNat`: `HeadEnd.rbx` and `At3.rbx`; `forall`: `At3.colB`); none: all but the two contracts. It never counts as `holds`: the steps of the head are the theorem's. -/
def linByHead (key : String) (only : List String := []) : Premise :=
  .byTheorem key "ProverAsm.Layout.X64.Build.D3.at3_head" "the head's steps (1856 to 1892 or 2003) are the theorem's, not the record's"
    (c206Run.premises.filter fun p ↦ if only.isEmpty then not (["DrainSpecMachine", "LoneLib"].contains p.name) else only.contains p.name)

def rowC2_06_linearRunJob : Row where
  id := "C2.06:linearRunJob"
  thm := "Deployment.C2.Target.runJobClaims"
  work := ["C2.06:linearRunJob"]
  stops := [{ id := linBuild, sym := some linProveSym, directive := some 118 },
    { id := linJob, sym := some linRunSym, directive := some 0, after := some linBuild },
    { id := "pe_build", sym := some proveExecutionSym, directive := some 118 },
    { id := "pe_cut", sym := some proveExecutionSym, directive := some 1856, after := some "pe_build", sameThread := true },
    { id := linTest, sym := some linProveSym, directive := some 1892, after := some linBuild, sameThread := true },
    { id := linTest2, sym := some linProveSym, directive := some 2003, after := some linBuild, sameThread := true }]
  premises := [
      -- `Placed` [plain]: Placed code k
        -- `Placed.IsInfixAt` [plain]: IsInfixAt prog k
        -- `Placed.forall` [plain]: ∀ (j : ℕ) (h : j < length), labelFirst k j code[j]
      placedAt "Placed" linBuild ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code,
      -- `Placed#2` [plain]: Placed code kL
        -- `Placed#2.IsInfixAt` [plain]: IsInfixAt prog kL
        -- `Placed#2.forall` [plain]: ∀ (j : ℕ) (h : j < length), labelFirst kL j code[j]
      placedAt "Placed#2" linBuild ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code,
      -- `Placed#3` [plain]: Placed code kLin
        -- `Placed#3.IsInfixAt` [plain]: IsInfixAt prog kLin
        -- `Placed#3.forall` [plain]: ∀ (j : ℕ) (h : j < length), labelFirst kLin j code[j]
      placedAt "Placed#3" linBuild ProverX64V3Clmul.Keccak.WitnessXor.code,
      -- `RunOk` [plain]: RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s
        -- `RunOk.ok` [plain]: e.Ok Sd (S'' + 1328)
        -- `RunOk.inv` [plain]: e.Inv s.dmem
        -- `RunOk.cellOff` [plain]: ∀ i < 8, ¬InRange e.col (8 * (e.slots * e.n)) (cell + ofNat 64 i) ∧ ¬e.Rd (cell + ofNat 64 i)
        -- `RunOk.byte` [plain]: ∀ (q : BitVec 64), e.J q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬FrW site3 (rspOf m0) q
      linByHead "RunOk.ok", linByHead "RunOk.inv", linByHead "RunOk.cellOff", linByHead "RunOk.byte",
      -- `data` [plain]: e.data = rspOf m0 + 928#64
      linByHead "data",
      -- `slots` [plain]: e.slots = 50
      linByHead "slots",
      -- `toNat` [plain]: (reg s rbx).toNat = e.nBlocks
      linByHead "toNat" ["At3.rbx"],
      -- `forall` [plain]: ∀ (q : BitVec 64), InRange e.col (8 * (e.slots * e.n)) q → LooseF σ0 T sc fr m0 q
      linByHead "forall" ["At3.colB"],
      .notChecked "+ RunOk, data, slots, toNat, forall: rt.Inv" "free: rt.Inv, a free predicate (BuildPreAt and At3 take it)",
      -- `le` [plain]: rt.budget ≤ S''
      atStop linBuild "le" (fun _ ↦ decide (2048 ≤ runStack)) (fun _ ↦ "") s!"rt.budget = 2048, S'' = {runStack}",
      -- `DrainSpecMachine` [contract]: DrainSpecMachine rt Sd cell sc.off
      .notChecked "DrainSpecMachine" "a contract over all states",
      -- `HoleUnmapped` [plain]: HoleUnmapped s.dmem
      linHoleK "HoleUnmapped",
      -- `byte:J` [plain]: e.J q
      .notChecked "byte:J" "free: q (bound by the claim's own ∀)",
      -- `reads:ClaimOf` [plain]: ClaimOf T (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks c
        -- `reads:ClaimOf.lt` [plain]: c.start < c.stop
        -- `reads:ClaimOf.le` [plain]: c.stop ≤ (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks
        -- `reads:ClaimOf.lt#2` [plain]: c.worker < T
      .notChecked "reads:ClaimOf.lt" "free: c (bound by the claim's own ∀)",
      .notChecked "reads:ClaimOf.le" "free: c (bound by the claim's own ∀)",
      .notChecked "reads:ClaimOf.lt#2" "free: c (bound by the claim's own ∀)",
      -- `reads:Rd` [plain]: e.Rd q
      .notChecked "reads:Rd" "free: q (bound by the claim's own ∀)",
      -- `writes:ClaimOf` [plain]: ClaimOf T (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks c
        -- `writes:ClaimOf.lt` [plain]: c.start < c.stop
        -- `writes:ClaimOf.le` [plain]: c.stop ≤ (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks
        -- `writes:ClaimOf.lt#2` [plain]: c.worker < T
      .notChecked "writes:ClaimOf.lt" "free: c (bound by the claim's own ∀)",
      .notChecked "writes:ClaimOf.le" "free: c (bound by the claim's own ∀)",
      .notChecked "writes:ClaimOf.lt#2" "free: c (bound by the claim's own ∀)",
      -- `writes:blocksW` [plain]: blocksW (bufsRanges e.bufs) c q
      .notChecked "writes:blocksW" "free: q, c (bound by the claim's own ∀)",
      -- `wr:InRange` [plain]: InRange e.col (8 * (e.slots * e.n)) q
      .notChecked "wr:InRange" "free: q (bound by the claim's own ∀)",
      -- `run:DispatchAt` [contract]: DispatchAt rt Sd T sc.tbs sc.off (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) cell σ l wp o m slot (fun x =>
      --   False) out J₀ I FailStop
      -- `run:DispatchAt.pre` [plain]: DrainPre Sd T (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) cell 0 0 m
      .notChecked "run:DispatchAt.pre" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.cellEq` [plain]: cell = sc.tbs 0 + addrOf workerIdDtpoffLabel
      .notChecked "run:DispatchAt.cellEq" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.rtAt` [plain]: RtAt rt σ m.dmem
      .notChecked "run:DispatchAt.rtAt" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.tls` [plain]: TlsScratch σ T sc.tbs sc.off l m.dmem
      .notChecked "run:DispatchAt.tls" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.cells` [plain]: CellsGot T sc.tbs sc.off
      .notChecked "run:DispatchAt.cells" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.loc` [plain]: ∀ (p : BitVec 64), scratchRet m (Sd + drainFrame) p → OffRt σ T sc.tbs sc.off l p
      .notChecked "run:DispatchAt.loc" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.there` [plain]: PoolThere Sd T sc.tbs sc.off cell σ l (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) wp m
      .notChecked "run:DispatchAt.there" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.room` [plain]: CounterRoom T (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks 0
      .notChecked "run:DispatchAt.room" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.entry0` [plain]: WordAt m.dmem (reg m rdi + ofNat 64 poolEntry) 8 0
      .notChecked "run:DispatchAt.entry0" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.exited0` [plain]: WordAt m.dmem (reg m rdi + ofNat 64 poolExited) 8 0
      .notChecked "run:DispatchAt.exited0" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.opened` [plain]: ∃ μ, QuietOpen exe rt Sd T wp σ slot (fun x => False) o m J₀ μ
      .notChecked "run:DispatchAt.opened" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.quiet` [contract]: QuietWait exe (reg m rdi) slot m J₀ out I
      -- `run:DispatchAt.quiet.enter` [plain]: ∀ (st₀ st : MachineState), J₀ st₀ → st₀.pc = label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data rdi = reg m rdi →
      --   st.pc = retOf m → rspOf st.data = rspOf m + 8#64 → (∀ (g : Reg64), calleeSaved g = true → st.data.regs.get64 g = st₀.dat …
      .notChecked "run:DispatchAt.quiet.enter" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.quiet.others` [plain]: ∀ (st : MachineState) (d : DataMem), I st → OthersWait (reg m rdi) slot st.data.dmem d → I { data := let __src := st.data; {
      --   regs := __src.regs, zmms := __src.zmms, status := __src.status, df := __src.df, dmem := d }, pc := st.pc }
      .notChecked "run:DispatchAt.quiet.others" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.quiet.quiet` [plain]: ∀ (st : MachineState), I st → (st.pc = out ∧ ∃ j, Waited (reg m rdi) j st.data.dmem) ∨ step1In exe slot (fun x => False) st I
      --   ∨ AtomicAt exe [(reg m rdi + ofNat 64 poolEntry, 8), (reg m rdi + ofNat 64 poolExited, 8)] st ∧ P …
      .notChecked "run:DispatchAt.quiet.quiet" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.quiet.ends` [contract]: ∀ (st : MachineState), I st → AllLeft (reg m rdi) st.data.dmem → Eventually (_root_.step1 exe) (fun st' => st'.pc = out ∧ ∃ j,
      --   Waited (reg m rdi) j st'.data.dmem) st
      .notChecked "run:DispatchAt.quiet.ends" "a contract over all states",
      -- `run:DispatchAt.stops` [plain]: StopsOk FailStop
      .notChecked "run:DispatchAt.stops" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.slots` [plain]: ∀ (stk : ℕ → BitVec 64) (mem : DataMem), (dispOf rt Sd T sc.tbs sc.off (forEachJob runTrampoline e.data (addrOf runVtableLabel)
      --   e.nBlocks) cell σ l 0 m slot (fun x => False) FailStop stk mem).SlotsOk
      .notChecked "run:DispatchAt.slots" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:DispatchAt.pool` [plain]: ∀ (stk : ℕ → BitVec 64) (mem : DataMem), BarFix (dispOf rt Sd T sc.tbs sc.off (forEachJob runTrampoline e.data (addrOf
      --   runVtableLabel) e.nBlocks) cell σ l 0 m slot (fun x => False) FailStop stk mem)
      .notChecked "run:DispatchAt.pool" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:forall` [plain]: ∀ (q : BitVec 64), e.J q → get? m.dmem q = get? s.dmem q
      .notChecked "run:forall" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:forall#2` [plain]: ∀ (q : BitVec 64), (get? m.dmem q).isSome = (get? s.dmem q).isSome
      .notChecked "run:forall#2" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `run:forall#3` [plain]: ∀ (stk : ℕ → BitVec 64) (mem : DataMem), JobOk (dispOf rt Sd T sc.tbs sc.off (forEachJob runTrampoline e.data (addrOf runVtableLabel)
      --   e.nBlocks) cell σ l 0 m slot (fun x => False) FailStop stk mem) e.J (fun x => e.Rd) (blocksW (Runtim …
      .notChecked "run:forall#3" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `loc:DrainEnd` [plain]: DrainEnd Sd T (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) 0 e.eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m
      --   m' σ' l'
        -- `loc:DrainEnd.run` [plain]: ∃ cs, Tiles T 0 (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks).tasks cs ∧ SameOutside (runClaims e.eff cs
        --   m.dmem) m'.dmem fun q => scratch m (Sd + drainFrame) q ∨ (InRange (reg m …
        -- `loc:DrainEnd.step` [plain]: RtStep rt T sc.tbs sc.off σ l σ' l' m m'
        -- `loc:DrainEnd.heap` [plain]: JobHeap σ' T sc.tbs sc.off l' (fun x => []) m'.dmem
        -- `loc:DrainEnd.new` [plain]: NewLiveIn σ σ' T l l' []
        -- `loc:DrainEnd.hole` [plain]: HoleKept m m'
        -- `loc:DrainEnd.saved` [plain]: SavedOff (RtMem σ T l m.dmem) m m'
        -- `loc:DrainEnd.df` [plain]: m'.df = false
        -- `loc:DrainEnd.ids` [plain]: ∀ (wp : BitVec 64), WordAt m.dmem (reg m rdi + ofNat 64 poolWorkers) 8 wp.toNat → WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet
        --   T wp sc.tbs m'.dmem
      .notChecked "loc:DrainEnd.run" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      .notChecked "loc:DrainEnd.step" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      .notChecked "loc:DrainEnd.heap" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      .notChecked "loc:DrainEnd.new" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      .notChecked "loc:DrainEnd.hole" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      .notChecked "loc:DrainEnd.saved" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      .notChecked "loc:DrainEnd.df" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      .notChecked "loc:DrainEnd.ids" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `loc:forall` [plain]: ∀ (q : BitVec 64), e.J q → get? m.dmem q = get? s.dmem q
      .notChecked "loc:forall" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `loc:not_WordsHole` [plain]: ¬WordsHole Sd T σ l (LateFree σ wp T sc.tbs) m q
      .notChecked "loc:not_WordsHole" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)",
      -- `loc:not_InRange` [plain]: ¬InRange e.col (8 * (e.slots * e.n)) q
      .notChecked "loc:not_InRange" "free: o, m, slot, J₀, I, m', σ', l' (bound by the claim's own ∀)"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
