module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolItemAtRun
import ProverAsm.Heavy

/-!
# The pool, the fills of the tables and the build, in the calls that Prove makes (x86-64)

**`pool_at_run`** says of a legal call of Prove, in one statement:

- `PoolParts`, for each call with its own premises: the setups' contracts, the wait, a dispatch, the pool at the build's entry, its first setup, the placement, and the return of `RowSet::append`;
- `AtBuildStart`, for the run from Prove's entry: it comes to the build's start at 118, and from that state it makes the calls of the six fills, with their returns (`SixFills`), and takes the pool to 2656
  (`PoolThroughBuild`).

`pool_at_run_or` is the same with any further ends `E'` that the premise allows as stops of `start`; `pool_at_run` is the case with none.

It says what `item_at_run` says of the pool, written out, and at the build's start itself: the state of the run there is that start, not one that some run reaches. The fills and the build are there at the run only.

**Limit of a first call with two threads or more**, where no pool is set up at the build's start: at 2656 some pool is ready and placed. That the runtime there comes from the start by one `DispatchRt` is
not said.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall CallArgs kindOf)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort holeRt)
open Wave0.Runtime

@[expose] public section

/-- **The build's call of table `t`'s fill, at `s`, with a pool or one thread**: the arguments are those of the build `a`, the fill's precondition holds (`TableFill.Entry`), and the run from `s` returns to the build (`ret`) with the pool
dispatched and placed, `IN_TASK` clear, `TABLES` in place, and in each whole column of the fill its rows; or it stops in `Stp`. -/
def FillReturns [Host] (Stp : MachineState → Prop) (rt : Runtime) (Sf : Nat) (cell tb : BitVec 64) (off ret : Nat) (a : BuildArgs) (t : Nat) (s : MachineState) : Prop :=
  ∃ v, (v, kindOf t) ∈ tableKinds ∧ s.pc = Kraken.label! v.fill ∧ retOf s.data = Host.addrOf ret ∧
    ∃ σ T p wp sc, ∃ x : FillArgs, sc.tbs 0 = tb ∧ sc.off = off ∧ CallArgs a t x ∧
      ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kindOf t, x, s.data, none⟩ ∧ PoolPlacement σ T p wp cell sc s.data.dmem ∧
      Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧
        let m := s.data
        let m' := e.data
        let ctx := reg m .rsi
        let cols := (kindOf t).fill (x.ctx (kindOf t)) x.out
        ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
          (fun q ↦ InRegions x.regions q ∨ InRange (ctx + 96#64) 8 q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q) m.dmem lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
          ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) (kindOf t).nCommittedColumns ∧
          ∀ i (h : i < x.windows.length), x.windows[i].2 = x.height → ProverAsm.Statement.Commit.KsAt m'.dmem x.windows[i].1 (cols.getD i #[]).toList) ∨ Stp e) s

/-- **The six fills of the build that starts at 118 in the state `m`.** For each table the run comes to the build's call of its fill, or it stops.

- With a pool, or with one thread: `FillReturns`; the only stop is a refused allocation.
- With no pool and two threads or more: `FillReturns` once a fill has set the pool up; before that `ColdCall`, main's cut with the same result, in which the pool is still missing (the table
  is small) or is set up by this fill. The run can also stop inside the pool's setup. -/
def SixFills [Host] (rt : Runtime) (S Si k : Nat) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) : Prop :=
  (∀ t < 6, Eventually (step1 Host.exe) (fun s ↦
    FillReturns FailStop rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a t s ∨ FailStop s) ⟨m, Host.addrOf (k + 118)⟩) ∨
  (PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧ ∀ t < 6,
    let rt' := holeRt rt m.dmem
    let Stp := ColdEndStop rt' Si tb off ⟨m, Host.addrOf (k + 118)⟩
    Eventually (step1 Host.exe) (fun s ↦ (ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a t n s ∨
      FillReturns Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a t s) ∨ Stp s) ⟨m, Host.addrOf (k + 118)⟩)

/-- **The pool from the build's start `m` at 118 to its end at 2656.**

- With a pool, or with one thread: one `DispatchRt` from the start that frees `a.taken`, the placement, `IN_TASK` clear; or a refused allocation.
- With no pool and two threads or more: at 2656 SOME pool is ready and placed, and `IN_TASK` is clear; or a stop of the build, which can be inside the pool's setup. That the runtime comes from
  the start by one `DispatchRt` is not said. -/
def PoolThroughBuild [Host] (rt : Runtime) (k : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  (∃ T p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T p wp cell sc m.dmem ∧ PoolPlacement σ T p wp cell sc m.dmem ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m st.data ∧
      PoolPlacement σ' T p wp cell { sc with lines := lines } st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ AllocationStop st) ⟨m, Host.addrOf (k + 118)⟩) ∨
  (PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' T p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ' T p wp cell sc st.data.dmem ∧
      PoolPlacement σ' T p wp cell sc st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ BuildStop rt k tb off m st) ⟨m, Host.addrOf (k + 118)⟩)

/-- **`AtBuildStart` for any causes `Lc` of a stop in `layout_of`.** **The state `st` of a run that was at `prove_execution`'s entry `mx`**: `st` is the build's start `m` at 118. There the
build's precondition holds (`Entry`: the arguments `a` are in memory, and they are those of the execution with the memory `img` and the steps `steps`), with the pool's state; and from it the six fills and the pool to 2656; or an error
of the input before the build (`FrontErrFrom`); or a stop inside `layout_of` (`LayoutStopOf Lc`). -/
def AtBuildStartOf [Host] (Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds) {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (rt : Runtime) (S k : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData) (st : MachineState) : Prop :=
  (∃ (m : MachineData) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs), st = ⟨m, Host.addrOf (k + 118)⟩ ∧ Runs Host.exe ⟨mx, Host.addrOf k⟩ st ∧
    Handoff.Entry rt (S + 8) σ tb off x (reg mx .r8) img steps hold a m ∧ BuildDispatchAt rt (S + 8) σ tb off hold (buildCallers (reg mx .r8) hold a m) m ∧ SixFills rt (S + 8) (rt.budget + 8) k tb off a m ∧ PoolThroughBuild rt k σ tb off a m) ∨
  (∃ H σ program e ks ebl kbl, FrontErrFrom H C rt S k σ x program e ks ebl kbl x.rho mx st) ∨
  ∃ d, Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩ ∧ LayoutStopOf Lc rt S k d st

/-- **The state `st`, which a run from `prove_execution`'s entry `mx` reaches**: `st` is the build's start `m` at 118. There the
build's precondition holds (`Entry`: the arguments `a` are in memory, and they are those of the execution with the memory `img` and the steps `steps`), with the pool's state; and from it the six fills and the pool to 2656; or an error
of the input before the build (`FrontErr`); or a stop inside `layout_of` (`LayoutStopIn`). -/
def AtBuildStart [Host] {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (rt : Runtime) (S k : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData) (st : MachineState) : Prop :=
  (∃ (m : MachineData) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs), st = ⟨m, Host.addrOf (k + 118)⟩ ∧ Runs Host.exe ⟨mx, Host.addrOf k⟩ st ∧
    Handoff.Entry rt (S + 8) σ tb off x (reg mx .r8) img steps hold a m ∧ BuildDispatchAt rt (S + 8) σ tb off hold (buildCallers (reg mx .r8) hold a m) m ∧ SixFills rt (S + 8) (rt.budget + 8) k tb off a m ∧ PoolThroughBuild rt k σ tb off a m) ∨
  (∃ H σ program e ks ebl kbl, FrontErr H C rt S k σ x program e ks ebl kbl x.rho mx st) ∨
  ∃ d, Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩ ∧ LayoutStopIn rt S k d st

/-- `AtBuildStartOf` gives `AtBuildStart`. -/
theorem AtBuildStartOf.main [Host] {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {rt : Runtime} {S k : Nat} {tb : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {mx : MachineData} {st : MachineState} (h : AtBuildStartOf ProverAsm.Contract.Prove.EntryImage.LayoutCause C rt S k tb off x img steps mx st) :
    AtBuildStart C rt S k tb off x img steps mx st :=
  h.imp_right (Or.imp_left fun ⟨H, σ, program, e, ks, ebl, kbl, h⟩ ↦ ⟨H, σ, program, e, ks, ebl, kbl, h.err⟩)

end

public section

/-- **From `prove_execution`'s entry with the published run to the build's start**, with the fills and the pool after it, or to `FrontErr` or a stop of `layout_of` with a cause in `Lc`. `hr`: the run from Prove's entry came there. -/
theorem pool_of_entry [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hv : ProverAsm.Statement.ValidInput x)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    {st : MachineState} (h : AtPublishedEntry Block b tb cell off (callMem tb M t) x st) (hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStartOf Lc C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) st := by
  have pl {σ : RtState} {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} {d : DataMem} (h : PoolPlacementAt σ T p wp cell sc d) : PoolPlacement σ T p wp cell sc d := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have warm {Stp : MachineState → Prop} {rt : Runtime} {Sf ret t : Nat} {cell : BitVec 64} {a : BuildArgs} {s : MachineState} (h : WarmCall Stp rt Sf cell tb off ret a t s) :
      FillReturns Stp rt Sf cell tb off ret a t s := by
    obtain ⟨v, a1, a2, a3, σ, T, p, wp, sc, y, a4, a5, a6, a9, a7, a8⟩ := h
    exact ⟨v, a1, a2, a3, σ, T, p, wp, sc, y, a4, a5, a6, a9, ⟨a7.scratch, a7.starts, a7.tables, a7.buffers⟩,
      a8.mono fun _ h ↦ h.imp_left fun ⟨b1, b2, σ', l, b3, b4, b5⟩ ↦ ⟨b1, b2, σ', l, b3, ⟨b4.scratch, b4.starts, b4.tables, b4.buffers⟩, b5⟩⟩
  obtain ⟨σ, program, bl, m, m1, y, es, P, C, A, -, hser, hP, hC, e1, e2⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
  obtain rfl := I.cellEq
  -- from `prove_execution`'s entry, where this run is, to 118
  obtain ⟨σ1, ebl, kbl, cold, T, pool, wp, sc, h⟩ := poolItem_from_causes hLc (runCode hl hm hcd) L E B hv hex hparts A hser hP hC hr e1 e2
  refine h.mono fun s hs ↦ ⟨mx, C, hr, ?_⟩
  cases hs with
  | front h => exact .inr (.inl ⟨_, _, _, _, _, _, _, h⟩)
  | layout d h _ hs => exact .inr (.inr ⟨d, h, hs⟩)
  | build d m1 σ' a r _ en q =>
    obtain ⟨q1, q2, q3⟩ := q
    refine .inl ⟨m1, σ', _, a, q2.state, q2.state ▸ r.runs, en, q1, ?_, ?_⟩
    · exact q3.imp (fun h t ht ↦ (h t ht).mono fun _ h ↦ h.imp_left warm) fun ⟨h1, n, h2, h3, h⟩ ↦ ⟨h1, n, h2, h3, fun t ht ↦ (h t ht).mono fun _ h ↦ h.imp_left (·.imp_right warm)⟩
    · refine q2.progress.imp (fun ⟨T, p, wp, sc, c1, c2, c3, c4, c5⟩ ↦ ⟨T, p, wp, sc, c1, c2, c3.1.2.2.2.2.1, pl c4, c5.mono fun _ h ↦
        h.imp_left fun ⟨d1, σ', l, d2, d3, d4⟩ ↦ ⟨d1, σ', l, d2, pl d3, d4⟩⟩) fun ⟨c1, c2, c3⟩ ↦ ⟨c1, c2, c3.mono fun _ h ↦
        h.imp_left fun ⟨d1, σ', T, p, wp, sc, d2, d3, d4, d5, d6⟩ ↦ ⟨d1, σ', T, p, wp, sc, d2, d3, d4, pl d5, d6⟩⟩

/-- **`pool_at_run` for any causes `Lc` of a stop in `layout_of`, where `start` may also stop in `E'`**, before `cpu::prove`'s entry. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem pool_at_run_causes_or [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStartOf Lc C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨ (E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
        ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
          (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ⟨b.m0, Host.addrOf b.k⟩ := by
  refine ⟨fun _ h1 h2 ↦ poolParts_of_library hl B h1 h2, (prove_to_published_entry_ends (E := E') (Block := Block) (C₀ := C₀) (S := S) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) .wide
    hl hm hp hcd L hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex).bind fun st ⟨h, hr⟩ ↦ ?_⟩
  replace hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st := hr.mono fun _ h ↦ h.elim
  rcases h with h | ⟨h, he⟩ | ⟨σ, _, _, m, _, _, hi, h⟩
  rotate_left
  · exact .done _ (.inr (h.imp_right (Or.imp_right fun h ↦ .inl ⟨h, he⟩)))
  · exact .done _ (.inr (.inr (h.imp_right fun h ↦ .inr ⟨σ, m, hi.called, h⟩)))
  · exact (pool_of_entry hLc hl hm hcd L E B I hv hex Rp hparts h hr).mono fun _ h ↦ .inl h

/-- **`pool_at_run`, where `start` may also stop in `E'`**, before `cpu::prove`'s entry. `hstart` is asked at each state that `AtStart` allows for this call. -/
theorem pool_at_run_or [Host] {E' : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start` at the call that Prove makes, with its stops: a failed allocation, or `E`.
    (hstart : StartEnds (fun st ↦ AllocAbort st ∨ E' st) shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨ (E' st ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨h0, h⟩ := pool_at_run_causes_or (E' := E') (Block := Block) (C₀ := C₀) ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts
  exact ⟨h0, h.mono fun _ ↦ Or.imp (fun ⟨mx, C, r, h⟩ ↦ ⟨mx, C, r, h.main⟩) (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨σ, m, _, h⟩ ↦ ⟨σ, m, h⟩)))⟩

/-- **`pool_at_run` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem pool_at_run_causes [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStartOf Lc C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨
        ∃ σ m, Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ ∧
          (SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨h0, h⟩ := pool_at_run_causes_or (E' := fun _ ↦ False) (Block := Block) (C₀ := C₀) hLc hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts
  exact ⟨h0, h.mono fun _ h ↦ h.imp_right (Or.imp_right (Or.imp_right fun h ↦ h.resolve_left fun h ↦ h.1.elim))⟩

/-- **The pool in a legal call of Prove**, the first of a process or a later one: the parts that hold for each call (`PoolParts`), at each stack `S'` from the library's budget to a worker's; and the run from
Prove's entry comes to a state `st` which is the build's start, and which a run from the entry reaches through `prove_execution`'s entry `mx` (`AtBuildStart`), or an end before it: Prove has returned (`ReturnK`: an error of the input), or the
run stopped in `start`, or inside `execute_once`. Each end speaks of `st`. -/
theorem pool_at_run [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
    {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
    {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecAlloc shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧
      Eventually (step1 Host.exe) (fun st ↦
        (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx st) ∨
        ReturnK C₀ b tb x st ∨ AllocAbort st ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨h1', h⟩ := pool_at_run_or (E' := fun _ ↦ False) (Block := Block) (C₀ := C₀) hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ (fun m _ hm ↦ hstart _ _ _ _ _ m hm) hex Rp hparts
  exact ⟨h1', h.mono fun _ h ↦ h.imp_right (Or.imp_right (Or.imp_right fun h ↦ h.resolve_left fun h ↦ h.1.elim))⟩
end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_of_entry
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_causes_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_or
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_causes
