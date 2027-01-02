module

public import ProverAsm.Contract.Prove.PacketsAt118
import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.LateBuild
import ProverAsm.Heavy

/-!
# The pool over the build (118 to 2656) in the actual run of `prove_execution`

`PacketCuts` says what the build leaves for the commitment. Here is what it does to the pool: from the start `m` at 118 to 2656 the run is one `DispatchRt` with the blocks that the
build frees, the pool's placement is kept, and `IN_TASK` is clear. It says nothing of the witness.

- `ProgressCut`: these three clauses at 2656, or a failed allocation; `PoolCut`: for a run that sets the pool up, the pool that is there at 2656, or a stop;
- `progress_run`: for each state at 118 with the facts of the build's start;
- **`progress_at_execution`**: `prove_execution` in a call of Prove, from its entry to such a state at 118, or to `FrontErr`, or to a stop of `layout_of`.

The premises are those of `prove_execution_packets`.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **The pool after the build** from the start `m` with the pool at `pool`: at 2656 the runtime after one `DispatchRt` with the blocks `a.taken` freed, the pool's placement with the
scratches' new lines, and `IN_TASK` clear; or a failed allocation. -/
def ProgressCut [Host] (rt : Runtime) (k : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' lines, DispatchRt rt σ σ' pool wp cell T sc a.taken lines m st.data ∧
    PoolPlacementAt σ' T pool wp cell { sc with lines := lines } st.data.dmem ∧
    ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ AllocationStop st

/-- **The pool after a build that sets it up**: at 2656 a pool that is ready, with its placement, and `IN_TASK` clear; or a stop of the build. -/
def PoolCutOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (k : Nat) (tb : BitVec 64) (tlsOff : Nat) (m : MachineData) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ PoolReady σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc st.data.dmem ∧
    PoolPlacementAt σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc st.data.dmem ∧
    ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ BuildStopOf Ep rt k tb tlsOff m st

/-- **`PoolCutOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev PoolCut [Host] (rt : Runtime) (k : Nat) (tb : BitVec 64) (tlsOff : Nat) (m : MachineData) (st : MachineState) : Prop :=
  PoolCutOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt k tb tlsOff m st

/-- **The pool's part of the build's run from the start `m`**: with a pool that is there, or with one thread, `ProgressCut` for that pool, whose start has `BuildPreHeld` and the
placement; with no pool and two threads or more, `PoolCut`. -/
def ProgressRunOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) : Prop :=
  (∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ BuildPreHeld rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m ∧
    PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    Eventually (step1 Host.exe) (ProgressCut rt k σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m) ⟨m, Host.addrOf (k + 118)⟩) ∨
  (PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧ Eventually (step1 Host.exe) (PoolCutOf Ep rt k tb tlsOff m) ⟨m, Host.addrOf (k + 118)⟩)

/-- **`ProgressRunOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ProgressRun [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) : Prop :=
  ProgressRunOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S k σ tb tlsOff a m

/-- **The build's start `m` at 118 with the pool's part of its run**: `st` is that state. -/
structure ProgressStart [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (st : MachineState) : Prop where
  state : st = ⟨m, Host.addrOf (k + 118)⟩
  entry : Entry rt S σ tb tlsOff x pi img steps hold a m
  rest : BuildRest S σ tb tlsOff a m
  powers : ProgramPowersAt σ m.dmem
  progress : ProgressRun rt S k σ tb tlsOff a m

end

public section

variable [Host]

/-- The run from a start with a pool, or with one thread. -/
private theorem progress_warm {Ep : MachineState → Prop} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m) : ProgressRunOf Ep rt S k σ tb tlsOff a m := by
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  have htb := W.tbs
  have hp := W.placed
  refine .inl ⟨T, pool, wp, sc, htb, W.offEq, ⟨W.buildPre, F.args.lanesHeld⟩, ⟨hp.scratch, hp.starts, hp.tables, hp.buffers⟩, ?_⟩
  refine (W.build (S2 := S2) (Sm := Sm) F.args.lanesHeld F.spanBound hcb.main hcb.gPowers hcb.padTail hka hcs hcb.run hcb.lanes
    hcb.counters hcb.memory K.fills B.pad B.malloc B.calloc B.realloc B.aligned B.free B.memset B.tls B.plt B.drain B.budget
    B.claim B.copyM B.linear (htb.symm ▸ B.lone) B.memcpy B.memcpyM B.mem B.fillB B.fillS B.fillD B.fillL).bind fun cut hx ↦ ?_
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inr ⟨hx.failure.1, hx.2.2, hx.failure.2⟩)
  refine hx.bind fun joined hx ↦ ?_
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inr ⟨hx.failure.1, hx.2.2, hx.failure.2⟩)
  refine hx.bind fun mid hx ↦ ?_
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inr ⟨hx.failure.1, hx.2.2, hx.failure.2⟩)
  refine hx.mono fun stop ⟨hpc, hE, _⟩ ↦ .inl ⟨hpc, ?_⟩
  obtain ⟨σ', lines, _, -, -, -, -, -, hD, -, hit, -, hs, -⟩ := BuildPostRtTabs.toEnd hE.1
  have h := ProverAsm.Layout.X64.Build.Back.placed_of_build W.buildPre hp hD hs
  exact ⟨σ', lines, hD, ⟨h.scratch, h.starts, h.tables, h.buffers⟩, hit⟩

/-- **The pool over the build's run**, for every state of the pool and every count of threads at 118. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem progress_run_ends {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) : ProgressRunOf Ep rt S k σ tb tlsOff a m := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have h8 : 8 ≤ S := by have := B.si; omega
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · by_cases h2 : 2 ≤ T
    · refine .inr ⟨hc.once, ⟨T, h2, ht⟩, (packets_run_ends hE K F B hpow R).bind fun cut hx ↦ ?_⟩
      rcases hx with hx | ⟨-, _, -, hx⟩
      · exact .done _ (.inr hx)
      refine hx.bind fun joined hx ↦ ?_
      rcases hx with hx | ⟨-, -, hx⟩
      · exact .done _ (.inr hx)
      refine hx.mono fun stop hx ↦ ?_
      rcases hx with hx | ⟨hpc, hE⟩
      · exact .inr hx
      obtain ⟨σb, T, pool, wp, sc, _, _, -, -, -, -, P, -⟩ := hE
      obtain ⟨-, -, -, -, h1, h2, -, h3, -, h4, -, h5, -⟩ := P
      exact .inl ⟨hpc, σb, T, pool, wp, sc, h1, h2, h3, h4, h5⟩
    · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
      obtain rfl : T = 1 := by omega
      exact progress_warm K F B ((F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image).one F.link)
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact progress_warm K F B (F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image)

/-- **The pool over the build's run**, for every state of the pool and every count of threads at 118. -/
theorem progress_run {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) : ProgressRun rt S k σ tb tlsOff a m :=
  progress_run_ends (fun _ _ ↦ (B.df.hole _).from) K F B hpow R

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`progress_at_execution` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem progress_at_execution_causes_on [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hr⟩ := packets_at_execution_causes_on hLc K L E B hv hX A h hb
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have h1 := B.build
  have hS : execStack b = b.S - 3968 := rfl
  have hB := ColdLibsDf.of_contracts (S := execStack b + 8) B.contracts B.df (by omega) B.worker
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hr.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    exact .build d m1 σ' a runs at_ entry
      { state := cut.state, entry := entry, rest := cut.rest, powers := cut.powers, progress := progress_run K entry hB cut.powers cut.rest }
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`progress_at_execution_causes_on` for the C entry's program** (`shimRepr`). -/
theorem progress_at_execution_causes {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st :=
  progress_at_execution_causes_on hLc K L E B hv hX A h hb

/-- **`prove_execution` in a call of Prove, from its entry to the build's start at 118 with the pool's part of the run from there to 2656** (`ProgressStart`), or to `FrontErr`, or to a
stop of `layout_of`. `e` and `ks` are what `execute_with` returned, a run with the memory `img` and the steps `steps`. -/
theorem progress_at_execution_on [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st :=
  let ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, h⟩ := progress_at_execution_causes_on ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B hv hX A h hb
  ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, h.mono fun _ ↦ FromEntryOf.main⟩

/-- **`progress_at_execution_on` for the C entry's program** (`shimRepr`). -/
theorem progress_at_execution (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ ProgressStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st :=
  progress_at_execution_on K L E B hv hX A h hb

end

#guard_axioms progress_run
#guard_axioms progress_at_execution
#guard_axioms progress_at_execution_causes

end ProverAsm.Contract.Prove.Handoff
