module

public import ProverAsm.Contract.Prove.ProgressAt118
public import ProverAsm.Contract.Prove.FillCalls
import ProverAsm.Heavy

/-!
# The build's calls of the tables' fills, and its effect on the pool, in the actual run of `prove_execution`

`P05TableFillAtBuild` and `P05BuildProgressAtBuild` speak of the states that the run reaches from the build's start at 118. They ask for no fact of a fill's entry or of the build's
steps: the run gives these.

- `FillCallsRun`: from the start `m` the run reaches the call of each table's fill, where the fill's precondition holds, and it returns from there, or it is at a stop;
- `fillCalls_run`, `p05_tableFillAtBuild`, `p05_buildProgressAtBuild`: for each state at 118 with the facts of the build's start;
- **`fills_at_execution`**: `prove_execution` in a call of Prove, from its entry to such a state at 118, or to `FrontErr`, or to a stop of `layout_of`.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall)
open ProverAsm.Model.End (HeapBlock)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **The build's calls of the fills from the start `m` at 118**, for each of the six tables. With a pool that is there, or with one thread: the run reaches the call with a pool, or a
failed allocation. With no pool and two threads or more: it reaches the call with no pool or with the pool that it set up before, or a stop of this run. -/
def FillCallsRun [Host] (rt : Runtime) (S Si k : Nat) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) : Prop :=
  (∀ t < 6, Eventually (step1 Host.exe) (fun s ↦
    WarmCall FailStop rt (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s ∨ FailStop s) ⟨m, Host.addrOf (k + 118)⟩) ∨
  (PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧ ∀ t < 6,
    let rt' := ProverX64V3Clmul.Runtime.holeRt rt m.dmem
    let Stp := ColdEndStop rt' Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩
    Eventually (step1 Host.exe) (fun s ↦ (ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s ∨
      WarmCall Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s) ∨ Stp s) ⟨m, Host.addrOf (k + 118)⟩)

/-- **The return of a table's fill, at the build's calls**: from each start of the build at 118. -/
def P05TableFillAtBuild [Host] (rt : Runtime) (S Sr Sd S2 Sm Si k : Nat) (tb : BitVec 64) (tlsOff : Nat) : Prop :=
  RunCode k → ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff →
  ∀ (σ : RtState) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step) (hold : List (BitVec 64 × Nat)) (a : BuildArgs)
    (m : MachineData), Entry rt S σ tb tlsOff x pi img steps hold a m → ProgramPowersAt σ m.dmem → BuildRest S σ tb tlsOff a m → FillCallsRun rt S Si k tb tlsOff a m

/-- **What the build does to the pool, from each start of the build at 118**. -/
def P05BuildProgressAtBuild [Host] (rt : Runtime) (S Sr Sd S2 Sm Si k : Nat) (tb : BitVec 64) (tlsOff : Nat) : Prop :=
  RunCode k → ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff →
  ∀ (σ : RtState) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step) (hold : List (BitVec 64 × Nat)) (a : BuildArgs)
    (m : MachineData), Entry rt S σ tb tlsOff x pi img steps hold a m → ProgramPowersAt σ m.dmem → BuildRest S σ tb tlsOff a m → ProgressRun rt S k σ tb tlsOff a m

/-- **The build's start at 118 with its effect on the pool and its calls of the fills**: `st` is that state. -/
structure FillStart [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (st : MachineState) : Prop where
  start : ProgressStart rt S k σ tb tlsOff x pi img steps hold a m st
  fills : FillCallsRun rt S Si k tb tlsOff a m

end

public section

variable [Host]

/-- **The build's calls of the fills**, for every state of the pool and every count of threads at 118. -/
theorem fillCalls_run {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) : FillCallsRun rt S Si k tb tlsOff a m := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have h8 : 8 ≤ S := by have := B.si; omega
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · have W := F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image
    by_cases h2 : 2 ≤ T
    · exact .inr ⟨hc.once, T, h2, ht, fun t h6 ↦ coldCx_fillCalls W F.args.lanesHeld F.spanBound F.link (R.window.image_reads F hc.once ht h2) F.imageOffFrame hc hT
        F.dispatcher B hcb hka K.fills hcs h6⟩
    · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
      obtain rfl : T = 1 := by omega
      exact .inl fun t h6 ↦ (W.one F.link).fillCalls F.args.lanesHeld F.spanBound B hcb hka K.fills hcs h6
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    have W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m := F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image
    exact .inl fun t h6 ↦ W.fillCalls F.args.lanesHeld F.spanBound B hcb hka K.fills hcs h6

section
variable {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {tb : BitVec 64} {tlsOff : Nat}

/-- `P05TableFillAtBuild` holds. -/
theorem p05_tableFillAtBuild : P05TableFillAtBuild rt S Sr Sd S2 Sm Si k tb tlsOff :=
  fun K B _ _ _ _ _ _ _ _ _ F hpow R ↦ fillCalls_run K F B.toDf hpow R

/-- `P05BuildProgressAtBuild` holds. -/
theorem p05_buildProgressAtBuild : P05BuildProgressAtBuild rt S Sr Sd S2 Sm Si k tb tlsOff :=
  fun K B _ _ _ _ _ _ _ _ _ F hpow R ↦ progress_run K F B.toDf hpow R

end

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`fills_at_execution` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem fills_at_execution_causes [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ FillStart b.rt (execStack b + 8) (b.rt.budget + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hr⟩ := progress_at_execution_causes_on hLc K L E B hv hX A h hb
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have h1 := B.build
  have hS : execStack b = b.S - 3968 := rfl
  have hB := ColdLibsDf.of_contracts (S := execStack b + 8) B.contracts B.df (by omega) B.worker
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hr.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    exact .build d m1 σ' a runs at_ entry { start := cut, fills := fillCalls_run K entry hB cut.powers cut.rest }
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`prove_execution` in a call of Prove, from its entry to the build's start at 118 with the pool's part of the run from there to 2656 and its calls of the fills** (`FillStart`), or to
`FrontErr`, or to a stop of `layout_of`. `e` and `ks` are what `execute_with` returned, a run with the memory `img` and the steps `steps`. -/
theorem fills_at_execution_on [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ FillStart b.rt (execStack b + 8) (b.rt.budget + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st :=
  let ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, h⟩ := fills_at_execution_causes ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B hv hX A h hb
  ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, h.mono fun _ ↦ FromEntryOf.main⟩

/-- **`fills_at_execution_on` for the C entry's program** (`shimRepr`). -/
theorem fills_at_execution (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ FillStart b.rt (execStack b + 8) (b.rt.budget + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st :=
  fills_at_execution_on K L E B hv hX A h hb

end

#guard_axioms fillCalls_run
#guard_axioms p05_tableFillAtBuild
#guard_axioms p05_buildProgressAtBuild
#guard_axioms fills_at_execution
#guard_axioms fills_at_execution_causes

end ProverAsm.Contract.Prove.Handoff
