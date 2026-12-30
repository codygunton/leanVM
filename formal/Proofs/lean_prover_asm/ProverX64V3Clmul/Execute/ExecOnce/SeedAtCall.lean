module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedClosed
public import ProverX64V3Clmul.Execute.ExecOnce.ExecAtCpu
public import ProverAsm.Contract.Prove.PublishCut
public import ProverAsm.Contract.Prove.PublishCaller
public import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
import ProverX64V3Clmul.Shim.StartLen
import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Heavy

/-!
# From `leanvm_prover_prove`'s entry to the interpreter's call in `execute_once` (x86-64)

- `OnceAt`: a state at `execute_once`'s entry with its precondition, in the run of `cpu::prove`;
- `FirstOnce`: the run from Prove's entry `b` reached `cpu::prove`'s call at `m0`, and from there the call of `execute_once` at `m`, the first with that precondition;
- **`prove_to_once`**: a legal call of Prove reaches `FirstOnce`, or an end before `cpu::prove`'s call (`FinalK`). The run cannot go past the call: `cpu::prove`'s contract would
  leave `2 ^ 64` lanes in a `Vec`;
- `SeedFacts`: four facts of `execute_once`'s call that `seed_closed` takes and `ExecuteOncePre` does not say;
- **`prove_to_seed`**: from there to the interpreter's call, with `seed_closed`'s conclusion (`AtSeed`). `SeedFacts` is a premise, asked only at `FirstOnce`.

The premises are of Prove's entry: the clauses of `LegalCall`, `ProveLibrary` and `ProveLink` that the run uses, the placed code and the contract of `start`. From the statement's executor
`prove_to_seed` takes only that it halts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock EntryTypes elemsBlocks fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (planNew)
open ProverAsm.Model.Orch (Callees Blocks)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Statement.TranscriptTier (VecHdrAt)
open ProverX64V3Clmul.DispKit (Runs RunsBy ColdStopIn eventually_runsBy setupStops_tied)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop joinStop_ok)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)

@[expose] public section

/-- **At a call of `execute_once` on `program`**, with `So` bytes of stack, in the run of `cpu::prove` from `m0` with `S` bytes: its precondition holds. -/
def OnceAt [Host] (rt : Runtime) (tb : BitVec 64) (off S So : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (σ0 : RtState) (H0 : BitVec 64 → Prop)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! executeOnceLabel ∧ ∃ σ H bl seg,
    ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine S m0 q ∨ HeldMem σ0 H0 q) σ0 m0 shimRepr rt So σ H x program bl seg st.data

/-- **The first call of `execute_once`** in the run from Prove's entry `b`:

- `made`, `shared`, `runs`: `start` made `program`, and the run reached `cpu::prove`'s call at `m0`, with the shared memory there;
- `start`, `loaded`, `built`: that call's start, the executor's image there, and `isa::g_pow`'s `TABLES` built;
- `pre`: `execute_once`'s precondition at `m`; `first`: no state between has it. -/
structure FirstOnce [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off So : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (H : BitVec 64 → Prop) (bl : List HeapBlock) (seg : Bool)
    (m : MachineData) : Prop where
  made : ProverX64V3Clmul.Shim.StartProgram x program
  shared : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (Hm m0.dmem) b.S σ0 program bl0 m0
  runs : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨m0, Kraken.label! cpuProveLabel⟩
  start : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0
  loaded : ExecLoaded (fun q ↦ callMine b.S m0 q ∨ HeldMem σ0 (Hm m0.dmem) q) σ0 m0 tb off
  built : ProverAsm.Runtime.WordAt m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0
  pre : ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun q ↦ callMine b.S m0 q ∨ HeldMem σ0 (Hm m0.dmem) q) σ0 m0 shimRepr b.rt So σ H x program bl seg m
  first : RunsBy Host.exe (OnceAt b.rt tb off b.S So x program σ0 (Hm m0.dmem) m0) ⟨m0, Kraken.label! cpuProveLabel⟩ ⟨m, Kraken.label! executeOnceLabel⟩

/-- **Four facts of a call of `execute_once`** at `m` that its precondition does not say, for the pool `P`: `live`, the witness's own blocks are live and hold no shared byte;
`lanes`, the lanes' `Vec` has no buffer; `built`, `isa::g_pow`'s `TABLES` are built; `pool`, memory shows the pool `P`. -/
structure SeedFacts [Kraken.Labels] (tb : BitVec 64) (off : Nat) (program : ProverAsm.Model.Shim.Program) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData) (P : PoolSt) :
    Prop where
  live : ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length, b ∈ σ.live ∧ ¬ Meets H b
  lanes : VecHdrAt m.dmem (reg m .r9) ⟨0, 8⟩ 0
  built : ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0
  pool : P.At σ tb (tb + addrOf workerIdDtpoffLabel) off m.dmem

/-- **The interpreter's call in the first call of `execute_once`**: `FirstOnce` at `m`, the pool `P` that memory shows there, and `seed_closed`'s conclusion at `st`. -/
def AtSeed [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S k ks ke : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (st : MachineState) : Prop :=
  ∃ (program : ProverAsm.Model.Shim.Program) (bl0 : List HeapBlock) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (H : BitVec 64 → Prop) (bl : List HeapBlock) (seg : Bool)
    (m : MachineData) (P : PoolSt), FirstOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 σ H bl seg m ∧ SeedFacts tb off program σ H m P ∧
    ∃ (T : Nat) (r : RtState) (t : Option Hints.GPowHdr),
      (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ ProverAsm.Statement.TranscriptTier.InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
      EndAt b.rt (callOf b.rt (S + segRunFrame) σ program m) (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
        x.prog (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1)
        (DispatchWr σ tb P m.dmem T)
        (CallShare tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 (EntryWr tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0 m.dmem σ H m (· ∈ onceBuf m)) S T r t st.data)
        S T k ke ks seg r t st

end

public section

/-- A `Vec` of lanes in memory has fewer than `2 ^ 64`. -/
private theorem lanes_lt {Block : Type} {d : DataMem} {a : BitVec 64} {ks : Blocks} {bl : List HeapBlock} (h : (runRepr Block).vecAt d a ks bl) : ks.lanes.length < 2 ^ 64 := by
  obtain ⟨-, -, ⟨h1, -⟩, -⟩ := h
  have h2 : fieldOf d a 2 < 256 ^ 8 := ProverAsm.Runtime.wordOf_lt_pow _ _ 8
  omega

/-- Lanes of each number. -/
private theorem lanes_long (n : Nat) : ∃ ks : Blocks, n ≤ ks.lanes.length :=
  ⟨⟨List.replicate n (Vector.replicate 25 0)⟩, Nat.le_of_eq List.length_replicate.symm⟩

/-- A run with no row and no cell. -/
private theorem run_empty (Block : Type) : ∃ e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block),
    e.mem.len.log2 ≤ 32 ∧ ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30 :=
  ⟨⟨({ cells := fun _ ↦ ProverAsm.Model.Execute.Cell.unwritten, pages := 0, len := 0 } : ProverAsm.Model.Execute.Memory), 0, 0, [],
    (⟨⟨#[], #[], #[], #[], #[], #[]⟩, #[], 0⟩ : RunTrace)⟩, by show Nat.log2 0 ≤ 32; decide, fun n hn ↦ by
      have h0 : n ∈ [0, 0, 0, 0, 0, 0] := hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h0
      omega⟩

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw S So Sc kp kw kd kf kh k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`leanvm_prover_prove` from its entry to the first call of `execute_once`**, with its precondition, or to an end before `cpu::prove`'s call. -/
theorem prove_to_once
    -- The placed code: Prove, `cpu::prove`, `execute_with`, `prove_execution`, and the drop of the program.
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hcw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code kd) (hx : ExtraPlaced)
    (hdrop : ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr b.rt b.S)
    -- The linked file, and the executor's read-only objects at the entry.
    (hpath : addrOf hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hSb : b.rt.budget + 3968 ≤ b.S) (hSo : So + 1696 ≤ b.S)
    -- The state at the call, with the input (`LegalCall`). `hMx`: the memory of an earlier call.
    (he : ProverX64V3Clmul.Shim.EntryHyp b x R) (himg : CallImage proveImageAll b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hh : HoleUnmapped b.m0.dmem) (hr : ReadyCall b.σ₀ tb (tb + addrOf workerIdDtpoffLabel) off M t b.m0.dmem) (hsafe : MemSafe proveImageAll b.σ₀ M)
    (hmap : ∀ p, M p → (b.m0.dmem.get? p).isSome) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hkeys : ∀ p, M p → ¬ InRange (ProverX64V3Clmul.Shim.StartK.keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + ProverX64V3Clmul.Shim.frameSize + 8))
    (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ program bl0 σ0 m0 σ H bl seg m, st = ⟨m, Kraken.label! executeOnceLabel⟩ ∧
      FirstOnce b tb off So (fun d ↦ sharedMem tb (withTables M d) t) x program bl0 σ0 m0 σ H bl seg m) ∨ FinalK C₀ b tb x st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have hlib := contracts_up hRC.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up hRC.1 (show b.rt.budget ≤ b.S by omega)
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (prove_to_cpu_prove_kept (C := C₀) he (ObjectsAt.extra hxo) himg hh hr hsafe hmap rfl hR hcall hp hstart hpath
    hkeys hRm hstk hlib'.2.2.2.2.2.2.2.2.1 hdrop)).bind fun st ⟨h, hr'⟩ ↦ ?_
  rcases h with ⟨hpc, σ0, program, bl0, a1, a2, a3, a4, a5, a6, a7, a8⟩ | h
  swap
  · exact .done _ (.inr h)
  obtain ⟨m0, pc⟩ := st
  obtain rfl : pc = Kraken.label! cpuProveLabel := hpc
  have hs : PublishStart b.rt tb off b.S x program bl0 x.rho σ0 (sharedMem tb (withTables M m0.dmem) t) m0 := publish_start a2 a3 a7 hρ hpath
  have hld := ExecLoaded.at_call_of hxo hr.table hMx a8 a3 hlk hx
  obtain ⟨e, he1, he2⟩ := run_empty Block
  obtain ⟨ks, hks⟩ := lanes_long (2 ^ 64)
  -- the run stops at the call itself, so the contract of `execute_once` is not used
  have hone : ExecuteOnceSharedIn (OnceAt b.rt tb off b.S So x program σ0 (sharedMem tb (withTables M m0.dmem) t) m0) (publishVocab tb off σ0 m0 m0.dmem) (shimRepr.only (· = program))
      (oneRun e ks) (pagedRepr Block) b.rt So x (fun q ↦ callMine b.S m0 q ∨ HeldMem σ0 (sharedMem tb (withTables M m0.dmem) t) q) σ0 m0 := by
    intro σ H p bl seg m h
    obtain ⟨hprog, hpe⟩ := ProverAsm.Model.End.programAt_only.1 h.prog
    have hpe : p = program := hpe
    subst hpe
    exact .done _ (.inr ⟨rfl, σ, H, bl, seg, { h with prog := hprog, inputs := h.inputs }⟩)
  have go := publish_run hcp hcw hcd hs hone (Nat.le_trans a1.log2_len (by decide)) he1 he2 hdk hlib.1 (by omega) (by show 2936 + 8 ≤ _; omega)
    (show b.S - 1024 + 1024 ≤ b.S by omega)
  refine (eventually_runsBy (R := OnceAt b.rt tb off b.S So x program σ0 (sharedMem tb (withTables M m0.dmem) t) m0) (fun _ h ↦ .inl h) go).mono ?_
  rintro ⟨m, pc⟩ ⟨⟨hpc', σ, H, bl, seg, hpre⟩ | ⟨P, ebl, kbl, σ, H, -, hat, -⟩, hf⟩
  · obtain rfl : pc = Kraken.label! executeOnceLabel := hpc'
    exact .inl ⟨program, bl0, σ0, m0, σ, H, bl, seg, m, rfl, ⟨a1, a3, hr', hs, hld, a4, hpre, hf⟩⟩
  · exact absurd (lanes_lt hat.lanes) (Nat.not_lt.2 hks)

/-- **`leanvm_prover_prove` from its entry to the interpreter's call in `execute_once`**, with `seed_closed`'s conclusion, in this run; or to an end before `cpu::prove`'s call, a claim's
stop, or a stop of the pool's setup. `facts` is the one premise that is not of Prove's entry: it is on the first call of `execute_once`. -/
theorem prove_to_seed
    -- The placed code: Prove, `cpu::prove`, `execute_with`, `prove_execution`, and the drop of the program.
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hcw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code kd) (hx : ExtraPlaced)
    (hdrop : ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr b.rt b.S)
    -- The linked file, and the executor's read-only objects at the entry.
    (hpath : addrOf hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks.
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hSb : b.rt.budget + 3968 ≤ b.S) (hSo : (S + segRunFrame + frameSize) + 1696 ≤ b.S)
    -- The state at the call, with the input (`LegalCall`). `hMx`: the memory of an earlier call.
    (he : ProverX64V3Clmul.Shim.EntryHyp b x R) (himg : CallImage proveImageAll b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hh : HoleUnmapped b.m0.dmem) (hr : ReadyCall b.σ₀ tb (tb + addrOf workerIdDtpoffLabel) off M t b.m0.dmem) (hsafe : MemSafe proveImageAll b.σ₀ M)
    (hmap : ∀ p, M p → (b.m0.dmem.get? p).isSome) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hkeys : ∀ p, M p → ¬ InRange (ProverX64V3Clmul.Shim.StartK.keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + ProverX64V3Clmul.Shim.frameSize + 8))
    (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- `execute_once` and its interpreters; the lookup of `DBG_PROF`; a claim's stack.
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (hcode : OnceCode) (henv : EnvLookupSite b.rt (S + segRunFrame) off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The four facts of the first call of `execute_once`.
    (facts : ∀ program bl0 σ0 m0 σ H bl seg m, FirstOnce b tb off (S + segRunFrame + frameSize) (fun d ↦ sharedMem tb (withTables M d) t) x program bl0 σ0 m0 σ H bl seg m →
      ∃ P, SeedFacts tb off program σ H m P) :
    Eventually (step1 Host.exe) (fun st ↦ (AtSeed b tb off S k ks ke (fun d ↦ sharedMem tb (withTables M d) t) x st ∨ JoinStop st ∨ ColdStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
      FinalK C₀ b tb x st) ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have run := prove_to_once (C₀ := C₀) (Block := Block) hp hcp hcw hcd hx hdrop hpath hlk hxo hRC hdk hSb hSo he himg hh hr hsafe hmap hR hcall hkeys hRm hstk hMx hρ hstart
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) run).bind fun st ⟨h, hr'⟩ ↦ ?_
  rcases h with ⟨program, bl0, σ0, m0, σ, H, bl, seg, m, rfl, A⟩ | h
  swap
  · exact .done _ ⟨.inr (.inr (.inr h)), hr'⟩
  obtain ⟨P, F⟩ := facts _ _ _ _ _ _ _ _ _ A
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (sharedMem tb (withTables M m0.dmem) t) m0 := A.start
  have seed := seed_closed (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := JoinStop)
    (Stp := fun st ↦ (JoinStop st ∨ ColdStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke hcode hs A.loaded A.made hv
    hser.frame hRC hdk henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ .inl h) joinStop_ok
    (setupStops_tied fun _ h ↦ .inr h) A.pre F.live F.lanes F.built F.pool
  rw [show Kraken.label! executeOnceLabel = Host.addrOf k from hpl.label (j := 0) rfl] at hr' ⊢
  refine (untie hr' seed).mono fun st' ⟨h, hr''⟩ ↦ ⟨?_, hr''⟩
  rcases h with (h | h) | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inl ⟨program, bl0, σ0, m0, σ, H, bl, seg, m, P, A, F, h⟩

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_once
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_seed
