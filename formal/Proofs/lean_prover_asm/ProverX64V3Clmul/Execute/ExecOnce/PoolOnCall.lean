module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.StartTrace
public import ProverX64V3Clmul.Shim.PoolEntry.Rest
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverAsm.Heavy

/-!
# P.05 for one given execution of Prove (x86-64)

**`p05_call`**, for one modeled execution `t'` from Prove's C entry with a valid input:

- the ten clauses of `P05` that hold for each state (`P05Rest`);
- **if the statement's executor halts**: the first place `k` of `t'` with one of the ends in `PoolEnd`. Either it is the build's start at 118 (`BuildAt`), with the two other clauses for the build that starts there; or `t'` ended before: 112 for a stack that is too large, a stop in `layout_of`, Prove's return, a stop entry, or no random bytes for `start`;
- **if the executor fails**: `t'` has a place where Prove has returned with an error, or that is a stop, or there are no random bytes (`FailEnd`).

**`BuildAt`**: each run from 118 calls the six fills, which return, and comes to 2656 with the pool, or it stops (`SixFills`, `PoolThroughBuild`). And `t'` itself comes to 2656 with the pool, or to a stop, and the place is the first one after 118 at 2656 with these facts, or at a stop (`PoolOn`): so what follows 2656 hides nothing. With no pool at 118 and two threads or more, the pool at 2656 is ready and placed, and no single `DispatchRt` joins it to 118.

**A stop entry can be any one**: also an overflow in `segments::run`, for hints above the limit (`eventsFit` is no premise).

**Not said**
- **For an input on which the executor fails: that `t'` is at no fill and not at 118 before its end.** The contracts of the library do not say which addresses a call passes. `fail_no_build` (`FaultNoBuild.lean`) says it, with a premise on the library's own steps.
- That `t'` was not at 118 before an end at `k`, where the facts of `BuildAt` are not known.
- The six fills as places of `t'` in their order: `SixFills` is for each run.
- That `t'` exists, or that a request for random bytes returns: the premise on these requests (`HrkCallsOn`) says only what holds if one returns.
- A process where `bcmp` or a setup returns with the direction flag set: that they do not is a premise (`LibDf`, in `ProveLibraryDf`).
- A call of `cpu::prove` from Rust. How `t'` came to 118: `prove_execution`'s entry before it is that of a possible run.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open LeanVM LeanVM.Prover LeanVM.Semantics NativeRustcX64 ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Runtime ProverAsm.Statement.Commit.X64 Wave0.Runtime
open NativeRustc.ElfWitness (FlatSec Sizes)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverX64V3Clmul.DispKit (Runs SetupStopIn Trace)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)

@[expose] public section

/-- **The first place of `t'` from `k` on that is in `Q`.** -/
def FirstOn (t' : Nat → MachineState) (k : Nat) (Q : MachineState → Prop) : Prop :=
  ∃ n, k ≤ n ∧ Q (t' n) ∧ ∀ j, k ≤ j → j < n → ¬ Q (t' j)

/-- **`PoolThroughBuild` on `t'` itself**, whose place `k` is the build's start with the state `m`: the first place after it at 2656 with the pool, or at a stop. -/
def PoolOn [Host] (t' : Nat → MachineState) (rt : Runtime) (cd : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) (k : Nat) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  (∃ T p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T p wp cell sc m.dmem ∧ PoolPlacement σ T p wp cell sc m.dmem ∧
    FirstOn t' k fun st ↦ (st.pc = Host.addrOf (cd + 2656) ∧ ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m st.data ∧
      PoolPlacement σ' T p wp cell { sc with lines := lines } st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ AllocationStop st) ∨
  (PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧
    FirstOn t' k fun st ↦ (st.pc = Host.addrOf (cd + 2656) ∧ ∃ σ' T p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ' T p wp cell sc st.data.dmem ∧
      PoolPlacement σ' T p wp cell sc st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ BuildStop rt cd tb off m st)

/-- **The place `k` of `t'` is the build's start at 118**, on a run from Prove's entry through `prove_execution`'s entry `mx`, with the build's arguments, the pool's state, the six fills and the way to 2656, for each run from there and on `t'` itself. -/
def BuildAt [Host] (t' : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd : Nat) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (k : Nat) : Prop :=
  ∃ (mx m : MachineData) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ t' k = ⟨m, Host.addrOf (cd + 118)⟩ ∧ Runs Host.exe ⟨mx, Host.addrOf cd⟩ (t' k) ∧
    Handoff.Entry b.rt (execStack b + 8) σ tb off x (reg mx .r8) ex.memory Rp.steps hold a m ∧ BuildDispatchAt b.rt (execStack b + 8) σ tb off hold (buildCallers (reg mx .r8) hold a m) m ∧
    SixFills b.rt (execStack b + 8) (b.rt.budget + 8) cd tb off a m ∧ PoolThroughBuild b.rt cd σ tb off a m ∧ PoolOn t' b.rt cd σ tb off a m k

/-- **An end of `t'` for P.05 at its place `k`, where the executor halts**: the build's start (`BuildAt`); or an error or a stop of `layout_of` between `prove_execution`'s entry and 118; or Prove's return; or a stop; or `start` got no random bytes. -/
def PoolEnd [Host] (Block : Type) (C₀ : Callees (EntryTypes RunTrace Block)) (t' : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S cd : Nat) (V : Hrk.Seen) (eno : BitVec 64) (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (k : Nat) : Prop :=
  BuildAt t' b tb off cd x Rp k ∨
  (∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧
    ((∃ H σ program e ks ebl kbl, FrontErr H C b.rt (execStack b) cd σ x program e ks ebl kbl x.rho mx (t' k)) ∨ ∃ d, Runs Host.exe ⟨mx, Host.addrOf cd⟩ ⟨d, Host.addrOf (cd + 69)⟩ ∧ LayoutStopIn b.rt (execStack b) cd d (t' k))) ∨
  ReturnK C₀ b tb x (t' k) ∨ AllocAbort (t' k) ∨
  (∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (t' k) ∨ SegStopOf (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' k)) ∨
  StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k ∨ StartBlockedAt b t' k

/-- **An end of `t'` at its place `k`, where the executor fails**: Prove's return with an error (`ErrorBack`, or `EarlyBack` before `cpu::prove`'s call), a stop, or no random bytes. -/
def FailEnd [Host] (Block : Type) (t' : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S cd : Nat) (M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (V : Hrk.Seen) (eno : BitVec 64) (x : ProverAsm.Statement.Input) (k : Nat) : Prop :=
  ErrorBack b tb off M t x (t' k) ∨ EarlyBack (Block := Block) noRun b tb off M x (t' k) ∨ CallStop b tb off cd S (t' k) ∨
  (∃ σ m, SegStopLanes (StopFrom b tb off) (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' k)) ∨ StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k ∨ StartBlockedAt b t' k

end

public section

/-- What each run from the place `k` of `t'` comes to, `t'` has at a first place. -/
theorem firstOn_of_eventually [Host] {t' : Nat → MachineState} {k : Nat} {Q : MachineState → Prop} (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h : Eventually (step1 Host.exe) Q (t' k)) : FirstOn t' k Q := by
  classical
  have h : ∃ n, k ≤ n ∧ Q (t' n) := h.along_trace ht hbase rfl
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun j h1 h2 h3 ↦ Nat.find_min h h2 ⟨h1, h3⟩⟩

/-- **The build's progress on `t'` itself**, from what each run does. -/
theorem poolOn_of_through [Host] {t' : Nat → MachineState} {rt : Runtime} {cd k off : Nat} {σ : RtState} {tb : BitVec 64} {a : BuildArgs} {m : MachineData} (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (hk : t' k = ⟨m, Host.addrOf (cd + 118)⟩)
    (h : PoolThroughBuild rt cd σ tb off a m) : PoolOn t' rt cd σ tb off a m k := by
  rcases h with ⟨T, p, wp, sc, a1, a2, a3, a4, h⟩ | ⟨a1, a2, h⟩
  · exact .inl ⟨T, p, wp, sc, a1, a2, a3, a4, firstOn_of_eventually ht hbase (by rw [hk]; exact h)⟩
  · exact .inr ⟨a1, a2, firstOn_of_eventually ht hbase (by rw [hk]; exact h)⟩

variable [Host] {t' : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {V : Hrk.Seen} {eno : BitVec 64}

/-- **From Prove's entry to `cpu::prove`'s call on `t'`.** If from that call, and from each end before it, the execution comes to a place in `G`, and `G` has the places where `start` got no random bytes and those of a failed allocation, then `t'` has a place in `G`. -/
private theorem place_of_call {So : Nat} {G : Nat → Prop} (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    (hL : HrkCallsOn t' b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    (hR : ∀ k, StartRefusedAt b V eno t' k ∨ StartEndlessAt b eno t' k ∨ StartBlockedAt b t' k → G k) (hA : ∀ k, AllocAbort (t' k) → G k)
    (h : ∀ st, ((EarlyBack C₀ b tb off M x st ∨ AllocAbort st) ∨ st.pc = Kraken.label! cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st ∧ TablesBuilt st.data.dmem) →
      Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st → Eventually (step1 Host.exe) (fun st ↦ ∀ k, t' k = st → G k) st) : ∃ k, G k :=
  entry_on_start hp L I ht hbase h0 (startOnTrace_calls hl B hT0 ht hbase hL I.image hmask) hR hA fun _ hr _ ↦ (call_of_started_built hl hp hlk hxo B I hMx hr).bind fun st hst ↦
    later_at ht h0 fun hs ↦ (h st hst hs).mono fun _ h i _ hi ↦ ⟨i, Nat.le_refl _, h i hi⟩

/-- **P.05 on one given execution of a legal call of Prove**, the first of a process or a later one, for each valid input with a rate of 1 to 4. The premises are for the second part only.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem p05_call
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t'` is one execution from Prove's entry.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `t'` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn t' b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', P05Rest b.rt S' Sw tb cell off) ∧
      ((∃ (ex : Execution x.prog) (Rp : ReplayFacts x.prog x.input ex), x.execution = .ok ex ∧ ∃ k, PoolEnd Block C₀ t' b tb off S cd V eno x Rp k ∧ ∀ j < k, ¬ PoolEnd Block C₀ t' b tb off S cd V eno x Rp j) ∨
        (∃ pc f, x.execution = .error (pc, f)) ∧ ∃ k, FailEnd Block t' b tb off S cd M t V eno x k) := by
  refine ⟨fun _ ↦ p05Rest, ?_⟩
  obtain rfl := I.cellEq
  rcases hx : x.execution with ⟨pc, f⟩ | ex
  · -- the executor fails
    refine .inr ⟨⟨pc, f, rfl⟩, place_of_call (C₀ := noRun (Block := Block)) hl hp L hlk hxo B I hMx ht hbase h0 hL hmask hT0 (fun _ h ↦ .inr (.inr (.inr (.inr h)))) (fun _ h ↦ .inr (.inr (.inl (.abort h)))) fun st h hs ↦ ?_⟩
    refine (fault_of_known (Ln := True) hl hm hp hcd L hxo B hge h1 h2 h3 I hv hρ hx (h.imp_right fun ⟨a, σ, program, bl, a1, _⟩ ↦ ⟨a, σ, program, bl, a1⟩) hs).mono fun st h k hk ↦ ?_
    subst hk
    cases (callEnds_of_fault (cd := cd) (k := 0) (ks := 0) (ke := 0) (l := [t' k]) I hv (by omega) hρ hx (List.mem_singleton_self _) h).1 trivial with
    | returned mem back => exact .inl (List.mem_singleton.1 mem ▸ back)
    | refused mem back _ => exact .inr (.inl (List.mem_singleton.1 mem ▸ back))
    | built _ halts => exact nomatch hx.symm.trans halts
    | stopped mem stop => exact .inr (.inr (.inl (List.mem_singleton.1 mem ▸ stop)))
    | segment mem _ stop => exact .inr (.inr (.inr (.inl ⟨_, _, List.mem_singleton.1 mem ▸ stop⟩)))
  · -- it halts
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    refine .inl ⟨ex, Rp, rfl, ?_⟩
    classical
    have h : ∃ k, PoolEnd Block C₀ t' b tb off S cd V eno x Rp k := by
      refine place_of_call (C₀ := C₀) hl hp L hlk hxo B I hMx ht hbase h0 hL hmask hT0 (fun _ h ↦ .inr (.inr (.inr (.inr (.inr h))))) (fun _ h ↦ .inr (.inr (.inr (.inl h)))) fun st h hs ↦ ?_
      rcases h with (h | h) | ⟨hpc, σ, program, bl, C, htab⟩
      · exact .done _ fun k hk ↦ .inr (.inr (.inl (hk ▸ h.ret)))
      · exact .done _ fun k hk ↦ .inr (.inr (.inr (.inl (hk ▸ h))))
      -- from `cpu::prove`'s call to `prove_execution`'s entry, or a stop in `execute_once`
      refine (published_entry_of_call (Block := Block) StopOrPool.of_stop StopOrPool.of_topology StopOrPool.of_pool (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨b.m0, Host.addrOf b.k⟩)) hl hm hcd B hge h1 h2 h3 I hv hx
        ⟨hpc, σ, program, bl, C.1, publish_start C.1.pre C.1.shared C.2.1 hρ L.path, C.2.2.1, htab⟩ hs).bind fun st h ↦ ?_
      rcases h with h | ⟨σ, _, _, m, _, _, -, -, -, h, -⟩
      swap
      · exact .done _ fun k hk ↦ .inr (.inr (.inr (h.imp (hk ▸ ·) fun h ↦ .inl ⟨σ, m, hk ▸ h⟩)))
      by_cases hr : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st
      swap
      · exact .done _ fun k hk ↦ absurd (hk ▸ h0 ▸ ht.runs (Nat.zero_le k)) hr
      -- from there to the build's start
      refine (pool_of_entry hasAlloc_cause hl hm hcd L E B I hv hx Rp hparts h hr).mono fun _ ⟨mx, C, hr, h⟩ k hk ↦ ?_
      subst hk
      rcases h.main with ⟨m, σ, hold, a, e, hr', c1, c2, c3, c4⟩ | h
      · exact .inl ⟨mx, m, σ, hold, a, hr, e, hr', c1, c2, c3, c4, poolOn_of_through ht hbase e c4⟩
      · exact .inr (.inl ⟨mx, C, hr, h⟩)
    exact ⟨Nat.find h, Nat.find_spec h, fun _ ↦ Nat.find_min h⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.firstOn_of_eventually
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolOn_of_through
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.p05_call
