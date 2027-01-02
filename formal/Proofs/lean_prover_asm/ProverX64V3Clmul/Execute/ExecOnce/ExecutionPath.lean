module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPath
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
public import ProverX64V3Clmul.Execute.ExecOnce.PoolSetupAtBuild
public import ProverX64V3Clmul.Execute.ExecOnce.WitnessBlocks
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# One call of Prove's C entry in one given execution, on one path (x86-64)

**`ProvePath`**: `called`: `cpu::prove`'s call with a rate that is taken, and its `CallPath`. The other cases are for an execution with no such call (`none`): Prove's return before it, the first failed allocation before it, and a rate that is not taken.

**`prove_execution_path`** has no premise on the ends of the setups; **`prove_execution_path_ends`** is for any ends that the setups' contracts allow: with `TopologyInitEnd AtStop` for `TOPOLOGY`'s and `PoolStopFrom` for `POOL`'s each stop is a stop entry or a named end of a setup. The calls for random bytes on `r` are a premise (`HrkCallsOn`). Where no call with a rate that is taken is on `r`, the random bytes were refused, asked for again for ever, or a request did not return.

The kit's shared reads take the witness in its elements' own blocks where Prove owns them (`ProveOwns`).

**Not said**: what `CallPath.lean` does not say.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.DispKit (NoneYet OrOff SetupsEnd Trace TopoOwn PoolOwn)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open scoped List

@[expose] public section

/-- **Prove owns the blocks that the witness's elements name, at its call of `cpu::prove`** after `start`'s return at `i`. Or no call on `r` is so, and after `i` Prove returned before a call, or an allocation failed. -/
def ProveOwns [Host] (r : Nat → MachineState) (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (x : ProverAsm.Statement.Input) (i : Nat) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  (∃ Lw, CallerOwn b.rt b.S σ (callMem tb M t m.dmem) x program bl x.rho m Lw) ∨
    (∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ ∃ Lw, CallerOwn b.rt b.S σ (callMem tb M t m.dmem) x program bl x.rho m Lw) ∧
      ∃ j, i ≤ j ∧ (EarlyBack (Block := Block) noRun b tb off M x (r j) ∨ AllocAbort (r j))

/-- **One call of Prove from `b`, the execution `r`, on one path.** The other names are those of `PublicationEnds`. -/
inductive ProvePath [Host] (r : Nat → MachineState) (Block : Type) (Et Ep : MachineState → Prop) (kp ke k ks kw : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off S : Nat) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop)
    (x : ProverAsm.Statement.Input) : Prop
  /-- **`cpu::prove`'s call with a rate that is taken, and its path.** After an error Prove returns with its status. -/
  | called {i c : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (at_ : CallPlace r b tb off R M t x i c σ program bl m) (taken : x.RateOk)
      (owner : ProveOwns r Block b tb off R M t x i σ program bl m)
      (path : CallPath r Block Et Et Ep kp ke k ks kw b tb off S (callMem tb M t) (ProveBack r b tb off M t x) Y x σ program bl m c)
  /-- Prove returned with no such call. -/
  | early {i n : Nat} (none : ∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk) (order : i ≤ n) (started : StartReturned shimRepr b tb x (r i)) (back : EarlyBack (Block := Block) noRun b tb off M x (r n))
      (status : ProverAsm.Statement.status (r n).data = 4 ∨ ¬ x.RateOk ∧ ProverAsm.Statement.status (r n).data = 16 ∧ ProverAsm.Statement.OutputWritten (r n).data.dmem b.outp 0 0)
  /-- The first failed allocation of `r`, with no such call, and no return of Prove at or before it. -/
  | startup {n : Nat} (none : ∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk) (stop : AllocAbort (r n)) (first : ∀ j < n, ¬ AllocAbort (r j))
      (before : NoneYet (LeftStart r Block b tb off R M t x) n)
  /-- A rate that Prove does not take. -/
  | rate {i c : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (at_ : CallPlace r b tb off R M t x i c σ program bl m) (bad : ¬ x.RateOk) (after : ProveBack r b tb off M t x 16 c)
  /-- A rate that Prove does not take, and the first failed allocation after the call, with no return of Prove at or before it. -/
  | rateStop {i c n : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (at_ : CallPlace r b tb off R M t x i c σ program bl m) (bad : ¬ x.RateOk) (order : c ≤ n) (stop : AllocAbort (r n))
      (first : ∀ j, c ≤ j → j < n → ¬ AllocAbort (r j)) (before : ∀ j, c ≤ j → j ≤ n → ¬ RateBack r Block b tb off M t x j)

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw c : Nat} {Block : Type} {Et Ef Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {X : Nat → Nat → Prop}
  {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **For any ends of the setups** that their contracts allow (`hN`): one given execution of a call of Prove from its C entry, on one path; or, where no call of `cpu::prove` with a rate that is taken is on it, the random bytes were refused, asked for again for ever, or a request did not return. -/
theorem prove_execution_path_ends {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    ProvePath r Block Et Ep kp ke k ks kw b tb off S R M t (PoolSetupStartAt Ep r b ke tb off x) x ∨
      (∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk) ∧ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k := by
  by_cases hcall : ∃ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m ∧ x.RateOk
  swap
  · -- no call of `cpu::prove` with a rate that is taken
    have none : ∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk := fun i c σ program bl m Q hρ ↦ hcall ⟨i, c, σ, program, bl, m, Q, hρ⟩
    refine (publication_ends (Block := Block) hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 ⟨I.hyp.align, I.hyp.df⟩ I hMx hv hrate hr hbase h0 (startOnTrace_calls hl B hT0 hr hbase hL I.image hmask) (fun _ ↦ hN) hrep).imp (fun h ↦ ?_) fun h ↦ ⟨none, h⟩
    cases h with
    | early order started back status => exact .early none order started back status
    | startup stop first before => exact .startup none stop first before
    | rate at_ bad after => exact .rate at_ bad after
    | rateStop at_ bad order stop first before => exact .rateStop at_ bad order stop first before
    | called at_ taken _ => exact absurd taken (none _ _ _ _ _ _ at_)
  obtain rfl := I.cellEq
  -- a call where Prove owns the witness's blocks, if there is one
  obtain ⟨i, c, σ, program, bl, m, Q, hρ, hown⟩ : ∃ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m ∧ x.RateOk ∧ ProveOwns r Block b tb off R M t x i σ program bl m := by
    obtain ⟨i, c, σ, program, bl, m, Q, hρ⟩ := hcall
    by_cases h : ∃ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m ∧ ∃ Lw, CallerOwn b.rt b.S σ (callMem tb M t m.dmem) x program bl x.rho m Lw
    · obtain ⟨i, c, σ, program, bl, m, Q, hO⟩ := h
      exact ⟨i, c, σ, program, bl, m, Q, hρ, .inl hO⟩
    refine ⟨i, c, σ, program, bl, m, Q, hρ, .inr ⟨fun i c σ program bl m Q hO ↦ h ⟨i, c, σ, program, bl, m, Q, hO⟩, ?_⟩⟩
    obtain ⟨j, hij, hj | ⟨hpc, σ', program', bl', C, htab, Lw, hO, hsb⟩⟩ := (call_of_started_kept (C₀ := noRun (Block := Block)) hl hp hlk hxo B I hMx Q.started).along_trace hr hbase rfl
    · exact ⟨j, hij, hj⟩
    have hret := C.ret
    obtain ⟨m', hc⟩ : ∃ m, r j = ⟨m, Kraken.label! cpuProveLabel⟩ := ⟨(r j).data, by rw [← hpc]⟩
    rw [hc] at C htab hret hO hsb
    exact absurd ⟨i, j, σ', program', bl', m', ⟨hij, Q.started, hc, hret, C, htab, hsb⟩, Lw, hO⟩ h
  have C := Q.known
  refine .inl (.called Q hρ hown (call_path hf (fun _ ↦ hN) (fun _ ↦ hN) hl hm hke hkp hk hks hkw L E B hge h1 h2 h3 hv hρ hr hbase Q.entry (fun n _ ↦ h0 ▸ hr.runs (Nat.zero_le n)) C.1 (publish_start C.1.pre C.1.shared C.2.1 hρ L.path) C.2.2.1 Q.tables
    (fun {f m1 y es} hser hne hU h ↦ ?_) (fun {f m1 y es ex} hser hread hx hlarge h ↦ ?_) (fun {f pc ft e} hx hal hex h ↦ ?_)
    hrep fun hz h hR hM ↦ (poolStart_of_known (runCode hl hm hke) B hr hbase hz h hR hM).setup (runCode hl hm hke) B hr hbase (fun _ ↦ hN)))
  · obtain ⟨n, hfn, hs, back⟩ := (prove_late_return hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    have h17 := hs.1.elim (·.2) fun h ↦ absurd (Array.toList_eq_nil_iff.1 h.1) hne
    exact ⟨n, hfn, back (.unwritten hρ hU h17 hs.2), h17⟩
  · obtain ⟨n, hfn, hs, back⟩ := (prove_late_return hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    have h18 := hs.1.elim (fun h ↦ absurd (Array.toList_eq_nil_iff.2 hread) h.1) (·.2.2)
    obtain ⟨Rp, hparts⟩ := hrep ex hx
    exact ⟨n, hfn, back (.stack hρ hx (hlarge.proof_none hv C.1.made hser hx Rp hparts) h18 hs.2), h18⟩
  · obtain ⟨n, hfn, hs, back⟩ := (prove_fault_return (Block := Block) hl hp L hxo B I hρ C h).along_trace hr hbase rfl
    refine ⟨n, hfn, back ?_, hs.1⟩
    by_cases hU : x.ReadsUnwritten
    · exact .after hρ hU (by rw [hs.1]; exact ⟨hal.1, hal.2.1⟩) hs.2
    · obtain ⟨g1, rfl⟩ := hex hU
      exact .fault hρ hx g1 hs.1 hs.2

/-- **One given execution of a call of Prove from its C entry, on one path**; or, where no call of `cpu::prove` with a rate that is taken is on it, the random bytes were refused, asked for again for ever, or a request did not return.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_execution_path {cell : BitVec 64} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ProvePath r Block (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) kp ke k ks kw b tb off S R M t (PoolSetupStartAt (PoolOwn r b.rt tb off) r b ke tb off x) x ∨
      (∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk) ∧ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k :=
  prove_execution_path_ends hf hl hm hp hke hkp hk hks hkw L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hr hbase h0 hL hmask hT0 hrep (setupsEnd_run hr hbase B)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_execution_path_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_execution_path
