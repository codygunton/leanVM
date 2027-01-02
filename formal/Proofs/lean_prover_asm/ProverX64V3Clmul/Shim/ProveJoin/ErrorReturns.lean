import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
import ProverX64V3Clmul.Execute.ExecOnce.LateProve
import ProverAsm.Heavy

/-!
# C11.06 and C11.07 for Prove, up to the build's start: each error return has its cause, and keeps the caller's state (x86-64)

One given execution `r` of a legal call of `leanvm_prover_prove` (`ProveRun`) comes to one of three: Prove's return with an error, an end with a name (`StopAt`), or **the build's start**, directive 118 of `prove_execution` (`BuildPlace`).

- **`ProveErrorsClassified`** (C11.06): the error returns have the statuses 4, 16, 17, 18 and those of a fault, each with its cause (`ErrorWay`).
- **`ProveErrorsKeep`** (C11.07): at each of them the caller's state is kept (`ProveReturned`).

Both follow from `publication_ends_run`.

**Open**, so this closes no row:

- what follows 118: the status 19 and the returns with a proof (`Shim/ProveJoin/Returns.lean`);
- **the cause of the status 4**: `start` gave it, and no refused request for memory is tied to it;
- that a call with a rate that is not taken never comes to `execute_with`, and which tag `cpu::prove` gave there;
- that the return is the first time at the return address;
- an input outside `eventsFit`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts fieldOf errTag)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (ExecError)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom PoolOwn SetupStopOf TopoOwn Trace)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites StartRefusedAt StartEndlessAt StartBlockedAt)

@[expose] public section

/-- **One execution `r` of a legal call of Prove from `b`** on the input `x`, with the places `kp` of `cpu::prove` and `ke` of `prove_execution`. The fields are the premises of `publication_ends_run`, in its order, but for the calling convention, which the legal call has:
the pinned code; the linked file; the library and its stacks; the call, first or later; the execution; its requests for random bytes; the replay of the specification's execution. -/
structure ProveRun [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (tb : BitVec 64) (off Sw S Sc kp ke : Nat) (V : Seen) (eno : BitVec 64) : Prop where
  /-- No instruction's hints look at more than `2 ^ 30 - 8` cells. -/
  hints : ProverAsm.Model.Segments.eventsFit x.adv = true
  listed : ListPlaced
  more : MorePlaced
  entry : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  execution : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke
  core : Placed ProverX64V3Clmul.Prove.CpuProve.code kp
  link : BuildRunLink
  sections : ∃ szs secs sp sq sv, LayoutSecs szs secs sp sq sv
  execLink : ExecLink
  objects : ExecOnlyAt b.σ₀ tb (frameSize + b.S) 1 R b.buf b.cap b.m0
  library : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + ExecOnce.frameSize) tb (tb + addrOf workerIdDtpoffLabel) off
  profile : GetenvDbgProfSpec b.rt b.rt.budget
  room : b.rt.budget + 6128 ≤ Sc ∧ Sc + SegRun.workerFrame ≤ Sw ∧ Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame
  /-- The calling convention (RSP ≡ 8 mod 16, the direction flag clear) is a part of it. -/
  legal : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t
  kept : ∀ q, M q → ¬ InRegions execOnly.readOnly q
  valid : ValidInput x
  rate : x.rho < 2 ^ 32
  trace : Trace r
  base : (r 0).data.fsBase = Host.tp
  start : r 0 = ⟨b.m0, Host.addrOf b.k⟩
  random : HrkCallsOn r b.rt b.rt.budget eno V
  mask : PathMaskAt b.m0.dmem
  tables : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0
  /-- True of each input (`replay_of_execute`, in the package `prover_end`). -/
  replay : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps

/-- **The ends that are no return**, at the place `n` of `r`:

- `memory`: at a handler for a failed allocation. **The request that failed is not shown.**
- `setup`: in the first setup of the thread pool, at an end that its contract lists, for a call of it that `r` makes. `TOPOLOGY`'s contract lists also a bare stop.
- `random`: the request of `start` for random bytes was refused, is asked again for ever, or has no answer.

An overflow of a capacity is none of them: `AllocAbort` refuses it. -/
inductive StopAt [Host] (r : Nat → MachineState) (b : Ctx) (tb : BitVec 64) (off : Nat) (V : Seen) (eno : BitVec 64) (n : Nat) : Prop
  | memory (at_ : AllocAbort (r n))
  | setup (at_ : SetupStopOf (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (r n))
  | random (at_ : StartRefusedAt b V eno r n ∨ StartEndlessAt b eno r n ∨ StartBlockedAt b r n)

/-- **`cpu::prove`, called by Prove at the place `c` with the data `m`, came back at `f`**, and the place `n` is not before. -/
structure CoreCall [Host] (r : Nat → MachineState) (b : Ctx) (c f n : Nat) (m : MachineData) : Prop where
  order : c ≤ f ∧ f ≤ n
  call : r c = ⟨m, Kraken.label! cpuProveLabel⟩
  from_ : retOf m = Host.addrOf (b.k + 75)
  back : BackFrom m (r f)

/-- **Why Prove returned with an error at the place `n`.** Each way has its status and what is written: length 0, and `fault_pc` 0 but for a fault. The word 0 of `cpu::prove`'s result says which error it is. -/
inductive ErrorWay [Host] (r : Nat → MachineState) (b : Ctx) (tb : BitVec 64) (x : Input) (n : Nat) : Prop
  /-- 4: `start` came back at `i` and gave no program. -/
  | refused {i : Nat} (order : i ≤ n) (started : StartReturned shimRepr b tb x (r i)) (status : status (r n).data = 4) (written : OutputWritten (r n).data.dmem b.outp 0 0)
  /-- 16: the rate is not one of 1 to 4. -/
  | rate (bad : ¬ x.RateOk) (status : status (r n).data = 16) (written : OutputWritten (r n).data.dmem b.outp 0 0)
  /-- 17: the input reads a cell that was not written. -/
  | unread {c f : Nat} {m : MachineData} (core : CoreCall r b c f n m) (taken : x.RateOk) (reads : x.ReadsUnwritten) (tag : fieldOf (r f).data.dmem (reg m .rdi) 0 = errTag 2)
      (status : status (r n).data = 17) (written : OutputWritten (r n).data.dmem b.outp 0 0)
  /-- 18: the specification's execution halts, and its prover makes no proof, as the stack is too large. -/
  | stack {c f : Nat} {m : MachineData} (core : CoreCall r b c f n m) (taken : x.RateOk) (halts : ∃ ex, x.execution = .ok ex) (none : x.proof = none) (tag : fieldOf (r f).data.dmem (reg m .rdi) 0 = errTag 3)
      (status : status (r n).data = 18) (written : OutputWritten (r n).data.dmem b.outp 0 0)
  /-- 32 to 41: the fault `s` at `pc`, which the specification allows for the input. -/
  | fault {c f s pc : Nat} {m : MachineData} (core : CoreCall r b c f n m) (taken : x.RateOk) (fails : ∃ pc ft, x.execution = .error (pc, ft)) (allowed : x.FaultsWith s pc)
      (tag : fieldOf (r f).data.dmem (reg m .rdi) 0 < 2 ^ 63 ∧ fieldOf (r f).data.dmem (reg m .rdi) 3 % 2 ^ 32 = s - 32 ∧ fieldOf (r f).data.dmem (reg m .rdi) 12 % 2 ^ 32 = pc)
      (status : status (r n).data = s) (written : OutputWritten (r n).data.dmem b.outp 0 pc)

/-- **A return of Prove that keeps the caller's state**, in the state `st`. `LateByte`: the bytes that were the C library's at the call, were not mapped, or are shared by the calls of the prover.

- `back`: the return address and RSP;
- `saved`: the callee-saved registers, and what was mapped is mapped but for `LateByte`;
- `flag`: the direction flag is clear;
- `same`: memory changed only in the output, the buffer, the stack, `LateByte`, and the statics that `start` writes;
- `process`: the C library's memory is as its model says and was not the caller's, the prover's own state is the one that a later call finds, the caller's blocks are live, and a later call is legal. -/
structure ProveReturned [Host] (b : Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (st : MachineState) : Prop where
  back : BackFrom b.m0 st
  saved : SavedOff (LateByte b tb M t) b.m0 st.data
  flag : st.data.df = false
  same : SameOutside b.m0.dmem st.data.dmem fun a ↦ (OutRegion b.outp b.buf b.cap 1 a ∨ b.Stack a ∨ LateByte b tb M t a) ∨ InRegions (startWrites tb) a
  process : ∃ σ M' t', RtAt b.rt σ st.data.dmem ∧ (∀ q, σ.own q → LateByte b tb M t q) ∧ KeptState σ tb off M' t' st.data ∧
    (∀ c ∈ b.σ₀.live, ¬ Meets (sharedMem tb M t) c → c ∈ σ.live) ∧ LaterCalls b tb off σ M' t' st.data

/-- **The build's start at the place `z`**: `cpu::prove` was called at `c` with the data `m` on the `program` that `start` made, for a rate that is taken; the run was published, and `r` is at directive 118 of `prove_execution` with the build's arguments, those of the specification's execution (`PoolStartAt`). -/
structure BuildPlace [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (tb : BitVec 64) (off kp ke i c : Nat) (σ : RtState)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (z : Nat) : Prop where
  call : CallPlace r b tb off R M t x i c σ program bl m
  taken : x.RateOk
  order : c ≤ z
  pc : (r z).pc = Host.addrOf (ke + 118)
  reached : CallReached r Unit PagesOf kp ke b tb off (callMem tb M t m.dmem) (ProveBack r b tb off M t x) (PoolStartAt r b ke tb off x) x σ program bl m c false z
  start : ∃ σB pi hold a Mb, PoolStartAt r b ke tb off x z σB pi hold a Mb

/-- C11.06, Prove, up to the build's start · **Each execution of a legal call comes to a return with an error and its cause, to an end with a name, or to the build's start.** -/
def ProveErrorsClassified [Host] : Prop :=
  ∀ r b x R M t tb off Sw S Sc kp ke V eno, ProveRun r b x R M t tb off Sw S Sc kp ke V eno →
    ∃ n, (BackFrom b.m0 (r n) ∧ ErrorWay r b tb x n) ∨ StopAt r b tb off V eno n ∨ ∃ i c σ program bl m, BuildPlace r b x R M t tb off kp ke i c σ program bl m n

/-- C11.07, Prove, up to the build's start · **Each execution of a legal call comes to a return that keeps the caller's state, to an end with a name, or to the build's start.** -/
def ProveErrorsKeep [Host] : Prop :=
  ∀ r b x R M t tb off Sw S Sc kp ke V eno, ProveRun r b x R M t tb off Sw S Sc kp ke V eno →
    ∃ n, ProveReturned b tb off M t (r n) ∨ StopAt r b tb off V eno n ∨ ∃ i c σ program bl m, BuildPlace r b x R M t tb off kp ke i c σ program bl m n

end

public section

/-- What `start`'s refusal writes: nothing but the status. -/
private theorem refused_written {x : Input} {outp buf : BitVec 64} {cap : Nat} {m : MachineData} (hrate : x.rho < 2 ^ 32) (hbuf : ¬ (cap ≠ 0 ∧ buf.toNat = 0))
    (h : ProverAsm.Model.End.EntryPost (noRun (Block := Unit)) x outp buf cap m) (h4 : status m = 4) : OutputWritten m.dmem outp 0 0 := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, pf, -, he, hmf, hI, hH, hA, hNB, hNL, hS, hE, hV, hw⟩ := h
  dsimp only at hw
  obtain ⟨hst, hout, -⟩ := hw
  cases hs : ProverAsm.Model.End.startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with
  | error s =>
    rw [hs] at hout
    exact hout
  | ok q =>
    rw [hs] at hst hout
    simp only [ProverAsm.Model.End.entryWrites, ite_eq_right (Nat.not_le.2 hrate), ProverAsm.Model.Shim.proveWrites, ite_eq_right hbuf] at hst hout
    by_cases hρ : 1 ≤ x.rho ∧ x.rho ≤ 4
    · simp only [noRun, fault_bytes _ _ _ _ _ hρ] at hout
      exact absurd hout.2.1 (by decide)
    · rw [ProverX64V3Clmul.Shim.CpuProve.proveBytes_rate hρ] at hst
      exact absurd (hst.symm.trans h4) (show ¬ (16 : Nat) = 4 by decide)

section
variable [Host] {b : Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb : BitVec 64} {off : Nat}

/-- The word 0 of `cpu::prove`'s result for an error of the input. -/
private theorem late_tag {V : ExecVocab} {rt : Runtime} {S : Nat} {σ : RtState} {H0 : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program}
    {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)} {ks : ProverAsm.Model.Orch.Blocks} {m : MachineData} {f : MachineState} (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (h : CpuLateReturn V rt S σ H0 x program e ks m f) :
    (e.unconstrainedReads ≠ [] → fieldOf f.data.dmem (reg m .rdi) 0 = errTag 2) ∧ (e.unconstrainedReads = [] → fieldOf f.data.dmem (reg m .rdi) 0 = errTag 3) := by
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _, hE⟩, err, h1, h2⟩ := h
  obtain ⟨-, -, -, rbl, hr, -⟩ := hE
  rw [late_bytes e ks _ _ _ _ hρ, h1] at hr
  rcases h2 with ⟨h, rfl⟩ | ⟨h, -, rfl⟩
  · exact ⟨fun _ ↦ hr.1, fun h' ↦ absurd h' h⟩
  · exact ⟨fun h' ↦ absurd h h', fun _ ↦ hr.1⟩

/-- The words of `cpu::prove`'s result for a fault. -/
private theorem fault_tag {V : ExecVocab} {rt : Runtime} {S : Nat} {σ : RtState} {H0 : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {e : ExecError} {m : MachineData} {f : MachineState}
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (h : CpuFaultReturn Unit V rt S σ H0 x program e m f) :
    fieldOf f.data.dmem (reg m .rdi) 0 < 2 ^ 63 ∧ fieldOf f.data.dmem (reg m .rdi) 3 % 2 ^ 32 = e.fault.code - 32 ∧ fieldOf f.data.dmem (reg m .rdi) 12 % 2 ^ 32 = e.pc := by
  obtain ⟨-, -, _, _, _, _, _, _, _, hE⟩ := h
  obtain ⟨-, -, -, rbl, hr, -⟩ := hE
  rw [fault_bytes e _ _ _ _ hρ] at hr
  exact ⟨hr.1, by rw [hr.2.1, ProverAsm.Model.End.faultIdx, ProverAsm.Model.Shim.faultStatusOf_eq_code], hr.2.2.1⟩

/-- An error that `cpu::prove` gave keeps the caller's state. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.ErrorBack.returned {st : MachineState} (h : ErrorBack b tb off M t x st) : ProveReturned b tb off M t st :=
  let ⟨σ, M', t', k, l⟩ := h.state
  ⟨⟨h.pc, h.rsp⟩, h.saved, h.df, h.same, σ, M', t', k.rt, k.own, k.kept, fun c hc hn ↦ (k.blocks c hc hn).1, l⟩

/-- An error before `cpu::prove`'s call keeps the caller's state. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.EarlyBack.returned {st : MachineState} (h : EarlyBack (Block := Unit) noRun b tb off M x st) : ProveReturned b tb off M t st := by
  obtain ⟨⟨h1, h2, h3, h4, -, h6⟩, σ, t', k1, k2, k3, k4, k5⟩ := h
  refine ⟨⟨h1, h2⟩, ⟨h3.1, fun q hq ↦ h3.2 q fun ho ↦ hq (.inl ho)⟩, h4, fun q hq ↦ h6 q fun h ↦ hq ?_, σ, _, t', k1, fun q hq ↦ (k2 q hq).imp_right .inl, k3, fun c hc _ ↦ k4 c hc, k5⟩
  rcases h with (h | h | h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inr h

/-- **Both halves at one place.** -/
theorem prove_errors {r : Nat → MachineState} {Sw S Sc kp ke : Nat} {V : Seen} {eno : BitVec 64} (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) :
    ∃ n, (ErrorWay r b tb x n ∧ ProveReturned b tb off M t (r n)) ∨ StopAt r b tb off V eno n ∨ ∃ i c σ program bl m, BuildPlace r b x R M t tb off kp ke i c σ program bl m n := by
  obtain ⟨_, _, _, _, _, E⟩ := P.sections
  have hbuf : ¬ (b.cap ≠ 0 ∧ b.buf.toNat = 0) := fun ⟨h1, h2⟩ ↦ (P.legal.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
  have listed : ∀ {n}, ListedStop (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) b tb off (r n) → StopAt r b tb off V eno n := fun h ↦ h.elim .memory .setup
  rcases publication_ends_run (Block := Unit) P.hints P.listed P.more P.entry P.execution P.core P.link E P.execLink P.objects P.library P.profile P.room.1 P.room.2.1 P.room.2.2 ⟨P.legal.hyp.align, P.legal.hyp.df⟩ P.legal P.kept P.valid P.rate
    P.trace P.base P.start P.random P.mask P.tables P.replay with h | ⟨n, h⟩
  swap
  · exact ⟨n, .inr (.inl (.random h))⟩
  cases h with
  | @early i n order started back status =>
    refine ⟨n, .inl ⟨?_, back.returned⟩⟩
    rcases status with h4 | ⟨bad, h16, w⟩
    · exact .refused order started h4 (refused_written P.rate hbuf back.ret.2.2.2.2.1 h4)
    · exact .rate bad h16 w
  | startup stop _ _ => exact ⟨_, .inr (.inl (.memory stop))⟩
  | rate _ bad after =>
    obtain ⟨n, -, back, h16⟩ := after
    refine ⟨n, .inl ⟨?_, back.returned⟩⟩
    cases back.status with
    | rate _ _ w => exact .rate bad h16 w
    | unwritten h | stack h | fault h | after h => exact absurd h bad
  | rateStop _ _ _ stop _ _ => exact ⟨_, .inr (.inl (.memory stop))⟩
  | @called i c σ program bl m at_ taken ends =>
    have hc := at_.entry
    cases ends with
    | layoutStop _ _ _ stop _ _ =>
      obtain ⟨_, _, _, stop⟩ := stop
      exact ⟨_, .inr (.inl (.memory stop.2.1))⟩
    | publishedStop _ _ stop _ _ => exact ⟨_, .inr (.inl (listed stop))⟩
    | stopped _ _ stop _ _ _ => exact ⟨_, .inr (.inl (listed stop))⟩
    | faultStop _ _ _ stop _ _ => exact ⟨_, .inr (.inl (listed stop))⟩
    | @reached z reached _ _ =>
      have whole := reached
      cases reached with
      | built at23 at69 _ order pc _ _ _ ready => exact ⟨_, .inr (.inr ⟨i, c, σ, program, bl, m, at_, taken, at23.order.trans (at69.order.trans order), pc, whole, _, _, _, _, _, ready⟩)⟩
      | large at23 at69 _ order _ _ _ _ _ ret after =>
        obtain ⟨n, hfn, back, h18⟩ := after
        have core : CoreCall r b c z n m := ⟨⟨by have := at23.order; omega, hfn⟩, hc, at_.ret, ret.1, ret.2.1⟩
        refine ⟨n, .inl ⟨?_, back.returned⟩⟩
        obtain ⟨ex, hx⟩ := at69.halts
        have tag := (late_tag taken ret).2 (Array.toList_eq_nil_iff.2 at69.read)
        cases back.status with
        | stack _ _ none _ w => exact .stack core taken ⟨ex, hx⟩ none tag h18 w
        | rate bad => exact absurd taken bad
        | unwritten _ _ h => exact absurd (h.symm.trans h18) (by decide)
        | fault _ fails => exact absurd (hx.symm.trans fails) nofun
        | after _ _ h => exact absurd (h18 ▸ h.1) (by decide)
      | unwritten at23 reads _ order _ _ _ ret after =>
        obtain ⟨n, hfn, back, h17⟩ := after
        have core : CoreCall r b c z n m := ⟨⟨by have := at23.order; omega, hfn⟩, hc, at_.ret, ret.1, ret.2.1⟩
        refine ⟨n, .inl ⟨.unread core taken reads.2 ((late_tag taken ret).1 fun h ↦ reads.1 (Array.toList_eq_nil_iff.1 h)) h17 ?_, back.returned⟩⟩
        cases back.status with
        | unwritten _ _ _ w => exact w
        | rate bad => exact absurd taken bad
        | stack _ _ _ h => exact absurd (h.symm.trans h17) (by decide)
        | @fault pc f s _ _ code h =>
          rw [h17] at h
          subst h
          exact absurd code (by cases f <;> simp [faultStatus])
        | after _ _ h => exact absurd (h17 ▸ h.1) (by decide)
      | @fault _ pc ft e order fails _ allowed exact_ ret _ =>
        obtain ⟨n, hfn, ⟨hs, w⟩, back⟩ := (prove_fault_return (Block := Unit) P.listed P.entry P.link P.objects P.library P.legal taken at_.known ret).along_trace P.trace P.base rfl
        have core : CoreCall r b c z n m := ⟨⟨order, hfn⟩, hc, at_.ret, ret.1, ret.2.1⟩
        refine ⟨n, .inl ⟨.fault core taken ⟨pc, ft, fails⟩ allowed (fault_tag taken ret) hs w, (back ?_).returned⟩⟩
        by_cases hU : x.ReadsUnwritten
        · exact .after taken hU (by rw [hs]; exact ⟨allowed.1, allowed.2.1⟩) w
        · obtain ⟨g1, rfl⟩ := exact_ hU
          exact .fault taken fails g1 hs w

end

theorem prove_errors_classified [Host] : ProveErrorsClassified := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P ↦
  let ⟨n, h⟩ := prove_errors P; ⟨n, h.imp_left fun ⟨h1, h2⟩ ↦ ⟨h2.back, h1⟩⟩

theorem prove_errors_keep [Host] : ProveErrorsKeep := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P ↦
  let ⟨n, h⟩ := prove_errors P; ⟨n, h.imp_left And.right⟩

end

end ProverX64V3Clmul.Shim.ProveJoin

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.prove_errors_classified
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.prove_errors_keep
