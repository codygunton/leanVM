module

public import ProverX64V3Clmul.Execute.ExecOnce.EntryShared
public import ProverX64V3Clmul.Execute.ExecOnce.Steps7
public import ProverAsm.Runtime.SharedAlloc
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the entry to the loop over the parts (492)

`to_loop`: from the entry an early error returns, or the code is at the head of the loop over `Plan::new`'s parts (492),
or at the end of the loop with no part (893), or the run stops. It is `head_run` (0 to 244), the dispatch (244 to 381,
the named interface `PlanDispatch`), and the steps 381 to 492.

`to_loop_shared`: the same from `ExecuteOncePre`, at the runtime that owns the shared memory.

**`PlanDispatch` is open.** `DispTopo.eo_topo`, `DispInit.eo_disp_ends` and `DispKit/ColdHead.lean` prove its first part:
from 244 through the two set-ups to the inline path (371) or the dispatch lock (262). The rest needs the job of
`Plan::new`'s closure (`ExecutePlanClosure0`): its claims allocate, so it is a job of the pool's present contract
(`LocalJob`) with a segment for each call of the allocator.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure Input ValidInput)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.End ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)

@[expose] public section

/-- `Plan::new`'s tasks: a part for each `1024` program counters with hints. -/
def partCount (hs : List (Nat × List RHint)) : Nat := (hs.length + 1023) / 1024

/-- The hints that `Plan::new` counts. -/
def hintCount (nc : Nat) (hs : List (Nat × List RHint)) : Nat := (hmFold nc hs hs.length).2.2

/-- **At the dispatch's end** (381), the ghosts `g`: the function's blocks `bl`, the parts' buffer among them; `M` what the
memory holds of the parts and of the earlier blocks, a fact of the function's blocks and of the entry's areas only; the
first part's capacity is no `None`. `D` are the shared bytes that the dispatch may have changed. -/
structure PlanDone [Host] (k : Nat) (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (M : DataMem → Prop)
    (D : BitVec 64 → Prop) (bl : List Region) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  at' : AtD k c D post (PAft c g bl M) g st
  hints : g 43 = BitVec.ofNat 64 (hintCount nc hs)
  parts : g 49 = BitVec.ofNat 64 (partCount hs)
  buf : partCount hs ≠ 0 → (g 48, 56 * partCount hs) ∈ bl
  held : HeldM c bl M
  cap : ∀ d, M d → partCount hs ≠ 0 → ∃ cap : Nat, WordAt d (g 48) 8 cap ∧ cap < 2 ^ 63

/-- **`Plan::new`'s dispatch** (244 to 381), a named interface: from the state at 244 a stop in `Stp`, or 381 with `M g` of
memory. -/
def PlanDispatch [Host] (Stp : MachineState → Prop) (k : Nat) (c : Call) (nc : Nat) (hs : List (Nat × List RHint))
    (ctrl : BitVec 64) (N : Nat) (tb : BitVec 64) (M : (Nat → BitVec 64) → DataMem → Prop) : Prop :=
  ∀ g st, AtC k c tlsC (PTls c nc hs ctrl N tb) g st → Eventually (step1 Host.exe) (fun st' ↦
    Stp st' ∨ ∃ D bl g', PlanDone k c nc hs (M g') D bl g' st') st

/-- **At the loop over the parts**: at its head on the first part (492), or after it with no part (893). -/
def AtLoop [Host] (k : Nat) (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (M : (Nat → BitVec 64) → DataMem → Prop)
    (st : MachineState) : Prop :=
  ∃ D bl g0, HeldM c bl (M g0) ∧
    ((∃ g, AtD k c D c893 (PNone c g0 bl (M g0) (hintCount nc hs) (partCount hs)) g st) ∨
      ∃ g, AtD k c D lp79 (PLp0 c g0 bl (M g0) (hintCount nc hs) (partCount hs)) g st)

end

public section

variable [Host] {Stp : MachineState → Prop} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)}
  {ctrl : BitVec 64} {N : Nat} {tb : BitVec 64} {M : (Nat → BitVec 64) → DataMem → Prop}

/-- **From the dispatch's end to the loop** (381 to 492). -/
theorem done_loop (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hmal : MallocSpec c.rt c.S)
    (hK : 4 * hintCount nc hs ≤ 2 ^ 63 - 4) (hT : hs.length < 2 ^ 63) {D : BitVec 64 → Prop} {bl : List Region}
    {g : Nat → BitVec 64} {st : MachineState} (h : PlanDone k c nc hs (M g) D bl g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtLoop k c nc hs M st' ∨ AllocAbort st') st := by
  refine (post_p451 hp he hl hmal h.hints hK h.held h.at').bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  exact (p451_lp79 hp he hl h.parts (by unfold partCount; omega) h.buf h.held h.cap h1).mono fun _ h2 ↦
    .inl ⟨D, bl, g, h.held, h2⟩

/-- **From the entry to the loop over the parts**, or an early error's return, or a stop. -/
theorem to_loop (hStp : ∀ st, AtAllocFailure st → Stp st) (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc hs.length)
    (he2 : Entry2 c nc hs ctrl N) (hl : EoLabs c) (hidx : TlsIdx c) (hK : 4 * hintCount nc hs ≤ 2 ^ 63 - 4)
    (hT : hs.length < 2 ^ 63) (hbcmp : BcmpSpec c.S) (hdk : DfKept) (hfmt : TwiceFormatSpec c.rt c.S)
    (hnew : ExecErrorNewAllocSpec c.rt c.S) (hcal : CallocSpec c.rt c.S) (hmal : MallocSpec c.rt c.S)
    (htls : TlsGetAddrSpec c.rt c.S tb) (hplt : PltJmp "__tls_get_addr") (hdisp : PlanDispatch Stp k c nc hs ctrl N tb M) :
    Eventually (step1 Host.exe) (fun st ↦ AtLoop k c nc hs M st ∨ EarlyErr c st ∨ Stp st) ⟨c.m0, Host.addrOf k⟩ := by
  refine (head_run hp he he1 he2 hidx hbcmp hdk hfmt hnew hcal hmal htls hplt).bind fun s1 h ↦ ?_
  rcases h with ⟨g, h⟩ | h | h
  rotate_left
  · exact .done _ (.inr (.inl h))
  · exact .done _ (.inr (.inr (hStp _ h.alloc)))
  refine (hdisp g s1 h).bind fun s2 h ↦ ?_
  rcases h with h | ⟨D, bl, g', h⟩
  · exact .done _ (.inr (.inr h))
  · exact (done_loop hp he hl hmal hK hT h).mono fun _ h ↦ h.imp_right fun h ↦ .inr (hStp _ h.1)

/-- **From the shared contract's precondition to the loop over the parts.** -/
theorem to_loop_shared {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr}
    {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {seg : Bool} (hStp : ∀ st, AtAllocFailure st → Stp st) (hp : Placed code k)
    (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m) (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x)
    (hC : OnceConsts Z σ0 m0) (hP : ProgramLaws PR) (hN : NameLaw PR)
    (hl : EoLabs (onceCall V rt S σ H program m)) (hbcmp : BcmpSpec S) (hdk : DfKept)
    (hfmt : TwiceFormatSpec (plainRt rt V.Sh) S) (hnew : ExecErrorNewAllocSpec (plainRt rt V.Sh) S) (hcal : CallocSpec rt S)
    (hmal : MallocSpec rt S) (htls : TlsGetAddrSpec rt S tb) (hplt : PltJmp "__tls_get_addr")
    (hdisp : ∀ ctrl N, PlanDispatch Stp k (onceCall V rt S σ H program m) program.decoded.prog.length
      program.decoded.hints ctrl N tb M) :
    Eventually (step1 Host.exe) (fun st ↦
      AtLoop k (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints M st ∨
        EarlyErr (onceCall V rt S σ H program m) st ∨ Stp st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨he, he1, hidx, ctrl, N, he2⟩ := entry_of_shared h hsp hv hC hP hN
  have hF := hsp.fits hv
  exact to_loop (c := onceCall V rt S σ H program m) hStp hp he he1 he2 hl hidx (hmFold_fits (by
    refine Nat.lt_of_le_of_lt (m := ProverAsm.Model.Execute.noMark) ?_ (by decide)
    simpa [ProverAsm.Model.Shim.Decoded.compiled] using hF.good.count)) (by
    have h1 := hF.size
    have h2 := hF.entries
    omega) hbcmp hdk hfmt hnew (hcal.plain V.Sh) (hmal.plain V.Sh) (htls.plain V.Sh) hplt
    (hdisp ctrl N)

end

#guard_axioms to_loop
#guard_axioms to_loop_shared

end ProverX64V3Clmul.Execute.ExecOnce
