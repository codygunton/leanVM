module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishLegs
public import ProverX64V3Clmul.Shim.OwnLegs
import ProverAsm.Heavy

/-!
# From a call of `cpu::prove` in one given execution to the published run, and the way to it (x86-64)

**`call_publication`**: the execution `r` (`Trace`) is at `cpu::prove`'s entry at its place `c`, with what a caller owes there; the input is valid, its hints fit, the rate is 1 to 4 and the statement's executor halts. From `c` on `r` comes to the published run and on (`CallPublication`), or to a listed stop. The caller is any: Prove, or a Rust caller with the
program in memory.

The places `c ≤ p ≤ d ≤ z` of `r` are the call, 23 with the published run, 69 of `prove_execution` with it, and 118 with the build's arguments or 112 with the range error; and three clauses say how `r` went from one to the next (`Own`):

- from `cpu::prove`'s entry to 23, each state is at an instruction of `cpu::prove` before 23, or between the entry of `execute_with` and a return of it to 23;
- from 23 to 69, each state is at an instruction of `cpu::prove` before 67 or of `prove_execution` before 69, or between the entry of `memcpy` and a return of it to 31;
- from 69 to 118 or 112, each state is at an instruction of `prove_execution` before 112, or between the entry of `layout_of` and a return of it to 104. If the run stops inside `layout_of`, there is no such clause for the stop.

So outside these three intervals no state before `p`, `d` or `z` is at the target's address (`not_inBody`), and none is at a return of `cpu::prove` or of `prove_execution`, which are later in their code.

**The number of pages** is a parameter of `CallPublication` (`N`). The theorem is for `PagesOf`: the serial run's number, or one more if its cells fill their last page. `PagesExact` is the other form: the serial run's number alone. No theorem here has it.

**Not said**: anything of the addresses inside one of the three intervals. A callee's contract says that the call comes to a return where its postcondition holds. It does not say which addresses the callee runs through, nor that this return is its first one. For 23 an earlier return is the target itself.
So this is not the first arrival among all states of `r`. `FirstArrivals` is the text of that, a definition that no theorem here has. What follows 118 and 112. Anything of an input on which the executor does not halt.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Prove.Handoff (ProgramPowersAt LayoutOwn)
open ProverAsm.Contract.Layout (LayoutOfFragErr TablesBuilt proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Own OnTo23 OnTo69 OnTo118 bodyStep along_body callsIn_body OrOff Runs SetupStopOf SetupsEnd Trace)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim (cpuProveLabel)


@[expose] public section

/-- **A listed stop on the way to the published run**: a failed allocation, or an end inside a setup of `TOPOLOGY` (`Et`) or `POOL` (`Ep`) of the call of Prove from `b`. -/
def ListedStop [Host] (Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (q : MachineState) : Prop := AllocAbort q ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q

/-- The other form for the number of pages: exactly the serial run's. **No theorem has it.** By reading, it does not hold where the cells fill their last page. -/
def PagesExact {Block : Type} (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)) (P : Nat) : Prop := P = e.mem.pages

/-- **What the execution `r` came to from its place `c` on, where it calls `cpu::prove` with the state `m`**, on the program `program` in the blocks `bl` with the runtime at `σ`. All states are named by their places in `r`.

- `published`: 23 at `p` with the published run, 69 of `prove_execution` at `d` with it, and at `z` 118 with the build's arguments or 112 with the range error. `own23`, `own69` and `own` say how `r` went from one to the next. Or the call of `layout_of` ended in `Ly`: then nothing is said of the way from 69. `clean`: no state from `c` to `z` is a
  failed allocation or an end of a setup;
- `stopped`: the first state from `c` on that is a failed allocation or an end inside a setup. Nothing is said of 23 before it. -/
inductive CallPublication [Host] (r : Nat → MachineState) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop) (Et Ep : MachineState → Prop) (Ly : MachineData → MachineState → Prop) (kp ke : Nat)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) : Prop
  | published {p d z : Nat} {σO σL : RtState} {HO HL : BitVec 64 → Prop} {ebl kbl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {P : Nat} (order : c ≤ p ∧ p ≤ d ∧ d ≤ z)
      (powers : ProgramPowersAt σ m.dmem) (serial : ∃ m1, SerialRun x program m1 y es) (pages : N (serialExec (Block := Block) program y es) P)
      (at23 : AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO (r p))
      (own23 : Own r (OnTo23 kp) (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) c p) (pc69 : (r d).pc = Host.addrOf (ke + 69))
      (at69 : AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL (r d).data)
      (own69 : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d)
      (end_ : ((((r z).pc = Host.addrOf (ke + 118) ∧ ∃ σB a, EntryImage.AtBuildStart b.rt tb off (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL (r d).data σB HL a (r z).data) ∨
          ((r z).pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc (r d).data (r z).data)) ∧ Own r (OnTo118 ke) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) d z) ∨ Ly (r d).data (r z))
      (clean : ∀ j, c ≤ j → j < z → ¬ ListedStop Et Ep b tb off (r j))
  | stopped {n : Nat} (order : c ≤ n) (stop : ListedStop Et Ep b tb off (r n)) (first : ∀ j, c ≤ j → j < n → ¬ ListedStop Et Ep b tb off (r j))

/-- **The first arrival of `r` at `z` from `c`**: no state between is at an address of `exits` or at a stop entry, a call's own states among them. **This is a text, not a theorem**: for a place after a call it needs the addresses that the call runs through. -/
def FirstArrival [Host] (r : Nat → MachineState) (exits : List Int64) (c z : Nat) : Prop := ∀ j, c ≤ j → j < z → (r j).pc ∉ exits ∧ ¬ AtStop (r j) ∧ ¬ ProverAsm.Statement.AtAllocFailure (r j)

/-- **The three first arrivals that the text of the publication asks for**: 23 at `p` from `cpu::prove`'s entry `c`, 69 at `d` from there, and 118 or 112 at `z` from there. `m`: the state at `c`, whose return address is Prove's. No theorem here has it. -/
def FirstArrivals [Host] (r : Nat → MachineState) (kp ke : Nat) (m : MachineData) (c p d z : Nat) : Prop :=
  FirstArrival r [retOf m, Host.addrOf (kp + 23)] c p ∧ FirstArrival r [Host.addrOf (ke + 69), retOf m, Host.addrOf (kp + 67)] p d ∧
    FirstArrival r [Host.addrOf (ke + 118), Host.addrOf (ke + 112), retOf m, Host.addrOf (kp + 67)] d z

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : LeanVM.Semantics.Execution x.prog} {Et Ep : MachineState → Prop}

/-- The three stretches by the functions' own steps. -/
theorem legSteps_body {m : MachineData} {Stp : MachineState → Prop} {Ly : MachineData → MachineState → Prop} (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hdk : NativeRustcX64.DfKept) (hρ : 1 ≤ (reg m .r9).toNat ∧ (reg m .r9).toNat ≤ 4) :
    LegSteps kp ke m (bodyStep (OnTo23 kp) (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) Stp) (bodyStep (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) fun _ ↦ False) (fun d ↦ bodyStep (OnTo118 ke) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) (Ly d)) Stp Ly :=
  { entry := ProverX64V3Clmul.DispKit.entry_body hkp hρ
    executor := callsIn_body fun _ h ↦ h
    afterExec := ProverX64V3Clmul.DispKit.afterExec_body hkp
    afterCopy := ProverX64V3Clmul.DispKit.afterCopy_body hkp
    okRun := ProverX64V3Clmul.DispKit.okRun_body hkp
    copy := callsIn_body fun _ h ↦ h
    head := fun h hu ↦ ProverX64V3Clmul.DispKit.head_body hke hdk h hu
    layoutStart := fun _ h ↦ ProverX64V3Clmul.DispKit.c0_body hke h
    layoutEnd := fun _ ↦ ProverX64V3Clmul.DispKit.cL_body hke
    layout := fun _ ↦ callsIn_body fun _ h ↦ h }

/-- **From a call of `cpu::prove` in one given execution to the published run and on, outside the calls.** -/
theorem call_publication
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution.
    {r : Nat → MachineState} (hr : Trace r)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. `setupsEnd_run` gives them with no premise, `setupsEnd_known` with named ends for `POOL`.
    (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex)
    -- The call of `cpu::prove` at the place `c`, on the way from the entry `b`.
    {c : Nat} (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n))
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (htab : TablesBuilt m.dmem) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩) :
    CallPublication r Block PagesOf Et Ep (LayoutOwn r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c := by
  -- the first listed stop from the call on
  have stop : ∀ {n}, c ≤ n → ListedStop Et Ep b tb off (r n) → CallPublication r Block PagesOf Et Ep (LayoutOwn r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c := fun {n} hcn h ↦ by
    classical
    have hx : ∃ j, c ≤ j ∧ ListedStop Et Ep b tb off (r j) := ⟨n, hcn, h⟩
    exact .stopped (Nat.find_spec hx).1 (Nat.find_spec hx).2 fun j hj hlt h ↦ Nat.find_min hx hlt ⟨hj, h⟩
  have named : ∀ {n}, c ≤ n → ((AllocAbort (r n) ∨ SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (r n)) ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n)) → CallPublication r Block PagesOf Et Ep (LayoutOwn r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c := fun {n} hcn h ↦
    stop hcn ((h.resolve_right fun h ↦ h (hs n hcn)).imp_right fun h ↦
      h.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.1.on, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.1.on, h.2⟩)
  obtain ⟨y, es, hrate, hpow0, hser, hrun⟩ := publish_legs (Block := Block) hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ hr ⟨b.m0, Host.addrOf b.k⟩ hN hex A hap hld htab
  obtain ⟨p, hcp, h | h⟩ := along_body (hrun (legSteps_body hkp hke B.df (hrate ▸ hρ))) hr hc
  swap
  · exact named hcp h
  obtain ⟨h | ⟨P, hP, ebl, kbl, σO, HO, h23, h⟩, o23⟩ := h
  · exact named hcp h
  obtain ⟨d, hpd, h | h⟩ := along_body h hr rfl
  swap
  · exact h.elim
  obtain ⟨⟨hpc69, σL, HL, h69, h⟩, o69⟩ := h
  obtain ⟨z, hdz, h⟩ := along_body h hr rfl
  by_cases hcl : ∃ j, c ≤ j ∧ j < z ∧ ListedStop Et Ep b tb off (r j)
  · obtain ⟨j, h1, -, h⟩ := hcl
    exact stop h1 h
  refine .published ⟨hcp, hpd, hdz⟩ hpow0 hser hP h23 o23 hpc69 h69 o69 ?_ fun j h1 h2 h ↦ hcl ⟨j, h1, h2, h⟩
  rcases h with ⟨h | h | h, o⟩ | h
  · exact .inl ⟨.inl h, o⟩
  · exact .inl ⟨.inr h, o⟩
  · exact .inr h.on
  · exact .inr h.on


end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_publication
