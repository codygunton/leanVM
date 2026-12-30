module

public import ProverX64V3Clmul.Execute.ExecOnce.CalleesOff
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationProgram
public import ProverX64V3Clmul.Shim.OwnExits
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.RowsTrace
import ProverAsm.Heavy

/-!
# The first arrivals at 23, 69 and 118 or 112, from one new clause on the library (x86-64)

**HELD: `LibraryOff` is not approved** (`LibraryOff.lean`): while it serves a call, the library executes no instruction of `cpu::prove`, of `cpu::prove_execution` or of their caller, and passes no stop entry.

**`call_first`**: the published run of `call_publication`, and the places 23, 69 and 118 or 112 are first arrivals among all states of `r`, those inside the calls of `execute_with`, `memcpy` and `layout_of` among them (`FirstArrivals`): before 23 no state is at the call's return address, at 23, at a stop entry or at an entry of a failed
allocation; before 69 none is at 69, at the return address, at 67 of `cpu::prove`, at such an entry; before 118 or 112 none is at these two, at the return address, at 67, at such an entry. So no call returns early, and none passes an exit. Else `r` comes to a listed stop with no published run before it.

**`publication_first`**: the same for each call of `cpu::prove` that Prove makes on `r` (`ProveCall`). It stands beside `publication_own_each`, which needs no such clause.

**`program_first`**: the same for a Rust caller's call, where the return address is an instruction of a function `F` beside all these bodies.

The other premise on the loaded program is `LabelsAlone stopLabels`: no other label is at the address of a stop entry.

The ends of the setups are any stop entry in the call that `r` makes (`TopoOwn`, `PoolOwn`): no premise on a new thread's start (`SpawnExternal`) or on the number of threads comes in. `drain`, `Once::call` and the two setups are code of the pinned file: `LibraryOff` has their contracts, as `RuntimeContracts` does.

**Not said**: the pc of a worker. The states are the calling thread's.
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
open ProverX64V3Clmul.DispKit (Along first_unless InBody Passed RetOff Runs SetupStopOf SetupsEnd TopoOwn PoolOwn OrOff Trace clear23 clear69 clear118 clear_of off_site retOff_prove site_in siteOk stopLabels stops23 stops69 stops118 OnTo23 OnTo69 OnTo118)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim (cpuProveLabel)


@[expose] public section

/-- **What `r` came to from its place `c` on, with first arrivals**: as `CallPublication`, and `arrivals`: 23, 69 and 118 or 112 (or the stop inside `layout_of`) are the first arrivals of `r`. -/
inductive CallFirst [Host] (r : Nat → MachineState) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop) (Et Ep : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) : Prop
  | published {p d z : Nat} (run : PublishedAt r Block N Ly kp ke b tb off x σ program bl m c p d z) (arrivals : FirstArrivals r kp ke m c p d z)
  | stopped {n : Nat} (order : c ≤ n) (stop : ListedStop Et Ep b tb off (r n)) (first : ∀ j, c ≤ j → j < n → ¬ ListedStop Et Ep b tb off (r j)) (before : ∀ p d z, PublishedAt r Block N Ly kp ke b tb off x σ program bl m c p d z → FirstArrivals r kp ke m c p d z → n < z)

end

private theorem exits_site : siteOk ProverX64V3Clmul.Prove.CpuProve.code 23 = true ∧ siteOk ProverX64V3Clmul.Prove.CpuProve.code 67 = true ∧ siteOk ProverX64V3Clmul.Prove.CpuProveExecution.code 69 = true ∧ siteOk ProverX64V3Clmul.Prove.CpuProveExecution.code 112 = true ∧
    siteOk ProverX64V3Clmul.Prove.CpuProveExecution.code 118 = true ∧ siteOk ProverX64V3Clmul.Prove.LeanvmProverProve.code 75 = true := by heavy_decide

private theorem code_lens : 67 ≤ ProverX64V3Clmul.Prove.CpuProve.code.length ∧ 112 ≤ ProverX64V3Clmul.Prove.CpuProveExecution.code.length := by heavy_decide

public section

section
variable [H : Host] {fs : List (Nat × List Directive)} {F : List Directive} {k i kp ke c p d z : Nat} {r : Nat → MachineState} {m : MachineData}

private theorem fns_site (h : siteOk F i = true) (hF : Placed F k) (hm : (k, F) ∈ fs) : InFns fs (Host.addrOf (k + i)) :=
  let ⟨p, _, _, h1, h2, h3⟩ := site_in h hF
  ⟨_, hm, p, h1, h2, h3⟩

/-- An execution whose states come from `s0` passes the steps of `OffStep`, and none of them starts at a closed address. -/
theorem passed_off {s0 : MachineState} {ls : List Label} (hr : Trace r) (hrun : ∀ n, c ≤ n → Runs Host.exe s0 (r n)) : Passed r c (fun q ↦ ¬ Closed fs ls q) (OffStep s0 fs ls) := fun i hi P h ↦ by
  obtain ⟨h1, h2⟩ := h.resolve_left fun h ↦ h (hrun i hi)
  refine ⟨((hr i).resolve_right fun h' ↦ h'.1 ⟨_, h2⟩).2 P h2, fun hc ↦ h1 fun k _ e _ ↦ ?_⟩
  unfold AtBad
  rwa [e]

/-- **The three first arrivals**, where each state on the way is in the functions' own code or at no closed address. -/
theorem first_arrivals (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hown : (kp, ProverX64V3Clmul.Prove.CpuProve.code) ∈ fs ∧ (ke, ProverX64V3Clmul.Prove.CpuProveExecution.code) ∈ fs)
    (hs : LabelsAlone stopLabels) (ha : InFns fs (retOf m)) (hra : RetOff kp ke (retOf m)) (h : PassedWay r kp ke (fun q ↦ ¬ Closed fs stopLabels q) c p d z) : FirstArrivals r kp ke m c p d z := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := exits_site
  have a1 := fns_site e1 hkp hown.1
  have a2 := fns_site e2 hkp hown.1
  have a3 := fns_site e3 hke hown.2
  have a4 := fns_site e4 hke hown.2
  have a5 := fns_site e5 hke hown.2
  have key : ∀ {On : Int64 → Prop} {exits : List Int64} {i j : Nat}, Along r (fun q ↦ On q ∨ ¬ Closed fs stopLabels q) i j → (∀ q ∈ exits, ¬ On q) → (∀ q, On q → ∀ l ∈ stopLabels, q ≠ Kraken.label! l) → (∀ q ∈ exits, InFns fs q) → FirstArrival r exits i j :=
    fun h h1 h2 h3 k hk hj ↦ (h k hk hj).elim (fun ho ↦ clear_of (fun hx ↦ h1 _ hx ho) (h2 _ ho)) fun hc ↦ clear_of (fun hx ↦ hc (.inl (h3 _ hx))) fun l hl e ↦ hc (.inr ⟨l, hl, e⟩)
  refine ⟨key h.1 (clear23 hra) (stops23 hkp hs) ?_, key h.2.1 (clear69 hkp hke hra) (stops69 hkp hke hs) ?_, key h.2.2 (clear118 hkp hke hra) (stops118 hke hs) ?_⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  · exact ⟨ha, a1⟩
  · exact ⟨a3, ha, a2⟩
  · exact ⟨a5, a4, ha, a2⟩

end

variable [H : Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type} {fs : List (Nat × List Directive)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : LeanVM.Semantics.Execution x.prog} {Et Ep : MachineState → Prop}

/-- The two setups at the masked host, from the library's clause. -/
private theorem setups_off {So : Nat} {r : Nat → MachineState} (hr : Trace r) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryOff fs stopLabels b.rt b.rt.budget Sw tb off) :
    @SetupsEnd (H.mask (AtBad (Closed fs stopLabels))) (OrOff (TopoOwn r b.rt tb) r) (OrOff (PoolOwn r b.rt tb off) r) b.rt tb off :=
  setupsEnd_off hr B.df (fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := contracts_up B.contracts.1 hS; exact h)
    (fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := contracts_up B.contracts.1 hS; exact h)
    (fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := @contracts_up (H.mask (AtBad (Closed fs stopLabels))) _ _ _ _ _ _ lib.contracts.1 hS; exact h)
    fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := @contracts_up (H.mask (AtBad (Closed fs stopLabels))) _ _ _ _ _ _ lib.contracts.1 hS; exact h

/-- **From a call of `cpu::prove` in one given execution to the published run and on, with first arrivals** (see the module's docstring). NOT APPROVED: the premise `lib`. -/
theorem call_first
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. NOT APPROVED: `lib`, a new clause on the library: it steps neither in the functions `fs` nor at a stop entry. `hs`: no other label of the loaded program is at the address of a stop entry.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hfs : Shuts fs) (hown : (kp, ProverX64V3Clmul.Prove.CpuProve.code) ∈ fs ∧ (ke, ProverX64V3Clmul.Prove.CpuProveExecution.code) ∈ fs) (hs : LabelsAlone stopLabels) (lib : LibraryOff fs stopLabels b.rt b.rt.budget Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution.
    {r : Nat → MachineState} (hr : Trace r)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex)
    -- The call of `cpu::prove` at the place `c`, on the way from the entry `b`.
    {c : Nat} (hrun : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n))
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (htab : TablesBuilt m.dmem) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩)
    -- Only where the pool is not set up at the call, at the host with `fs` and the stop entries masked: the ends of the two setups that are allowed, `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. `setupsEnd_off` gives them.
    (hN : PoolUninit m.dmem → @SetupsEnd (H.mask (AtBad (Closed fs stopLabels))) (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The return address of the call is in one of the functions `fs`, and not on the two functions' stretches.
    (ha : InFns fs (retOf m)) (hra : RetOff kp ke (retOf m)) :
    CallFirst r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c := by
  rcases publish_places (Block := Block) hke hkp (runCode hl hm hke).layout.code L B.df (Nat.le_trans (by omega) B.build) hv hρ hr (passed_off hr hrun) hex A hap htab hc
      fun _ _ _ ↦ callees_off hf hl hm hke L E B hfs hs lib h1 h2 h3 hv hρ ⟨b.m0, Host.addrOf b.k⟩ A hap hld hN with ⟨p, d, z, h, hw⟩ | ⟨n, hcn, h⟩
  · exact .published h (first_arrivals hkp hke hown hs ha hra hw)
  · rcases first_unless (S := fun j ↦ ListedStop Et Ep b tb off (r j)) (A := fun z ↦ ∃ p d, PublishedAt r Block PagesOf (LayoutStop r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c p d z ∧ FirstArrivals r kp ke m c p d z) hcn (listed_on h) with ⟨z, ⟨p, d, h1, h2⟩, -⟩ | ⟨n, h1, h2, h3, h4⟩
    · exact .published h1 h2
    · exact .stopped h1 h2 h3 fun p d z h5 h6 ↦ h4 z ⟨p, d, h5, h6⟩

/-- **The first arrivals for each call of `cpu::prove` that Prove makes on `r`** (`ProveCall`, as `called` of `PublicationOwn` names it). Any stop entry inside a setup is allowed as its end. NOT APPROVED: the premise `lib`. -/
theorem publication_first {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. NOT APPROVED: `lib`, a new clause on the library: it steps neither in Prove, `cpu::prove` and `cpu::prove_execution` nor at a stop entry. `hs`: no other label of the loaded program is at the address of a stop entry.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hs : LabelsAlone stopLabels)
    (lib : LibraryOff [(b.k, ProverX64V3Clmul.Prove.LeanvmProverProve.code), (kp, ProverX64V3Clmul.Prove.CpuProve.code), (ke, ProverX64V3Clmul.Prove.CpuProveExecution.code)] stopLabels b.rt b.rt.budget Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry, on which Prove calls `cpu::prove` at the place `c`.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) {i c : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (hc : ProveCall r b tb off M t x i c σ program bl m)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex) :
    CallFirst r Block PagesOf (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c :=
  call_first hf hl hm hke hkp L E B (shuts_prove hp hkp hke) ⟨by simp, by simp⟩ hs lib h1 h2 h3 hv hρ hr hex (fun n _ ↦ h0 ▸ hr.runs (Nat.zero_le n)) hc.call hc.apart hc.loaded hc.tables hc.entry (fun _ ↦ setups_off hr B lib)
    (hc.ret ▸ fns_site exits_site.2.2.2.2.2 hp List.mem_cons_self) (hc.ret ▸ retOff_prove hkp hke hp)

/-- An instruction of a function beside our two functions is not on their stretches. -/
theorem retOff_caller {F : List Directive} {kq : Nat} {a : Int64} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (he : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hF : Placed F kq)
    (h : apart ProverX64V3Clmul.Prove.CpuProve.code F = true ∧ apart ProverX64V3Clmul.Prove.CpuProveExecution.code F = true) (ha : InFns [(kq, F)] a) : RetOff kp ke a := by
  obtain ⟨G, hG, j, hj, hz, rfl⟩ := ha
  obtain rfl := List.mem_singleton.1 hG
  exact ⟨fun ⟨i, hi, hz', e⟩ ↦ off_of_apart hp hF h.1 hj i (Nat.lt_of_lt_of_le hi code_lens.1) (addr_unique hz' hz e.symm), fun ⟨i, hi, hz', e⟩ ↦ off_of_apart he hF h.2 hj i (Nat.lt_of_lt_of_le hi code_lens.2) (addr_unique hz' hz e.symm)⟩

/-- **The first arrivals for a Rust caller's call of `cpu::prove`**, from `cpu::prove`'s entry on. Any stop entry inside a setup is allowed as its end. NOT APPROVED: the premise `lib`. -/
theorem program_first {F : List Directive} {kq : Nat} {rt : Runtime} {T : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. NOT APPROVED: `lib`, a new clause on the library: it steps neither in the caller `F`, `cpu::prove` and `cpu::prove_execution` nor at a stop entry. `hs`: no other label of the loaded program is at the address of a stop entry.
    (B : ProveLibrary rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off)
    (hs : LabelsAlone stopLabels) (lib : LibraryOff [(kq, F), (kp, ProverX64V3Clmul.Prove.CpuProve.code), (ke, ProverX64V3Clmul.Prove.CpuProveExecution.code)] stopLabels rt rt.budget Sw tb off)
    -- The caller: the function `F`, beside the bodies of the calls and beside our two functions; the return address of the call is one of its instructions.
    (hF : Placed F kq) (hb : callBodies.all (apart · F) = true) (hb' : apart ProverX64V3Clmul.Prove.CpuProve.code F = true ∧ apart ProverX64V3Clmul.Prove.CpuProveExecution.code F = true)
    (hret : InFns [(kq, F)] (retOf m))
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- `r` is one execution from `cpu::prove`'s entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex) :
    CallFirst r Block PagesOf (TopoOwn r rt tb) (PoolOwn r rt tb off) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off x σ program bl m 0 := by
  have hfs : Shuts [(kq, F), (kp, ProverX64V3Clmul.Prove.CpuProve.code), (ke, ProverX64V3Clmul.Prove.CpuProveExecution.code)] := (shuts_own hkp hke).cons hF hb
  exact call_first (b := progCtx kp rt T σ m) (Hm := fun _ ↦ H) hf hl hm hke hkp L E B hfs ⟨by simp, by simp⟩ hs lib h1 h2 h3 hv hρ hr hex (fun n _ ↦ (show r 0 = ⟨(progCtx kp rt T σ m).m0, Host.addrOf (progCtx kp rt T σ m).k⟩ from h0) ▸ hr.runs (Nat.zero_le n)) (I.atProve hM kp) I.apart I.loaded I.tables
    (h0.trans (by rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl])) (fun _ ↦ setups_off (b := progCtx kp rt T σ m) hr B lib)
    (hret.imp fun _ h ↦ ⟨List.mem_cons.2 (.inl (List.mem_singleton.1 h.1)), h.2⟩) (retOff_caller hkp hke hF hb' hret)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_first
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_first
