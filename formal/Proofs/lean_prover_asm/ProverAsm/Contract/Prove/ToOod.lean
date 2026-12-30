module

public import ProverAsm.Contract.Prove.SharedBase
public import ProverAsm.Contract.Prove.EndLink
public import ProverAsm.Contract.Prove.RunPlaced
public import ProverAsm.Contract.Prove.RunSizesOf
public import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Heavy

/-!
# `prove_execution` from its entry to the end of `ood_sample` (3748)

One theorem for each part of the way, for a pool that is set up at the entry and for one that is not (`PoolGiven`):

- `prove_execution_to_build`: to the build's end (2656), where the commitment starts (`Built2656`). A process with no
pool at the entry has one there: the build sets it up.
- `prove_execution_to_ood`: on to 3748.
- `prove_execution_to_ood_shared`: from the entry in `cpu::prove`'s run, whether or not the pool is set up there.

**The ends.** At 3748 the committed message is the witness of the build of this run (`OodOf`, `BuiltFrom`). Beside it a
run may end at an error exit before the build (`FrontErr`) or at a stop, which `ProveStop` has by its stage.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt)
open ProverAsm.Commit.X64.Keep (ImageSource jobStack commitStack)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs)
open ProverX64V3Clmul.Runtime (holeRt)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run)
open LeanVM LeanVM.Prover LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction

@[expose] public section

/-- **`ProveStop` for any causes `Lc` of a stop in `layout_of`.** **The stops of the run from the entry `mx`** (the state `s`), by their stage. `B` says what a state at 2656 has.

- `layout`: a stop inside the call of `layout_of` that a possible run makes from a state `d` at 69
(`LayoutStopOf Lc`), with `S` bytes of stack for it. Its cause is in `Lc`.
- `build`: from 118 to 2656, only a failed `Vec` allocation, or a stop inside the pool's setup that a possible run calls.
- `commit`: a stop after the build, from a state at 2656 with `B`. The contracts of the commitment and of `ood_sample`
say no more of it. -/
inductive ProveStopOf [Host] (Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds) (rt : Runtime) (S Si : Nat) (tb : BitVec 64) (off k : Nat) (B : MachineData → Prop)
    (mx : MachineData) (st : MachineState) : Prop
  | layout (d : MachineData) (runs : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩) (h69 : At69 mx d)
      (stop : LayoutStopOf Lc rt S k d st)
  | build (m1 : MachineData) (runs : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨m1, Host.addrOf (k + 118)⟩)
      (stop : ColdEndStop (holeRt rt m1.dmem) Si tb off ⟨m1, Host.addrOf (k + 118)⟩ st)
  | commit (m2 : MachineData) (built : B m2) (stop : AtStop st)

/-- **The stops of the run from the entry `mx`** (the state `s`), by their stage. `B` says what a state at 2656 has.

- `layout`: a stop that a run from a state `d` at 69 reaches inside its call of `layout_of` (`LayoutStopIn`), with `S`
bytes of stack for it. Its contract says no more of it.
- `build`: from 118 to 2656, only a failed `Vec` allocation, or a stop inside the pool's setup that a possible run calls.
- `commit`: a stop after the build, from a state at 2656 with `B`. The contracts of the commitment and of `ood_sample`
say no more of it. -/
inductive ProveStop [Host] (rt : Runtime) (S Si : Nat) (tb : BitVec 64) (off k : Nat) (B : MachineData → Prop)
    (mx : MachineData) (st : MachineState) : Prop
  | layout (d : MachineData) (runs : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩) (h69 : At69 mx d)
      (stop : LayoutStopIn rt S k d st)
  | build (m1 : MachineData) (runs : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨m1, Host.addrOf (k + 118)⟩)
      (stop : ColdEndStop (holeRt rt m1.dmem) Si tb off ⟨m1, Host.addrOf (k + 118)⟩ st)
  | commit (m2 : MachineData) (built : B m2) (stop : AtStop st)

/-- `ProveStopOf` gives `ProveStop`. -/
theorem ProveStopOf.main [Host] {rt : Runtime} {S Si : Nat} {tb : BitVec 64} {off k : Nat} {B : MachineData → Prop}
    {mx : MachineData} {st : MachineState} (h : ProveStopOf ProverAsm.Contract.Prove.EntryImage.LayoutCause rt S Si tb off k B mx st) :
    ProveStop rt S Si tb off k B mx st := by
  cases h with
  | layout d runs h69 stop => exact .layout d runs h69 stop
  | build m1 runs stop => exact .build m1 runs stop
  | commit m2 built stop => exact .commit m2 built stop

/-- **What the build leaves at 2656**, in the state `m2`, for the run `e` from the entry `mx`: `a` is this run's
arguments of the build at 118 (`m1`), and the witness `W` that `EndAt` has is what the model's build makes of `a`. The
message at 2656 is `W.q`. The names with a prime are the pool's there: with a pool at the entry (`cold = none`) it is
that one, and only the scratches' lines can differ. -/
structure BuiltFrom [Host] (cold : Option Nat) (rt : Runtime) (H : HoldSet) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (off : Nat) (sc : Scratches) {Block : Type}
    (e : Execution (EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program) (ks : Blocks)
    (iv pi : LeanVM.Protocol.Digest256) (mx : MachineData) (a : BuildArgs) (σ1 : RtState) (m1 : MachineData)
    (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches)
    (W : ProverAsm.Model.Witness.Columns.StackWitness) (Q : BitVec 64 × BitVec 64) (m2 : MachineData) : Prop where
  front : ∃ d, At118At cold rt H mx S σ T pool wp cell tb sc mx d σ1 m1
  args : ∃ g buf cap L inputs, a = argsOf e g program ks buf cap L inputs
  atEnd : EndAt rt S σ1 σ' T' pool' wp' tb off sc' a W Q iv pi (reg mx .r8) []
    (traceBlocks m2.dmem (frameAt m2 536)) m1 m2
  trace : TraceEnd S σ' T' pool' wp' cell sc' a W.q.toList (traceBlocks m2.dmem (frameAt m2 536)) m1 m2
  tbs : sc'.tbs 0 = tb
  offEq : sc'.off = off
  samePool : cold = none → T' = T ∧ pool' = pool ∧ wp' = wp ∧ sc'.tbs = sc.tbs
  count : ∀ n, cold = some n → T' = n
  hole : HoleKept mx m2
  start : ∃ p len, Built2656 rt S σ' T' pool' wp' cell sc' W.q.toList iv pi p len (reg mx .r8) m2
  image : ImageSource S σ' T' cell sc' m2

end

public section

variable {cold : Option Nat} [Host] {rt : Runtime} {S T k : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {Block : Type}
  {C : Callees (EntryTypes RunTrace Block)} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ : RtState} {mx : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem

/-- **Some state at 2656 of the run**, with all that `BuiltFrom` says of it. -/
@[expose] def BuiltAt (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (off : Nat) (sc : Scratches) (e : Execution (EntryTypes RunTrace Block))
    (program : ProverAsm.Model.Shim.Program) (ks : Blocks) (iv pi : LeanVM.Protocol.Digest256) (mx m2 : MachineData) :
    Prop :=
  ∃ a σ1 m1 σ' T' pool' wp' sc' W Q, BuiltFrom cold rt (warmHold σ tb T pool wp sc mx.dmem) S σ T pool wp cell tb off
    sc e program ks iv pi mx a σ1 m1 σ' T' pool' wp' sc' W Q m2

/-- **The end of `ood_sample` (3748) for the run**: the commitment there is to the witness `W.q` of this run's build,
from the state `m2` that the build left; and the hole is as at the entry. -/
@[expose] def OodOf (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (off : Nat) (sc : Scratches) (e : Execution (EntryTypes RunTrace Block))
    (program : ProverAsm.Model.Shim.Program) (ks : Blocks) (iv pi : LeanVM.Protocol.Digest256) (mx m' : MachineData) :
    Prop :=
  HoleKept mx m' ∧ ∃ a σ1 m1 σ' T' pool' wp' sc' W Q m2,
    BuiltFrom cold rt (warmHold σ tb T pool wp sc mx.dmem) S σ T pool wp cell tb off sc e program ks iv pi mx a σ1 m1
      σ' T' pool' wp' sc' W Q m2 ∧
    OodDoneAt rt S σ' T' pool' wp' cell sc' iv pi W.q.toList m2 m'

/-- **118 to 2656** from a state that the front reached. -/
theorem At118At.to_built [CallShape] {Sr Sd S2 Sm Si : Nat} {d m1 : MachineData} {σ1 : RtState} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      ColdEndStop (holeRt rt m1.dmem) Si tb off ⟨m1, Host.addrOf (k + 118)⟩ st)
      ⟨m1, Host.addrOf (k + 118)⟩ := by
  obtain ⟨-, -, hprog, -, -, -, -, hpi, hρ, hr1, hr4, hobj⟩ := h.1.1
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := by rw [← W.tbs]; exact W.poolReady.cellEq
  subst hcell
  have hX := headRepr_run Block
  have hla : LiveApart σ mx.dmem := h.1.1.1.2.2.1
  have hole1 : HoleKept mx m1 := fun p hp _ ↦ h1.warm.hole p hp
  obtain ⟨a, F, hh, hs, hlay, hold⟩ := h1.start W hP0 hpl hT hb hbl hpath h hstk hL hC hrun
  have hrate : 1 ≤ (reg m1 .r13).toNat ∧ (reg m1 .r13).toNat ≤ 4 := by
    obtain ⟨-, -, -, -, hregs, -⟩ := id h1.layout
    have h13 : reg m1 .r13 = reg mx .r9 := (hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc])).trans
      (h1.head.args .r9 (by simp))
    rw [h13, hρ]
    exact ⟨hr1, hr4⟩
  have hseed := h1.seedIn W hM hprog hpi (lateObjs_noWrap hobj)
  have hkeep : Keeps σ1 T pool wp sc a [] m1 := ⟨nofun, fun _ ⟨_, hb, _⟩ ↦ (nomatch hb),
    fun _ _ ⟨_, hb, _⟩ ↦ (nomatch hb), nofun⟩
  have hnew := h1.layout_new hlay hla hold
  have hspan : a.run.span < 2 ^ 60 := let ⟨_, _, _, _, _, hs⟩ := hs; hs ▸ hspan _ _ _ _ _
  cases cold with
  | none =>
    refine (WarmStart.stage_run K F hh hspan B hseed hrate hkeep hnew).mono fun st hx ↦ ?_
    rcases hx with hx | ⟨hpc, Q, σ', lines, W', E, D, hole⟩
    · exact .inr (.inl hx)
    · obtain ⟨hA, hI⟩ := E.at2656 F D F.tbs F.offEq hc hw
      exact .inl ⟨hpc, a, σ1, m1, σ', T, pool, wp, _, W', Q, ⟨d, h1⟩, hs, E, D, F.tbs, F.offEq,
        fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, nofun, hole1.trans hole, ⟨_, _, hA⟩, hI⟩
  | some nt =>
    obtain ⟨hn, line, rfl, hcold, hcal⟩ := hG
    obtain rfl : T = 1 := W.poolReady.1
    have himg := image_stack W rfl
    have hl : ImageLink proveImage tb := (W.image.imageLink hpath).prove
    have hcold1 := h1.coldAt hX h (fun r hr q hq ↦ ((himg r hr).2 q hq).2.2) hcold hl
    refine (F.stage_run K hh hspan (fun q hq hx ↦ ?_) hcold1 hn B hseed (fun q hq hx ↦ ?_) hrate hkeep hnew).mono
      fun st hx ↦ ?_
    · exact hcal.reads q hq (h1.reads_in hX h hx)
    · refine hcal.late q hx ?_
      rwa [h1.seedRegions_eq] at hq
    rcases hx with hx | ⟨hpc, Q, σ', p, wp', sc', W', E, D, h2, h3, hole⟩
    · exact .inr hx
    · obtain ⟨hA, hI⟩ := E.at2656 F D h2 h3 hc hw
      exact .inl ⟨hpc, a, σ1, m1, σ', nt, p, wp', sc', W', Q, ⟨d, h1⟩, hs, E, D, h2, h3, nofun,
        fun _ h ↦ Option.some.inj h, hole1.trans hole, ⟨_, _, hA⟩, hI⟩

/-- **`prove_execution_to_build_on` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_execution_to_build_causes_on [CallShape] {Sf Sl Sr Sd S2 Sm Si : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨_, hp2⟩ := K.dropTrace
  have hla : LiveApart σ mx.dmem := h.1.1.1.2.2.1
  refine (untie (G := fun _ ↦ False) (.refl _) ((front_run_alloc (C := C) W hT hla K.main hp2 hdk hSf hfree
    (headRepr_run Block) hlo h hL hM fun _ hA ↦ powLens_of hrun h.1 hL hA).mono fun _ hs ↦ .inr hs)).bind
    fun st ⟨hs, hr⟩ ↦ ?_
  rcases hs with hs | ⟨hpc, d, σ1, h1⟩ | hs | hs
  · exact hs.elim
  · obtain ⟨m1, pc⟩ := st
    obtain rfl : pc = _ := hpc
    exact (h1.to_built K W hP0 hpl hG hT hb hbl hpath B hc hw h hstk hL hM hC hrun hspan).mono fun _ hx ↦
      hx.imp_right fun hx ↦ .inr (.build m1 hr hx)
  · exact .done _ (.inr (.inl hs))
  · exact .done _ (.inr (.inr (let ⟨d, hd, h, hs⟩ := hs; .layout d hd h (hs.to hLc))))

/-- **`prove_execution_to_build_causes_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_to_build_causes {Sf Sl Sr Sd S2 Sm Si : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ :=
  prove_execution_to_build_causes_on hLc K W hP0 hpl hG hT hb hbl hpath hdk hSf hfree hlo B hc hw h hstk hL hM hC hrun hspan

/-- **`prove_execution` from its entry to the build's end (2656)**, for each pool state at the entry.

The premises that no theorem of the package gives: on the entry's state `W`, `hP0`, `hpl`, `hG`, `hT`, `hb`, `hstk`; on
the caller `hL`, `hM`, `hC`; on the run `hrun`, `hspan`; on the linked file `K`, `hlo`, `hbl`, `hpath`, `hc`, `hw`; and
the library with the stacks (`B`, `hdk`, `hfree`). -/
theorem prove_execution_to_build_on [CallShape] {Sf Sl Sr Sd S2 Sm Si : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ :=
  (prove_execution_to_build_causes_on ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K W hP0 hpl hG hT hb hbl hpath hdk hSf hfree hlo B hc hw h hstk hL hM hC hrun hspan).mono fun _ ↦ (Or.imp_right (Or.imp_right ProveStopOf.main))

/-- **`prove_execution_to_build_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_to_build {Sf Sl Sr Sd S2 Sm Si : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (fun _ ↦ False) mx st) ⟨mx, Host.addrOf k⟩ :=
  prove_execution_to_build_on K W hP0 hpl hG hT hb hbl hpath hdk hSf hfree hlo B hc hw h hstk hL hM hC hrun hspan

/-- **`prove_execution_to_ood_on` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_execution_to_ood_causes_on [CallShape] {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  refine (prove_execution_to_build_causes_on hLc (C := C) K W hP0 hpl hG hT hb hbl hpath hdk hSf hfree hlo B hc hw h hstk hL hM hC
    hrun hspan).bind fun st hs ↦ ?_
  rcases hs with ⟨hpc, hB⟩ | hs | hs
  · obtain ⟨m2, pc⟩ := st
    obtain rfl : pc = _ := hpc
    obtain ⟨a, σ1, m1, σ', T', pool', wp', sc', W', Q, hF⟩ := id hB
    obtain ⟨_, _, hA⟩ := hF.start
    exact (hA.toOod_run K hF.image hR hbc hdk hfree hSw hS (by omega) hF.tbs hF.offEq).mono fun st hs ↦
      hs.imp (fun ⟨hpc, hx⟩ ↦ ⟨hpc, hF.hole.trans hx.hole, _, _, _, _, _, _, _, _, _, _, m2, hF, hx⟩)
        fun hx ↦ .inr (.commit m2 hB hx)
  · exact .done _ (.inr (.inl hs))
  · refine .done _ (.inr (.inr ?_))
    cases hs with
    | layout d hd h hs => exact .layout d hd h hs
    | build m1 h hs => exact .build m1 h hs
    | commit _ h _ => exact h.elim

/-- **`prove_execution_to_ood_causes_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_to_ood_causes {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ :=
  prove_execution_to_ood_causes_on hLc K W hP0 hpl hG hT hb hbl hpath hdk hSf hfree hlo B hc hw hR hSw hS hbc h hstk hL hM hC hrun hspan

/-- **`prove_execution` from its entry to the end of `ood_sample` (3748)**, for each pool state at the entry: the
premises of `prove_execution_to_build_on`, and the commitment's `hR`, `hSw`, `hS` and `hbc`. -/
theorem prove_execution_to_ood_on [CallShape] {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ :=
  (prove_execution_to_ood_causes_on ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K W hP0 hpl hG hT hb hbl hpath hdk hSf hfree hlo B hc hw hR hSw hS hbc h hstk hL hM hC hrun hspan).mono fun _ ↦ (Or.imp_right (Or.imp_right ProveStopOf.main))

/-- **`prove_execution_to_ood_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_to_ood {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data) ∨
      FrontErr Hw C rt S k σ x program e ks ebl kbl ρ mx st ∨
      ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ :=
  prove_execution_to_ood_on K W hP0 hpl hG hT hb hbl hpath hdk hSf hfree hlo B hc hw hR hSw hS hbc h hstk hL hM hC hrun hspan

/-- **`prove_execution_to_ood_shared_on` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_execution_to_ood_shared_causes_on [CallShape] {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨cold, T, pool, wp, sc, hW, hT, hpre, hpl, hG, hP⟩ := pool_shared h himg hZ hu hpath ht
  exact ⟨cold, T, pool, wp, sc, hW, prove_execution_to_ood_causes_on hLc (C := C) K hW hP hpl hG hT hb
    hbl hpath hdk hSf hfree hlo B hc hw hR hSw hS hbc hpre hstk hL hM hC hrun hspan⟩

/-- **`prove_execution_to_ood_shared_causes_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_to_ood_shared_causes {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStopOf Lc rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ :=
  prove_execution_to_ood_shared_causes_on hLc K h himg hZ hu ht hb hbl hpath hdk hSf hfree hlo B hc hw hR hSw hS hbc hstk hL hM hC hrun hspan

/-- **`prove_execution` from its entry in `cpu::prove`'s run to the end of `ood_sample` (3748)**, whether or not the
pool is set up there: an earlier call or `execute_with` may have done it, or the build does it.

`h` is what `cpu_prove_shared` gives at the call. `ht`: `TOPOLOGY` is detected, by `execute_with`. The other premises
are those of `prove_execution_to_ood_on`. -/
theorem prove_execution_to_ood_shared_on [CallShape] {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ :=
  let ⟨cold, T, pool, wp, sc, hW, h⟩ := prove_execution_to_ood_shared_causes_on ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K h himg hZ hu ht hb hbl hpath hdk hSf hfree hlo B hc hw hR hSw hS hbc hstk hL hM hC hrun hspan
  ⟨cold, T, pool, wp, sc, hW, h.mono fun _ ↦ (Or.imp_right (Or.imp_right ProveStopOf.main))⟩

/-- **`prove_execution_to_ood_shared_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_to_ood_shared {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData}
    {Sf Sl Sr Sd S2 Sm Si S0 Sw : Nat} (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell off σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem)
    (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (hdk : NativeRustcX64.DfKept) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv) (B : ColdLibs rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hc : CommitLink) (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb off (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 3748) ∧ OodOf cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx st.data) ∨
        FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st ∨
        ProveStop rt S Si tb off k (BuiltAt cold rt (S + 8) σ T pool wp cell tb off sc e program ks
          (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
          (publicInputDigest x.input) mx) mx st) ⟨mx, Host.addrOf k⟩ :=
  prove_execution_to_ood_shared_on K h himg hZ hu ht hb hbl hpath hdk hSf hfree hlo B hc hw hR hSw hS hbc hstk hL hM hC hrun hspan

end

#guard_axioms At118At.to_built
#guard_axioms prove_execution_to_build
#guard_axioms prove_execution_to_build_causes
#guard_axioms prove_execution_to_ood
#guard_axioms prove_execution_to_ood_causes
#guard_axioms prove_execution_to_ood_shared
#guard_axioms prove_execution_to_ood_shared_causes

end ProverAsm.Contract.Prove.EntryImage
