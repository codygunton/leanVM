module

public import ProverAsm.Contract.Prove.Handoff.Window118
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Heavy

/-!
# The build's packets (118 to 2656 and 2658) in the actual run of `prove_execution`

`packets_run` and `packets_retained_all` are for each state at 118 with the facts of the build's start. Here they are applied at the state that the run from `prove_execution`'s
entry reaches.

- `PacketStart`: a state at 118 with these facts, and from it the run to the cuts of the build and of the trace's drop (`PacketCuts`);
- **`packets_at_execution`**: `prove_execution` in a call of Prove, from its entry to such a state at 118, or to `FrontErr`, or to a stop of `layout_of`.

The premises are those of `prove_execution_packets`.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **The build's start `m` at 118, and its run to 2656 and 2658**: `st` is that state; it has the facts of the start (`entry`, `rest`, `powers`); and from it the machine reaches the
cuts of `PacketCuts`, or a stop of the build. `retained`: the cuts also have the memory that the process keeps, for a memory `M` of the ready state at `m` whose bytes come from the state
`m0` with the runtime at `σ0` (`ReadyFrom`). -/
structure PacketStart [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData)
    (st : MachineState) : Prop where
  state : st = ⟨m, Host.addrOf (k + 118)⟩
  entry : Entry rt S σ tb tlsOff x pi img steps hold a m
  rest : BuildRest S σ tb tlsOff a m
  powers : ProgramPowersAt σ m.dmem
  packets : Eventually (step1 Host.exe) (PacketCuts rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩
  retained : ∃ M, ReadyFrom Z σ0 m0 σ tb tlsOff M m ∧
    Eventually (step1 Host.exe) (RetainedCuts rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`packets_at_execution` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem packets_at_execution_causes_on [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := hpc.trans (K.main.label (j := 0) rfl)
  have h1 := B.build
  have h2 := B.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨hrun, hspan⟩ := hX e ks hran
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places (runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1)
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hB := ColdLibsDf.of_contracts (S := execStack b + 8) B.contracts B.df (by omega) B.worker
  obtain ⟨cold, T, pool, wp, sc, -, hrun'⟩ := from_entry_causes hLc (C := C)
    (Q := fun σ' _ a m1 st ↦ st = ⟨m1, Host.addrOf (cd + 118)⟩ ∧ BuildRest (execStack b + 8) σ' tb off a m1 ∧ ProgramPowersAt σ' m1.dmem)
    K he' A.shared.image A.shared.writes A.shared.hole ht hb L.build L.path (by omega)
    hlib.2.2.2.2.2.2.2.2.1 (LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by omega) (by omega))
    hstk hL hM hC hrun hspan (A.made.stacked hv) rfl fun _ _ _ _ _ R hpow _ ↦ .done _ ⟨rfl, R, hpow⟩
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun'.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    obtain ⟨hst, R, hpow⟩ := cut
    exact .build d m1 σ' a runs at_ entry {
      state := hst
      entry := entry
      rest := R
      powers := hpow
      packets := packets_run K entry hB hpow R
      retained :=
        let ⟨M, hR⟩ := he'.ready118 A.shared.image A.shared.writes at_ R.image
        ⟨M, hR, packets_retained_all K entry hB hpow R hR.ready hR.safe⟩ }
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`packets_at_execution_causes_on` for the C entry's program** (`shimRepr`). -/
theorem packets_at_execution_causes {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st :=
  packets_at_execution_causes_on hLc K L E B hv hX A h hb

/-- **`prove_execution` in a call of Prove, from its entry to the build's start at 118 with the run from there to 2656 and 2658** (`PacketStart`), or to `FrontErr`, or to a stop of
`layout_of`. `e` and `ks` are what `execute_with` returned, a run with the memory `img` and the steps `steps`. The memory that the process keeps comes from `cpu::prove`'s entry `m` with the runtime at `σ`. -/
theorem packets_at_execution_on [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st :=
  let ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, h⟩ := packets_at_execution_causes_on ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B hv hX A h hb
  ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, h.mono fun _ ↦ FromEntryOf.main⟩

/-- **`packets_at_execution_on` for the C entry's program** (`shimRepr`). -/
theorem packets_at_execution (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        (PacketStart (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd · tb off x (reg st.data .r8) img steps · · ·)) st :=
  packets_at_execution_on K L E B hv hX A h hb

end

#guard_axioms packets_at_execution
#guard_axioms packets_at_execution_causes

end ProverAsm.Contract.Prove.Handoff
