module

public import ProverAsm.Model.End.CallShape
public import ProverAsm.Contract.Prove.Handoff.RunsProgAt
import ProverAsm.Heavy

/-!
# The build's window (118 to 1856) in the actual run of `prove_execution`

`window_run` is for each state at 118 that has `Entry`, `WindowRest` and `TABLES` built. Here it is applied at the state that the run from `prove_execution`'s entry reaches.

- `WindowStart`: a state at 118 with these facts, from which the run goes to 1856 with `WindowAt` or to a stop of the build (`WindowCut`);
- **`window_at_execution`**: `prove_execution` in a call of Prove, from its entry to such a state at 118, or to `FrontErr`, or to a stop of `layout_of`.

The premises are those of `prove_execution_packets`: the placed code, the linked file, the library with its stacks, and the caller's `AtProve`, `AtExecution` and `RunsProgAt`.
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

/-- **The build's start `m` at 118, and its run to the window**: `st` is that state; it has the facts of the start; and from it the machine reaches 1856 with `WindowAt`, or a stop of
the build. -/
structure WindowStart [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (st : MachineState) : Prop where
  state : st = ⟨m, Host.addrOf (k + 118)⟩
  entry : Entry rt S σ tb tlsOff x pi img steps hold a m
  rest : BuildRest S σ tb tlsOff a m
  powers : ProgramPowersAt σ m.dmem
  window : Eventually (step1 Host.exe) (WindowCut rt S k σ tb tlsOff a m) ⟨m, Host.addrOf (k + 118)⟩

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_execution` in a call of Prove, from its entry to the build's start at 118 with the run from there to the window** (`WindowStart`), or to `FrontErr`, or to a stop of
`layout_of`. `e` and `ks` are what `execute_with` returned, a run with the memory `img` and the steps `steps`. The stacks of the build's library follow from `ProveLibrary`. -/
theorem window_at_execution_on [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ WindowStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st := by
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
  have hB := ColdLibs.of_contracts (S := execStack b + 8) B.contracts B.df (by omega) B.worker
  obtain ⟨cold, T, pool, wp, sc, -, hrun'⟩ := from_entry (C := C)
    (Q := fun σ' hold a m1 ↦ WindowStart b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) img steps hold a m1) K he' A.shared.image A.shared.writes A.shared.hole ht hb L.build L.path B.df (by omega)
    hlib.2.2.2.2.2.2.2.2.1 (LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by omega) (by omega))
    hstk hL hM hC hrun hspan (A.made.stacked hv) rfl
    fun _ _ _ _ F R hpow _ ↦ .done _ { state := rfl, entry := F, rest := R, powers := hpow, window := window_run K F hB hpow R.window }
  exact ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, hrun'⟩

/-- **`window_at_execution_on` for the C entry's program** (`shimRepr`). -/
theorem window_at_execution (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ WindowStart b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) img steps hold a m1) st :=
  window_at_execution_on K L E B hv hX A h hb

end

#guard_axioms window_at_execution

end ProverAsm.Contract.Prove.Handoff
