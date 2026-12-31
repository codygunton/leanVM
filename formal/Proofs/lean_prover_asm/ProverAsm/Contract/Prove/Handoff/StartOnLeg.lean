module

public import ProverAsm.Contract.Prove.PublishPlaced
public import ProverAsm.Contract.Prove.Handoff.FromEntry
public import ProverAsm.Contract.Prove.Handoff.Window118
import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Contract.Prove.SharedBase
import ProverAsm.Contract.Prove.CallerPlaces
import ProverAsm.Contract.Prove.PublishToExecution
import ProverAsm.Heavy

/-!
# From 69 to the build's start, with all that the build needs there (x86-64)

**`entry_to_start_leg`**: `entry_to_build_leg`, and at 118 also `StartKnown`: for each replay of the run, the build's precondition (`Entry`, `BuildRest`) and the tables of `g`'s powers, with `BuildStartFrom` for the same arguments. The state is the same one.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime ProverAsm.Contract.Layout
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverX64V3Clmul.Shim (CpuProvePreGot cpuProveLabel)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run)

/-- **The build's start `m1` at 118 in the call of `cpu::prove` from `m0`** (`σ0`, the shared memory `H0`), for one choice `a` of the build's arguments and the ready state's memory `M`: the state there (`AtBuildStart`); and what the run from `m0` keeps
(`ReadyFrom`, `BuildFrom`, `BlocksFrom`), which the state after the build needs. -/
public structure BuildStartFrom [ProverAsm.Model.End.Repr.CallShape] [Host] {Block : Type} (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (σL : RtState) (d : MachineData) (σB : RtState) (HL : BitVec 64 → Prop) (a : BuildArgs) (M : BitVec 64 → Prop) (m1 : MachineData) : Prop where
  args : EntryImage.AtBuildStart b.rt tb off (execStack b) program bl e ks ebl kbl ρ σ0 m0 σL d σB HL a m1
  memory : ∃ t, ReadyFrom (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 σB tb off M m1 ∧ BuildFrom (fun p ↦ callMine b.S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (execStack b + 8) σB tb M t a m1 ∧ BlocksFrom (OwnBlocks σ0 H0) m0 σB M a m1

/-- **What is known at the build's start for each replay of the run**: one choice `a` of the build's arguments and one memory `M` of the ready state, with the build's precondition, the tables and `At a M`. -/
@[expose] public def StartKnown [Host] {Block : Type} (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (σB : RtState) (pi : BitVec 64) (At : BuildArgs → (BitVec 64 → Prop) → Prop) (m1 : MachineData) : Prop :=
  ∀ {κ : Nat} {img : MemoryImage κ} {steps : Array Step}, RunKnownAt x.prog img steps e program ks → (∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60) →
    ∃ hold a M, Handoff.Entry b.rt (execStack b + 8) σB tb off x pi img steps hold a m1 ∧ BuildRest (execStack b + 8) σB tb off a m1 ∧ ProgramPowersAt σB m1.dmem ∧ At a M

public section

variable [Host] {Block : Type} {tb : BitVec 64} {off Sc So : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}
variable {b : ProverX64V3Clmul.Shim.Ctx} {ke Sr : Nat} {Hm : DataMem → BitVec 64 → Prop} {σ σL : RtState} {HL : BitVec 64 → Prop} {m mx d : MachineData}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **From 69 to the build's start with the build's precondition, for any step relation** `tr` with the stretch's two walks and its one call. `tc`: the steps of `layout_of`'s contract. -/
theorem entry_to_start_leg [ProverAsm.Model.End.Repr.CallShape] {tc tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} (hW : ProverAsm.Layout.X64.Frag.PowLens d → WalksAt tr (Layout.X64.Frag.LengthsIn d) ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.c0) (hW' : Walks tr ProverX64V3Clmul.Prove.CpuProveExecution.code ke Layout.X64.Frag.jt Layout.X64.Frag.cuts Layout.X64.Frag.cL)
    (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) Stp)  (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hpath : addrOf hrkPathError ≠ 0)
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hb : execStack b + hF.P + 8 = b.S - 1024) (h1024 : 1024 ≤ b.S) (hpow : e.mem.len = 2 ^ e.mem.len.log2)
    (hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2) (ha : ExecutionArgs m mx)
    (he : SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σL HL x program bl e ks ebl kbl
      x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx)
    (E : ExecEntry b.rt (publishVocab tb off σ m m.dmem).topoed tb off (execStack b + hF.P + 8) x program bl e ks ebl kbl x.rho σL HL mx) (hn : (ebl ++ kbl).Nodup) (hu : e.unconstrainedReads = []) (hA : At69 mx d)
    (hkb : EntryImage.BlocksAt (OwnBlocks σ (Hm m.dmem)) m (b.S - 1024) σL HL (ebl ++ kbl) mx) (hv : ProverAsm.Statement.ValidInput x) (hlk : BuildLink) (htab : TablesBuilt m.dmem)
    (hlo : ∀ r, ReturnsBy tc Stp (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r)) :
    Eventually tr (fun next ↦
      (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, EntryImage.AtBuildStart b.rt tb off (execStack b) program bl e ks ebl kbl x.rho σ m σL d σB HL a next.data ∧
        StartKnown b tb off x program e ks σB (reg mx .r8) (BuildStartFrom b tb off program bl e ks ebl kbl x.rho σ (Hm m.dmem) m σL d σB HL · · next.data) next.data) ∨
      (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc d next.data) ∨ Stp next)
      ⟨d, Host.addrOf (ke + 69)⟩ := by
  have hP : hF.P = 2936 := rfl
  have hL := E.layoutPre
  obtain ⟨-, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places ⟨hL.progLe, hL.memLe, hL.rowsLe⟩
  have ht := he.topology hc.known
  rw [← hb] at he hstk hkb
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, hpl, hG, hP'⟩ := pool_shared he A.shared.image A.shared.writes A.shared.hole hpath ht
  have L := E.layoutCall ha hA hn
  have hpw : ProverAsm.Layout.X64.Frag.PowLens d := ⟨by rw [L.progLen]; exact hlen, by rw [L.memLen]; exact hpow⟩
  refine Eventually.monoR (front_cut_leg (hW hpw) hW' hcall W hT hpre.1.1.1.2.2.1 hpe (headRepr_run Block) hpre hL hM hu hA hpw hlo) fun next ↦
    Or.imp (fun ⟨hpc, σB, h⟩ ↦ ?_) (Or.imp_left fun ⟨hpc, σ', h, _⟩ ↦ ⟨hpc, σ', h⟩)
  obtain ⟨a, B⟩ := E.buildStart ha hA hn hu h.layout
  refine ⟨hpc, σB, a, B, fun {κ img steps} hrun hspan ↦ ?_⟩
  have hK := he.coldCaller A.shared.image A.shared.writes fun r hr q hq ↦ ((image_stack W rfl r hr).2 q hq).2.1
  obtain ⟨a', _, h1, h2, h3, h4, h5, h6, h7⟩ := entry_args118 W hP' hpl hG hT (E.shared.1.1.2.built htab) hlk hpath hpre hstk hL hM hC hrun hspan h (A.made.stacked hv) rfl hK.late
  obtain ⟨M, t, g1, g2, g3⟩ := he.build118 A.shared.image A.shared.writes h h2.image h4 hkb
  exact ⟨_, a', M, h1, h2, h3, E.buildStart_of ha hA hn h.layout h5 h6 h7, t, g1, g2, g3⟩

end

end ProverAsm.Contract.Prove.Handoff

#guard_axioms ProverAsm.Contract.Prove.Handoff.entry_to_start_leg
