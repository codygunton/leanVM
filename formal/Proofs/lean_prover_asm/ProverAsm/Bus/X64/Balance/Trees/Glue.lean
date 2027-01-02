module

public import ProverAsm.Bus.X64.Balance.Leaves.Stretch
public import ProverAsm.Bus.X64.Balance.Serial.Side
import ProverAsm.Heavy

/-!
# A claim's refused allocation is a named end of `prove_balance` (x86-64)

The dispatch of `build_leaves` ends at 2588 with the leaves filled, or a claim's allocation in `LeafBlock::fill` was refused (`ClaimNull`). The second is an end that `BalanceRefused` names (`refused_claim`): the function's run comes from its entry to that state. So the run
from the dispatch's site at 2457 comes to the levels at 3089, or to a named refused allocation (`tasks_leaves`).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Stages (BusState)
open ProverAsm.Contract.Bus.Callees (FillSpec)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

public section

theorem fill_length : ProverX64V3Clmul.Bus.LeafBlockFill.code.length = 916 := by decide +kernel

section
variable [Host] {k kf : Nat} {s0 st : MachineState}

theorem allocs_len {F : List Directive} {n : Nat} (h : F.length = n) : allocsOf F kf 0 F.length = allocsOf F kf 0 n := by rw [h]

theorem leafCalls_eq : leafCalls kf = allocsOf ProverX64V3Clmul.Bus.LeafBlockFill.code kf 0 916 := allocs_len fill_length

/-- The calls of `LeafBlock::fill` by which a claim can fail are those that `BalanceRefused` admits. -/
theorem leafCalls_allocs (hf : Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf) : leafJobAllocs (leafCalls kf) :=
  ⟨kf, hf, leafCalls_eq⟩

theorem stage_claim {F : List Directive} {lo hi : Nat} {start : Int64} {calls : List LibSite} (h0 : s0.pc = start) (hr : Reaches s0 st) (h : ClaimNull calls st) : StageStop { stageOf F k lo hi with disps := [⟨start, calls⟩] } s0 st :=
  .claim (List.mem_singleton_self _) (.refl _) h0 hr h

/-- **A claim's refused allocation is an end of the call entered at `s0`.** -/
theorem refused_claim (hf : Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf) (h0 : s0.pc = Kraken.label! proveBalanceLabel) (hr : Reaches s0 st) (h : ClaimNull (leafCalls kf) st) : BalanceRefused k s0 st :=
  ⟨_, leafCalls_allocs hf, stage_claim h0 hr h⟩

variable {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {Sl Sd Sr : Nat}

/-- **From the dispatch's site to the levels**: from 2457 with the tasks made, the run comes to 3089 with every level filled, or an allocation was refused: one of the serial pass, or one of a claim. -/
theorem tasks_leaves (hp : Placed code k) (hE : AtEntry c) (hpc : st.pc = Host.addrOf (k + 2457)) (hA : AtTasks c F B V G ts s sp σ' lines st.data) (h0 : s0.pc = Kraken.label! proveBalanceLabel) (hr : Reaches s0 st)
    (htls : TlsGetAddrSpec c.rt Sl c.tb) (hplt : PltJmp "__tls_get_addr") (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hrun : LeavesRun c.rt Sd kf c.cell) (L : LoneLib c.rt c.tb) (hex : AllocExits (leafCalls kf))
    (hf : Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf) (hpi : ∀ cur, Spec (Kraken.label! productsIntoLabel) (ProductsIntoPre c.rt Sr cur) (ProductsIntoPost Sr cur)) (hfill : FillSpec c.rt Sr)
    (hSl : Sl + 2464 ≤ c.S) (hSd : Sd + 3232 ≤ c.S) (hSr : Sr + 2464 ≤ c.S) (hbud : c.rt.budget ≤ Sd + 128) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k s0 st' ∨ st'.pc = Host.addrOf (k + 3089) ∧ (∃ σ2 l2, AtLeaves c F B V G ts s sp σ2 l2 st'.data) ∧ Reaches s0 st') st :=
  (eventually_reaches (to_filled hp hE hpc hA htls hplt hd hrun L hex hSl hSd hbud)).bind fun _ ⟨h, r⟩ ↦ h.elim (fun h ↦ .done _ (.inl (refused_claim hf h0 (hr.trans r) h))) fun ⟨hpc1, _, l2, h1⟩ ↦
    (to_leaves hp hE hpi hfill hSr ⟨_, leafCalls_allocs hf⟩ hpc1 h1 (hr.trans r)).mono fun _ h ↦ h.imp_right fun ⟨h2, ⟨σ2, h3⟩, h4⟩ ↦ ⟨h2, ⟨σ2, l2, h3⟩, h4⟩

end

#guard_axioms refused_claim
#guard_axioms tasks_leaves

end

end ProverAsm.Bus.X64.Balance.Trees
