module

public import ProverAsm.Bus.X64.Products.Two.Loop
import ProverAsm.Bus.X64.Products.Kit.EqEntry
import ProverAsm.Bus.X64.Products.Slots.Tramp.Runs
import ProverAsm.Bus.X64.Products.Slots.Tramp.VMsgJob
import ProverAsm.Bus.X64.Products.VMessage.Spec
import ProverAsm.Bus.X64.Flush.Spec
import ProverAsm.Bus.X64.Rms.Spec
import ProverAsm.Bus.X64.Coarsen.Spec
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Duplex
import ProverAsm.Runtime.X64.RustRealloc
import ProverAsm.Runtime.Mono
import ProverX64V3Clmul.Runtime.StopAbort
import ProverAsm.Runtime.X64.GrowOneCopies
import all ProverAsm.Bus.X64.Products.Slots.VMsgCode
import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverAsm.Heavy

/-!
# A step of two levels, from the call of `prove_products_with`

`two_call`: `Parts.two` from the placed code, the library's contracts and the call's precondition.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFew)
open ProverAsm.Runtime.X64.Reserve ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOneCopies
open ProverX64V3Clmul.Mle.EvalPar (calleeStack claimStack)

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {k S S0 Sw Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {off : Nat}

/-- **`do_reserve_and_handle` for a list of scalars** shorter than `2 ^ 57`. -/
theorem reserve_scalars {k kf : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ReserveCore.code k) (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) :
    ReserveStopFew AllocAbort (· < 2 ^ 57) coreReserveSym 24 8 rt S := fun σ h m hm hc hl ↦
  (reserve_alloc_relabel id (by rwa [Sym.map_relabel_id]) (fgSpecQ_of_fgSpec (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by decide)) rfl (by omega) (by decide) (by decide)
    σ h m hm (by omega) (by
      have h1 : newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat 24 ≤ 2 ^ 58 := by
        unfold newCap
        split <;> omega
      omega)).mono fun _ h ↦ h.imp_right fun h ↦ .of_raw h.1 h.2.1 h.2.2

/-- **A step of two levels up to its first round** (`Parts.two`). -/
theorem two_call (hB : BusCalls rt S0 Sw tb cell off) (hp : Placed productsCode k) (hS : busStack S0 ≤ S + 2464) (hb : rt.budget = S0) (ho : sc.off = off) (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (j : Nat) (hj : leftAt g.D j % 2 = 0) :
    Part k 1457 (Step rt S σ T pool wp tb cell sc g m0 j)
      fun st ↦ if leftAt g.D j = g.D then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5159 (Frame.Round rt S σ T pool wp tb cell sc g m0 j 0) st := by
  subst ho
  unfold busStack at hS
  have H := home_of hC (by omega)
  have hw := hB.worker
  obtain ⟨⟨-, hcell, hcpy, -, -, -, hmal, -, hre, hpm, hfree, -, htls, hplt, -⟩, hdr, -⟩ := hB.contracts
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨_, hco⟩ := at_ 0 (b := 27) (F := ProverX64V3Clmul.Bus.GkrCoarsen.code) rfl rfl
  obtain ⟨_, htr⟩ := at_ 0 (b := 37) (F := ProverX64V3Clmul.Bus.GkrSumTasksClosure13.code) rfl rfl
  obtain ⟨_, hvm⟩ := at_ 0 (b := 76) (F := ProverX64V3Clmul.Bus.MessageClosure0.code) rfl rfl
  obtain ⟨_, hfl⟩ := at_ 0 (b := 77) (F := ProverX64V3Clmul.Bus.MessageFlush.code) rfl rfl
  obtain ⟨_, hrm⟩ := at_ 0 (b := 83) (F := ProverX64V3Clmul.Bus.RoundMessageScalarClosure1.code) rfl rfl
  obtain ⟨_, hrr⟩ := at_ 4 (b := 45) (F := ProverX64V3Clmul.Isa.RustcRustRealloc.code) rfl rfl
  obtain ⟨_, hfg⟩ := at_ 10 (b := 13) (F := ProverX64V3Clmul.Runtime.FinishGrowCore.code) rfl rfl
  obtain ⟨_, hrc⟩ := at_ 10 (b := 47) (F := ProverX64V3Clmul.Runtime.ReserveCore.code) rfl rfl
  obtain ⟨_, hdx⟩ := at_ 12 (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl rfl
  have htv : Placed Tramp.VMsgCode.vmsgCode.code _ := htr
  have hcs : 160 ≤ calleeStack S0 ∧ calleeStack S0 ≤ S0 + 304 := by unfold calleeStack claimStack drainFrame; omega
  have hcw : cell.toNat + 8 ≤ 2 ^ 64 := H.ready.1.2.2.2.2.2.1
  have mal := hmal.up (S' := S0 + 128) (by omega)
  have rea := hre.up (S' := S0 + 128) (by omega)
  have cpy := hcpy.up (S' := S0 + 128) (by omega)
  have mem := hpm.up (S' := S0 + 128) (by omega)
  have fre := hfree.up (S' := S0 + 128) (by omega)
  have M : MsgSpecs rt S sc.off T cell (S0 + 128) (S0 + 5816 + Tramp.fr 3) (S0 + 5816) 728 (S0 + 224) := by
    refine ⟨hC.threads, fre, mem, by omega, ⟨VMessage.vmessage_spec hvm hcpy (Nat.le_refl _) (Flush.flush_spec hfl 0) (by omega), by omega⟩, hdr _ (by omega) (by unfold Tramp.fr; omega), Tramp.vmsg_runIn htv (S' := S0 + 5816) (by omega) (Nat.le_refl _) hvm hfl,
      Tramp.vmsg_jobSpec htv (S' := S0 + 5816) (htls.up (by omega)) hplt hcell.symm hcw (Nat.le_refl _) hvm hfl hcpy (Nat.le_refl _), ⟨by omega, by unfold Tramp.fr drainFrame; omega⟩, ⟨Rms.rms_spec hrm (Nat.le_refl _), by omega⟩,
      ⟨Coarsen.coarsen_abort hco mal (ProverX64V3Clmul.Runtime.reserve_core_few hrc hfg hmal hre (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)) (by omega), by omega⟩⟩
  exact two_part hC hp (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hdx) (by show 48 + 120 + 128 + 3184 ≤ S; omega) (reserve_scalars hrc hfg hmal hre (Nat.le_refl _)) cpy mal rea
    (ProverAsm.Runtime.X64.RustRealloc.rust_realloc_spec hrr rea hpm hcpy hfree (by omega)) (eq_table_abort hB hb) ⟨hcs.1, by unfold eqStack; omega⟩ M j hj

end

end ProverAsm.Bus.X64.Products.Two

#guard_axioms ProverAsm.Bus.X64.Products.Two.two_call
