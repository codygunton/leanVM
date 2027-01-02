module

public import ProverAsm.Bus.X64.Products.Assembly
public import ProverAsm.Bus.X64.Products.Round.Frame
import ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.Products.Build.FromCall
import ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.One.Part
import ProverAsm.Bus.X64.Products.Two.FromCall
import ProverAsm.Bus.X64.Products.Round.FromCall
import ProverAsm.Bus.X64.Products.Children.Proof
import ProverAsm.Bus.X64.Products.Done.Proof
import ProverAsm.Bus.X64.Products.Kit.Scalar
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Duplex
import ProverAsm.Runtime.Mono
import ProverX64V3Clmul.Runtime.StopAbort
import ProverX64V3Clmul.DropGlue.VecVec.Spec
import ProverAsm.Heavy

/-!
# The parts of `prove_products_with` from its call, but for the folds of a round

`parts_hold`: the eight parts of the function (`PartsHold`) from `FoldsHold`, the three parts of a round that fold the trees. All else follows from the placed code, the library's contracts and the call's
precondition.
-/

namespace ProverAsm.Bus.X64.Products.Frame

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit

set_option Elab.async false

@[expose] public section

/-- **The three parts of a round that fold the trees** (`RoundParts.vertical`, `.scalar`, `.last`): a layer of 1024 rows or more by columns, a smaller one tree by tree with the next messages, and the last round's fold. -/
structure FoldParts [Host] (rt : Runtime) (k S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (j r : Nat) : Prop where
  vertical : 1024 ≤ 2 ^ (g.D - leftAt g.D j - r) → Part k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r) (At k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r))
  scalar : ∀ u < 3, Part k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r u)
    fun st ↦ if u = 2 then At k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r) st else At k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r (u + 1)) st
  last : ∀ u < 3, Part k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r u)
    fun st ↦ if u = 2 then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r (u + 1)) st

/-- **The folds hold for each call that the rows speak of.** -/
def FoldsHold [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed productsCode k → ∀ S σ T pool wp sc g m0, busStack S0 ≤ S + 2464 → rt.budget = S0 → sc.off = offS → 0 < g.D → ProductsCall rt S σ T pool wp tb cell sc g m0 →
    ∀ j r, FoldParts rt k S σ T pool wp tb cell sc g m0 j r

end

public section

variable [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat}

/-- **The eight parts of `prove_products_with`** from the folds of its rounds. -/
theorem parts_hold (h : FoldsHold rt S0 Sw tb cell offS) : PartsHold rt S0 Sw tb cell offS := fun hB k hp S σ T pool wp sc g m0 hS hb ho h0 hC ↦ by
  have F := h hB k hp S σ T pool wp sc g m0 hS hb ho h0 hC
  have hS' := hS
  unfold busStack at hS
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, hre, -, hfree, -, htls, hplt, -⟩ := hB.contracts.1
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨_, hvv⟩ := at_ 3 (b := 19) (F := ProverX64V3Clmul.Field.Gf264x3F192Vec3.code) rfl rfl
  obtain ⟨_, hfc⟩ := at_ 10 (b := 13) (F := ProverX64V3Clmul.Runtime.FinishGrowCore.code) rfl rfl
  obtain ⟨_, hfg⟩ := at_ 10 (b := 14) (F := ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) rfl rfl
  obtain ⟨_, hrc⟩ := at_ 10 (b := 47) (F := ProverX64V3Clmul.Runtime.ReserveCore.code) rfl rfl
  obtain ⟨_, hrs⟩ := at_ 10 (b := 48) (F := ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) rfl rfl
  obtain ⟨_, hdx⟩ := at_ 12 (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl rfl
  obtain ⟨_, has⟩ := at_ 12 (b := 6) (F := ProverX64V3Clmul.Transcript.ProverStateAddScalar.code) rfl rfl
  have hD := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hdx
  have hDS : ProverAsm.Statement.TranscriptTier.duplexStack + 3184 ≤ S := by
    show 48 + 120 + 128 + 3184 ≤ S
    omega
  have mal := hmal.up (S' := S0 + 128) (by omega)
  have fre := hfree.up (S' := S0 + 128) (by omega)
  have res := reserve_abort hrs hfg hmal hre (by omega : S0 + 80 ≤ S0 + 128)
  refine ⟨Begin.entry hC hp (htls.up (by omega : S0 ≤ S0 + 128)) hplt mal (by omega), Build.build_call hB hp hS' hb ho h0 hC, Roots.root_part hC h0 hp hD hDS res (by omega),
    One.one_part hC hp hD hDS res mal fre (by omega), Two.two_call hB hp hS' hb ho hC, fun j r ↦ round_of_parts ?_,
    Children.children_part hC hp (add_scalar_abort has hD hrs hfg hmal hre (Nat.le_refl _)) (by show 56 + 8 + max (48 + 120 + 128) (S0 + 80) + 3184 ≤ S; omega) hD hDS mal fre (hcpy.up (by omega))
      (ProverX64V3Clmul.Runtime.reserve_core_few hrc hfc hmal hre (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)) (by omega),
    Done.done_part hC hp (ProverX64V3Clmul.DropGlue.VecVec.vecVec3DropH_spec hvv hfree (by omega : S0 + 48 ≤ S0 + 128)) (by omega) fre (by omega)⟩
  obtain ⟨s, w, l, f⟩ := Round.round_sides hB hp hS' hb ho hC j r
  exact ⟨s, w, (F j r).vertical, l, (F j r).scalar, (F j r).last, f⟩

end

end ProverAsm.Bus.X64.Products.Frame

#guard_axioms ProverAsm.Bus.X64.Products.Frame.parts_hold
