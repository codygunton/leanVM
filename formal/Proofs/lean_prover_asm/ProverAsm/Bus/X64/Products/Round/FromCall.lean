module

public import ProverAsm.Bus.X64.Products.Round.Frame
import ProverAsm.Bus.X64.Products.Round.Send
import ProverAsm.Bus.X64.Products.Round.Weights
import ProverAsm.Bus.X64.Products.Round.Leave
import ProverAsm.Bus.X64.Products.Round.Frees
import ProverAsm.Bus.X64.Products.Kit.EqEntry
import ProverAsm.Bus.X64.LeaveGroups.Spec
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Duplex
import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverAsm.Heavy

/-!
# The parts of a round, from the call of `prove_products_with`

`round_sides`: the four parts of a round that no job runs in, from the placed code, the library's contracts and the call's precondition: the message sent, the next weights, the groups left, the weights freed. The parts that
fold the trees are not here.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverX64V3Clmul.Mle.EvalPar (calleeStack claimStack)

public section

variable [Host] {rt : Runtime} {k S S0 Sw : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {off : Nat}

/-- **The parts `send`, `weights`, `leave` and `frees` of each round** (`RoundParts`). -/
theorem round_sides (hB : BusCalls rt S0 Sw tb cell off) (hp : Placed productsCode k) (hS : busStack S0 ≤ S + 2464) (hb : rt.budget = S0) (ho : sc.off = off)
    (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (j r : Nat) :
    Part k 5159 (Frame.Round rt S σ T pool wp tb cell sc g m0 j r)
        (fun st ↦ if r + 1 = g.D - leftAt g.D j then At k 5485 (LastAt rt S σ T pool wp tb cell sc g m0 j r 0) st else At k 5433 (PushedAt rt S σ T pool wp tb cell sc g m0 j r) st) ∧
      Part k 5433 (PushedAt rt S σ T pool wp tb cell sc g m0 j r) (At k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r)) ∧
      (2 ^ (g.D - leftAt g.D j - r) < 1024 → Part k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r) (At k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r 0))) ∧
      Part k 8474 (FoldedAt rt S σ T pool wp tb cell sc g m0 j r) (At k 5159 (Frame.Round rt S σ T pool wp tb cell sc g m0 j (r + 1))) := by
  subst ho
  unfold busStack at hS
  have H := home_of hC (by omega)
  have Rr := ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩
  have hP := hC.pre.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hps, -, hrc⟩, ⟨hT, -⟩, -⟩ := hC.pre
  have hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ written g m0 := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_append_left _ (by simp)
    · exact List.mem_append_right _ hb
  have hl : ∀ b ∈ psRest g, b ∈ σ.live := fun b hb ↦ ProverAsm.Transcript.X64Tier.ProverStateAt.live hps b (by
    unfold TranscriptTier.PsHeap.blocks
    rw [List.append_assoc]
    exact List.mem_append_right _ hb)
  obtain ⟨-, -, -, -, hset, -, hmal, -, hre, hpm, hfree, -⟩ := hB.contracts.1
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨_, hlg⟩ := at_ 0 (b := 82) (F := ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups.code) rfl rfl
  obtain ⟨_, hdx⟩ := at_ 12 (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl rfl
  obtain ⟨_, has⟩ := at_ 12 (b := 6) (F := ProverX64V3Clmul.Transcript.ProverStateAddScalar.code) rfl rfl
  obtain ⟨_, hrs⟩ := at_ 10 (b := 48) (F := ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) rfl rfl
  obtain ⟨_, hfg⟩ := at_ 10 (b := 14) (F := ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) rfl rfl
  have hD := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hdx
  have tsub : ∀ {ts : List (Label × List UInt8)}, (∀ t ∈ ts, t ∈ productsRodata) → ∀ q ∈ tableRegions ts, q ∈ tableRegions productsRodata := fun h q hq ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨t, h t ht, rfl⟩
  have rsub := fun {ts : List (Label × List UInt8)} (h : ∀ t ∈ ts, t ∈ productsRodata) ↦ Rr.sub (ts' := tableRegions ts) fun q hq ↦ List.mem_append_right _ (tsub h q hq)
  have t6 : ∀ t ∈ [(".LCPI384_6", reduceNibbles)], t ∈ productsRodata := fun t ht ↦ by rw [List.mem_singleton.mp ht]; simp [productsRodata]
  have tl : ∀ t ∈ leaveGroupsRodata, t ∈ productsRodata := fun t ht ↦ by
    simp only [leaveGroupsRodata, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    simp [productsRodata]
  have h60 := depth_le hC
  have hcs : 160 ≤ calleeStack S0 ∧ calleeStack S0 ≤ S0 + 304 := by unfold calleeStack claimStack drainFrame; omega
  refine ⟨send H hr hp (add_scalar_abort has hD hrs hfg hmal hre (Nat.le_refl _)) ?_ hD ?_ (Rr.sub fun q hq ↦ List.mem_append_left _ (List.mem_append_right _ hq)) hrc (rsub t6) (fun t ht ↦ hT t (t6 t ht))
      (fun t ↦ (hP t).2.1) h60 hC.proof,
    weights H hr hl hp (eqEntry_of hC) (eq_table_abort hB hb) hcs.1 (by unfold eqStack; omega) hpm (by omega) h60,
    fun hlt ↦ leave H hr hl hp (ProverAsm.Bus.X64.LeaveGroups.leave_groups_spec hlg hmal hset hfree (Nat.le_refl _)) (by omega) (rsub tl) (fun t ht ↦ hT t (tl t ht)) (fun q hq ↦ hC.constants.2.2 q (tsub tl q hq)) hlt,
    frees H hr hl hp hfree (by omega)⟩
  · show 56 + 8 + max (48 + 120 + 128) (S0 + 80) + 3184 ≤ S
    omega
  · show 48 + 120 + 128 + 3184 ≤ S
    omega

end

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.round_sides
