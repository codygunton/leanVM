import ProverX64V3Clmul.Shim.ProveJoin.Rows.ReductionBack
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ReductionNeeds
import ProverX64V3Clmul.Shim.ProveJoin.Rows.ReductionCalls
import ProverAsm.Heavy

/-!
# C9.17:wholeKeccak from the contracts of `prove_layer` and `open`

`keccakReturn_of`: `KeccakReturn` from the row of a whole layer (`LayerTablesAndPass`) and `open`'s contract for its callers (`OpenAbortSpec`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Contract.Prove.Cut (stageOf allocsOf regAllocsOf allocOf)
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.Rows (LayerTablesAndPass openStack)
open ProverX64V3Clmul.KeccakGkr.OpenFn (OpenAbortSpec)
open LeanVM.Parameters

section
variable [Host]

/-- The jobs' codes, with the trampoline of the `BitFold`s' dispatch at `kT` and `BitFold::new` at `kn`: their allocations, and among them those by which a claim of that dispatch ends. -/
theorem foldCalls_jobs (hL : ListPlaced) {kT kn : Nat} (hT : Placed OpenStepSumsClosure02.code kT) (hn : Placed Field.BitFoldNew.code kn) :
    ∃ calls, keccakJobAllocs calls ∧ ∀ st, ClaimNull (OpenFolds2.foldCalls kT kn) st → ClaimNull calls st := by
  obtain ⟨k0, p0⟩ := placed_in hL 6 59 rfl rfl
  obtain ⟨k2, p2⟩ := placed_in hL 6 30 rfl rfl
  obtain ⟨k3, p3⟩ := placed_in hL 6 46 rfl rfl
  obtain ⟨k4, p4⟩ := placed_in hL 6 36 rfl rfl
  obtain ⟨k5, p5⟩ := placed_in hL 6 37 rfl rfl
  obtain ⟨k6, p6⟩ := placed_in hL 6 17 rfl rfl
  obtain ⟨k8, p8⟩ := placed_in hL 11 32 rfl rfl
  obtain ⟨k9, p9⟩ := placed_in hL 6 51 rfl rfl
  refine ⟨_, ⟨[k0, kT, k2, k3, k4, k5, k6, kn, k8, k9], .cons p0 (.cons hT (.cons p2 (.cons p3 (.cons p4 (.cons p5 (.cons p6 (.cons hn (.cons p8 (.cons p9 .nil))))))))), rfl⟩, fun st ⟨s, hs, r, h1, h2, h3, h4⟩ ↦ ?_⟩
  have key : ∀ {F : List Directive} {k i : Nat} {l f : Label} {fails : BitVec 64 → Prop}, (F, k) ∈ List.zip keccakJobCodes [k0, kT, k2, k3, k4, k5, k6, kn, k8, k9] → (i, some l) ∈ callsIn F 0 F.length →
      allocOf.lookup l = some (f, fails) → s = .c f (Host.addrOf (k + (i + 1))) VecExit → fails = (· = 0) → ClaimNull ((List.zip keccakJobCodes [k0, kT, k2, k3, k4, k5, k6, kn, k8, k9]).flatMap fun (F, k) ↦ allocsOf F k 0 F.length ++ regAllocsOf F k) st := by
    rintro F k i l f _ hm hi hl rfl rfl
    exact ⟨_, List.mem_flatMap.mpr ⟨_, hm, List.mem_append_left _ (stageOf_lib hi hl)⟩, r, h1, h2, h3, .inl h4⟩
  simp only [OpenFolds2.foldCalls, BitFold.nullCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  have mT : (OpenStepSumsClosure02.code, kT) ∈ List.zip keccakJobCodes [k0, kT, k2, k3, k4, k5, k6, kn, k8, k9] := List.mem_of_getElem? (i := 1) rfl
  have mn : (Field.BitFoldNew.code, kn) ∈ List.zip keccakJobCodes [k0, kT, k2, k3, k4, k5, k6, kn, k8, k9] := List.mem_of_getElem? (i := 7) rfl
  rcases hs with h | h | h | h
  · exact key mT (i := 52) (l := "malloc@GOTPCREL") (by decide +kernel) rfl h rfl
  · exact key mT (i := 145) (l := "realloc@GOTPCREL") (by decide +kernel) rfl h rfl
  · exact key mn (i := 37) (l := "malloc@GOTPCREL") (by decide +kernel) rfl h rfl
  · exact key mn (i := 88) (l := "malloc@GOTPCREL") (by decide +kernel) rfl h rfl

/-- An end of a code's stage is one of the stage with a dispatch more. -/
theorem stageStop_disps {F : List Directive} {k lo hi : Nat} {ds : List ClaimSite} {s0 st : MachineState} (h : StageStop (stageOf F k lo hi) s0 st) : StageStop { stageOf F k lo hi with disps := ds } s0 st := by
  cases h with
  | lib mem at_ answered => exact .lib mem at_ answered
  | sub mem call entry ends => exact .sub mem call entry ends
  | claim mem _ _ _ _ => exact absurd mem List.not_mem_nil
  | record mem call entry run at_ => exact .record mem call entry run at_

/-- **The ends of the run are the row's.** -/
theorem refused_row (hL : ListPlaced) {k : Nat} {s0 st : MachineState} (hpc : s0.pc = Kraken.label! proveSym) (hr : Reaches s0 st) (h : Refused k s0 st) :
    ∃ calls, keccakJobAllocs calls ∧ StageStop { stageOf WitnessProve.code k 0 WitnessProve.code.length with disps := [⟨Kraken.label! proveSym, calls⟩] } s0 st := by
  rcases h with h | ⟨kT, kn, hT, hn, h⟩
  · obtain ⟨kT, hT⟩ := placed_in hL 6 18 rfl rfl
    obtain ⟨kn, hn⟩ := placed_in hL 3 2 rfl rfl
    obtain ⟨calls, hc, -⟩ := foldCalls_jobs hL hT hn
    exact ⟨calls, hc, stageStop_disps h⟩
  · obtain ⟨calls, hc, h'⟩ := foldCalls_jobs hL hT hn
    exact ⟨calls, hc, .claim (List.mem_singleton_self _) (.refl _) hpc hr (h' st h)⟩

/-- **The whole of `Witness::prove`**: it returns with what the row promises, or an allocation was refused, given a whole layer's row and `open`'s contract for its callers. -/
theorem keccakReturn_of {rt : Runtime} {S0 Sw off : Nat} {tb cell : BitVec 64} (hlayer : LayerTablesAndPass rt S0 Sw tb cell off)
    (hopen : ∀ N X, openStack S0 ≤ N → X.tbs 0 = tb → X.cell = cell → X.off = off → OpenAbortSpec rt N X) : KeccakReturn rt S0 Sw tb cell off := by
  intro hB hO k hk S steps col c hS hb H
  have H' := H.atStack hS
  have hn := proveNeeds_of hB hO hS hb H' rfl (layerAt_of hlayer hB hO hS hb H') (openAt_of hopen hS H')
  have hpc : Kraken.label! proveSym = Host.addrOf k := hk.label (j := 0) rfl
  have h := prove_ends (c := Rows.atStack c S0) hk H'.pre hn
  rw [← hpc] at h
  exact (eventually_reaches h).mono fun st ⟨h, hr⟩ ↦ h.elim (fun h ↦ .inr (refused_row hB.list rfl hr h)) fun h ↦ .inl (reductionBack_of H' hO h)

end

end ProverX64V3Clmul.Shim.ProveJoin.Rows

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.keccakReturn_of
