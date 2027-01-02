module

public import ProverAsm.Commit.X64.Rows.L0Handoff
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Commit.X64.Rows.Whole
public import ProverAsm.Commit.X64.Rows.BrLink
import ProverX64V3Clmul.Hints.ReservePcs
import ProverX64V3Clmul.Ntt.GatheredRun.Closed
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Runtime.X64.Budget
import ProverAsm.Heavy

/-!
# C4.08: `rows` for a codeword that is kept

`selected_kept_off`, `selected_kept`: the run of `rows` from its entry to its return, to a failed allocation or to the C library's `abort`, for a codeword that is kept whole
(tag 0) or before its deep layers (tag 1), from the placed code and the library's contracts. A codeword that is not kept
(tag 2) is not here.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64 (proverDirs proverFunctions)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Commit.X64.Rows LeanVM.Parameters

public section

variable [Host] {rt : Runtime} {S S0 Sw : Nat}

theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}
    (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, NativeRustcX64.Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **What the dispatches of `rows` take**, from the placed code and the contracts at `S0`, for the runtime whose budget is
`S0`. -/
theorem rowsEnv_of (hl : ListPlaced) {cell tb : BitVec 64} {off : Nat} (hR : RuntimeContracts rt S0 Sw tb cell off)
    (hbc : BcmpSpecDf S0) (hS : S0 + 3560 ≤ S) (hSw : S0 + 2192 ≤ Sw) :
    ∃ ka kf kr, RowsEnv (rt.withBudget S0) S cell tb off ka kf kr 1824 (S0 + 2192) S0 := by
  obtain ⟨ka, hka⟩ := placed_at hl 11 (b := 1) (F := ProverX64V3Clmul.Std.AllocGlobal2.code) rfl rfl
  obtain ⟨kf, hkf⟩ := placed_at hl 11 (b := 31) (F := ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) rfl rfl
  obtain ⟨kr, hkr⟩ := placed_at hl 10 (b := 45) (F := ProverX64V3Clmul.Runtime.Register.code) rfl rfl
  obtain ⟨_, h1⟩ := placed_at hl 7 (b := 26) (F := ProverX64V3Clmul.Ntt.StageFill.code) rfl rfl
  obtain ⟨_, h2⟩ := placed_at hl 7 (b := 1) (F := ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code) rfl rfl
  obtain ⟨_, h3⟩ := placed_at hl 7 (b := 21) (F := ProverX64V3Clmul.Ntt.RunLayersClosure2.code) rfl rfl
  obtain ⟨_, h4⟩ := placed_at hl 7 (b := 22) (F := ProverX64V3Clmul.Ntt.RunLayersClosure3.code) rfl rfl
  obtain ⟨_, h5⟩ := placed_at hl 7 (b := 23) (F := ProverX64V3Clmul.Ntt.RunLayersClosure4.code) rfl rfl
  obtain ⟨_, h6⟩ := placed_at hl 7 (b := 4) (F := ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code) rfl rfl
  have hB := hR.withBudget
  have eb : (rt.withBudget S0).budget = S0 := rfl
  exact ⟨ka, kf, kr,
    { reserve := hka
      grow := hkf
      register := hkr
      layers := ProverX64V3Clmul.Ntt.GatheredRun.NumPlaced.live ⟨h1, h2, h3, h4, h5, h6⟩ (Nat.le_refl _)
      tlsStack := by omega
      claimStack := by omega
      budget := by rw [eb]; omega
      layersStack := by rw [eb]; omega
      tls := (ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hB.1 hbc).tls
      lib := ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hB.1 hbc
      drain := hB.2.1 _ (by omega) hSw }⟩

/-- **`rows` of a codeword that is kept** returns with the rows, in a block that is no line of a scratch, or the process ends: at a failed allocation, or at the C library's
own `abort`, where a worker registers a thread-local's destructor and there is no memory for the record. -/
theorem selected_kept_off (hl : ListPlaced) {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {kr N start n : Nat} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m : MachineData}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr)
    (hR : RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off) (hbc : BcmpSpecDf S0) (hS : S0 + 3560 ≤ S)
    (hSw : S0 + 2192 ≤ Sw) (hpre : RowsPre rt S σ T pool wp cell sc N start n lane msg ps m)
    (hmore : RowsMore S σ T pool wp sc N n ps m)
    (ht : UsizeAt m.dmem (reg m .rdx) 0 ∨ UsizeAt m.dmem (reg m .rdx) 1) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      RowsPostOff rt S σ T pool wp cell sc N start n lane ps m st.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st ∨ LibAbort st)
      ⟨m, Kraken.label! rowsLabel⟩ := by
  have hB := hR.withBudget
  obtain ⟨-, -, hcpy, hmv, hset, -, hmal, hcal, hre, -, hfree, -⟩ := hB.1
  rw [show Kraken.label! rowsLabel = Host.addrOf (kr + 0) from hp.label (j := 0) rfl]
  rcases ht with h0 | h1
  · exact rows_whole (rt := rt.withBudget S0) (Sr := S0) hp hmal hcpy (by omega) hpre hmore h0 |>.mono fun _ h => h.imp_right .inl
  · obtain ⟨ka, kf, kg, hE⟩ := rowsEnv_of hl hR hbc hS hSw
    obtain ⟨kb, hkb⟩ := placed_at hl 7 (b := 12) (F := ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code) rfl rfl
    have hL : ProverX64V3Clmul.Execute.LibSpecs (rt.withBudget S0) S0 := ⟨hmal, hcal, hre, hfree, hcpy, hmv, hset⟩
    exact rows_before (rt := rt.withBudget S0) (Sr := S0 + 128) hp (hmal.up (by omega)) (hfree.up (by omega))
      (ProverX64V3Clmul.Hints.reserve_pcs_few hE.reserve hE.grow hL (Nat.le_refl _) (by decide) (by decide) (by decide)
        (by decide)) (by omega) hE hkb (hkb.label (j := 0) rfl) hpre hmore h1

/-- **`rows` of a codeword that is kept** returns with the rows, or the process ends: at a failed allocation, or at the C library's
own `abort`, where a worker registers a thread-local's destructor and there is no memory for the record. -/
theorem selected_kept (hl : ListPlaced) {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {kr N start n : Nat} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m : MachineData}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr)
    (hR : RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off) (hbc : BcmpSpecDf S0) (hS : S0 + 3560 ≤ S)
    (hSw : S0 + 2192 ≤ Sw) (hpre : RowsPre rt S σ T pool wp cell sc N start n lane msg ps m)
    (hmore : RowsMore S σ T pool wp sc N n ps m)
    (ht : UsizeAt m.dmem (reg m .rdx) 0 ∨ UsizeAt m.dmem (reg m .rdx) 1) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      RowsPost rt S σ T pool wp cell sc N start n lane ps m st.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st ∨ LibAbort st)
      ⟨m, Kraken.label! rowsLabel⟩ :=
  (selected_kept_off hl hp hR hbc hS hSw hpre hmore ht).mono fun _ h => h.imp_left fun h => ⟨h.1, h.2.1, h.2.2.rows⟩

end

#guard_axioms selected_kept_off

#guard_axioms selected_kept

end Deployment.C4.Target
