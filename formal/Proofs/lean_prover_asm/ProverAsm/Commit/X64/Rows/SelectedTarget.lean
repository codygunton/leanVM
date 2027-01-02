module

public import ProverAsm.Commit.X64.Rows.L0Handoff
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Commit.X64.Rows.Whole
public import ProverAsm.Runtime.X64.OnceState
import ProverAsm.Commit.X64.Rows.L0Enter
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Commit.X64.Rows.SelectedBody
import ProverAsm.Commit.X64.Rows.RbEnd
import ProverAsm.Commit.X64.RebuildNext.Spec
import ProverAsm.Runtime.X64.Budget
import ProverAsm.Bus.X64.Kit
import ProverX64V3Clmul.Hints.ReservePcs
import ProverAsm.Heavy

/-!
# C4.08: the L0 call of `rows`

`SelectedRowsBody_holds`: the run of `rows` at the call's arguments, from its entry to its return with the rows of the
committed witness, to a failed allocation or to the C library's `abort`, for each of the codeword's tags. `SelectedRowsAtL0_holds`: the same from the
caller's state after `group_positions` has returned. Both other ends are a want of memory: the kernel refuses the process the
memory, and `handle_alloc_error` ends it, or glibc itself does, where a worker registers a destructor (`LibAbort`). Two states at the
group's return meet all that `SelectedRowsAtL0` asks of the state: `ProverAsm/Witness/RowsL0.lean` for a codeword kept whole, with
one thread, and `ProverAsm/Witness/RowsL0Two.lean` for one that is not kept, with two.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **Every ingested function of the pinned prover is placed** (P.10's `ListPlaced` and `MorePlaced`). -/
structure ProverCode [Host] : Prop where
  list : ListPlaced
  more : MorePlaced

/-- **The placed code and the runtime's contracts**, at `S0` bytes of the library's stack and `Sw` bytes of a worker's. -/
structure CodeAndRuntime [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  code : ProverCode
  contracts : RuntimeContracts rt S0 Sw tb cell off

/-- **C4's `rows` and what it calls**: the code and the runtime, `cxa`: the link environment's `__cxa_thread_atexit_impl`
resolved to a nonzero address (`CxaThreadAtexitLinked`, `formal/LIMITATIONS.md`), so `register` takes its head and never its
fallback, and `bcmp`: the contract of `bcmp` with the direction flag clear at its return; `rows` does not call it, but the
bundle of the memory functions of a claim on one thread (`MemSpecs`) has it. -/
structure RowsCalls [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop
    extends CodeAndRuntime rt S0 Sw tb cell off where
  cxa : CxaThreadAtexitLinked
  bcmp : BcmpSpecDf S0

/-- C4.08 — `pcs/src/ntt/openings.rs::rows`, applied at `pcs/src/whir.rs::recursive_prover_with_prepared_basis`'s
L0 `rows(&codeword, &stack, &group)` call. `w` is the committed witness (the stack C4.07's commit encoded, a ghost);
`msg` is the call's message argument, `w` for a `Nothing` codeword and empty otherwise (`L0RowsMsg`); the lanes
`lane` are `w`'s. `ProverDataAt` fixes the actual NTT, codeword and cut tree of `w`;
`RowsPre` supplies named bounds for the machine body (including duplicates for general callers).
C4.07/C5.05 must transfer the retained packet to this call and C12.13 supplies the rows dispatch.
The body relation reuses `ProverAsm.Statement.Commit.X64.RowsSpec`'s `RowsPre`/`RowsPost`
(`Bridge/ProverAsm/Statement/Commit/X64.lean`), restricted to the actual L0 backing but quantified
over all sorted live positions, including duplicates. The host places `rows` and every function it
calls (`Rebuild::run`'s closure, the `for_each` closures, `Rebuild::new`'s map, `run_layers` and its
closures, `Stage::fill`, `twiddle`, `drain`, the pool's and the topology's `OnceLock` inits, the drop
glues, `do_reserve_and_handle`, `finish_grow`, `lock_contended`, `Once::call`), under the runtime's
contracts (`RowsCalls`). `run_layers`' code is placed there too, so its contract is no premise. `S` has
the frames of `rows`, of the claim that its dispatch runs on the caller's stack, and of `run_layers`; `Sw` the claim's on a
worker. `RowsMore` has what the code needs and `RowsPre` does not say. The other ends are a failed allocation
(`AllocAbort`) and the C library's `abort`, where a worker registers a destructor and there is no memory for the record
(`LibAbort`). This body does not produce its own arguments. -/
def SelectedRowsBody [Host] : Prop :=
  ∀ (rt : Runtime) (S S0 Sw : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
      (kr logN ρ : Nat) (b : ProverAsm.Statement.Whir.DataBufs) (packet : BitVec 64)
      (w msg : List K) (positions : List Nat),
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr →
    RowsCalls rt S0 Sw (sc.tbs 0) cell sc.off → S0 + 3560 ≤ S → S0 + 2192 ≤ Sw →
    let N := logN - 6 + ρ
    let rows := 2 ^ (logN - 6)
    let nLanes := w.length / rows
    let rw := rowWordsOf nLanes
    let lane := laneMsg w nLanes rw rows
    ProverAsm.Runtime.SpecOr ProverX64V3Clmul.Runtime.MemoryAbort (Kraken.label! rowsLabel)
      (fun m => ProverAsm.Statement.Whir.ProverDataAt m.dmem packet b logN ρ w ∧
        L0RowsBacking m.dmem packet T N ρ rw nLanes ∧
        0 < nLanes ∧ nLanes ≤ rw ∧ w.length = nLanes * rows ∧ L0RowsMsg m.dmem packet w msg ∧
        reg m .rdx = packet ∧ reg m .rsi = off packet 72 ∧
        RowsPre rt S σ T pool wp cell sc N ρ rw lane msg positions m ∧
        ProverAsm.Commit.X64.Rows.RowsMore S σ T pool wp sc N rw positions m)
      (RowsPost rt S σ T pool wp cell sc N ρ rw lane positions)

/-- C4.08, caller composition: use the producer and selected-row body on one placed run from the
group return at 3283 to the L0 `rows` return at 3293. The rows are those of the committed witness `w`;
the call's message is empty unless the codeword is `Nothing` (`L0RowsMsg`), which no guest at
logN < 26 reaches. The deeper call (assembly line 290415, `LigeroWitness::opened_words`) uses a
different function and an empty message and is not credited to this row. -/
def SelectedRowsAtL0 [Host] : Prop :=
  RowsPreAtL0 → SelectedRowsBody →
  ∀ (rt : Runtime) (S S0 Sw : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
      (k kr logN ρ : Nat) (b : ProverAsm.Statement.Whir.DataBufs) (w msg : List K) (qs : List Nat)
      (stackPtr groupPtr : BitVec 64) (m : MachineData),
    Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr →
    RowsCalls rt S0 Sw (sc.tbs 0) cell sc.off → S0 + 3560 ≤ S → S0 + 2192 ≤ Sw →
    L0RowsHandoff rt S σ T pool wp cell sc logN ρ b w msg qs stackPtr groupPtr m →
    let rows := 2 ^ (logN - 6)
    let nLanes := w.length / rows
    let rw := rowWordsOf nLanes
    Eventually (step1 Host.exe) (fun entry => entry.pc = Kraken.label! rowsLabel ∧
      reg entry.data .rdi = frameAt m 256 ∧
      Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.MemoryAbort st ∨ st.pc = Host.addrOf (k + 3293) ∧
        rspOf st.data = rspOf m ∧
        RowsPost rt S σ T pool wp cell sc (logN - 6 + ρ) ρ rw (laneMsg w nLanes rw rows)
          (l0Positions logN ρ w qs) entry.data st.data) entry) ⟨m, Host.addrOf (k + 3283)⟩

end

public section

open ProverAsm.Commit.X64.Rows

private theorem usize_eq {d : DataMem} {a : BitVec 64} {v v' : Nat} (h : UsizeAt d a v) (h' : UsizeAt d a v') : v = v' :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h').2

/-- **`rows` of the committed witness returns with the opened rows**, in a block that is no line of a scratch, or the process ends at a failed allocation or at the C library's `abort`. -/
theorem selectedRowsBody_off [Host] :
    ∀ (rt : Runtime) (S S0 Sw : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
        (kr logN ρ : Nat) (b : ProverAsm.Statement.Whir.DataBufs) (packet : BitVec 64)
        (w msg : List K) (positions : List Nat),
      Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr →
      RowsCalls rt S0 Sw (sc.tbs 0) cell sc.off → S0 + 3560 ≤ S → S0 + 2192 ≤ Sw →
      let N := logN - 6 + ρ
      let rows := 2 ^ (logN - 6)
      let nLanes := w.length / rows
      let rw := rowWordsOf nLanes
      let lane := laneMsg w nLanes rw rows
      ProverAsm.Runtime.SpecOr ProverX64V3Clmul.Runtime.MemoryAbort (Kraken.label! rowsLabel)
        (fun m => ProverAsm.Statement.Whir.ProverDataAt m.dmem packet b logN ρ w ∧
          L0RowsBacking m.dmem packet T N ρ rw nLanes ∧
          0 < nLanes ∧ nLanes ≤ rw ∧ w.length = nLanes * rows ∧ L0RowsMsg m.dmem packet w msg ∧
          reg m .rdx = packet ∧ reg m .rsi = off packet 72 ∧
          RowsPre rt S σ T pool wp cell sc N ρ rw lane msg positions m ∧
          ProverAsm.Commit.X64.Rows.RowsMore S σ T pool wp sc N rw positions m)
        (ProverAsm.Commit.X64.Rows.RowsPostOff rt S σ T pool wp cell sc N ρ rw lane positions) := by
  intro rt S S0 Sw σ T pool wp cell sc kr logN ρ b packet w msg positions hp hC hS hSw N rows nLanes rw' lane m
    ⟨hD, ⟨hdeep, hmaxG, htag⟩, hl0, hlr, hlen, hM, hdx, hsi, hpre, hmore⟩
  subst hdx
  by_cases h2 : UsizeAt m.dmem (reg m .rdx) 2
  swap
  · refine selected_kept_off hC.code.list hp hC.contracts hC.bcmp hS hSw hpre hmore ?_
    rcases htag with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd h h2
  have hmsg : msg = w := hM.1 h2
  have hl := hC.code.list
  obtain ⟨hnl, hr1, hr2, hr3, hr4⟩ : UsizeAt m.dmem (off (reg m .rdx) 48) nLanes ∧ RebuildsFromLanes T N rw' ρ := by
    rcases htag with h | ⟨h, -⟩ | ⟨-, h, h'⟩
    · exact absurd (usize_eq h h2) (by decide)
    · exact absurd (usize_eq h h2) (by decide)
    · exact ⟨h, h'⟩
  have hB := hC.contracts.withBudget
  obtain ⟨-, -, hcpy, hmv, hset, -, hmal, hcal, hre, -, hfree, -⟩ := hB.1
  have hL : ProverX64V3Clmul.Execute.LibSpecs (rt.withBudget S0) S0 := ⟨hmal, hcal, hre, hfree, hcpy, hmv, hset⟩
  have eb : (rt.withBudget S0).budget = S0 := rfl
  obtain ⟨ka, kf, kg, hE⟩ := rowsEnv_of hl hC.contracts hC.bcmp hS hSw
  obtain ⟨kb, hkb⟩ := placed_at hl 7 (b := 20) (F := ProverX64V3Clmul.Ntt.RunClosure02.code) rfl rfl
  obtain ⟨kl, hkl⟩ := placed_at hl 7 (b := 26) (F := ProverX64V3Clmul.Ntt.StageFill.code) rfl rfl
  obtain ⟨kd, hkd⟩ := placed_at hl 7 (b := 13) (F := ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code) rfl rfl
  obtain ⟨kn, hkn⟩ := placed_at hl 7 (b := 16) (F := ProverX64V3Clmul.Ntt.OpeningsRebuildNext.code) rfl rfl
  have hrw64 : rw' ≤ 64 := Nat.min_le_right _ _
  rw [show Kraken.label! rowsLabel = Host.addrOf (kr + 0) from hp.label (j := 0) rfl]
  refine rows_rebuilt (rt := rt.withBudget S0) (Sr := S0 + 128) (Sn := S0 + 208) hp (hmal.up (by omega)) (hfree.up (by omega))
    (ProverX64V3Clmul.Hints.reserve_pcs_few hE.reserve hE.grow hL (Nat.le_refl _) (by decide) (by decide) (by decide)
      (by decide)) (by omega) (ProverAsm.Commit.X64.RebuildNext.next_meets hkn (hmal.up (Nat.le_add_right _ 128)) (by omega))
    (by omega) hE hkb hkl (hkb.label (j := 0) rfl) hkd (hkd.label (j := 0) rfl) (by rw [eb]; omega) (by rw [eb])
    (by omega) hpre hmore h2 fun deep maxG nl hW => ?_
  have e1 : deep = planDeepStart T N rw' ρ := usize_eq hW.deepAt hdeep
  have e2 : maxG = planFit (2 ^ 17) rw' := usize_eq hW.maxAt hmaxG
  have e3 : nl = nLanes := usize_eq hW.lanesAt hnl
  have hfit : planFit (2 ^ 17) rw' < 19 := ProverAsm.Commit.X64.Keep.planFit_lt (by decide)
  have hdN := hW.deep_le
  subst e1 e2 e3
  exact
    { start_lt := hr1
      deep_le := hdN
      N_le := hW.N_le
      n8 := hr2
      n0 := Nat.lt_of_lt_of_le hl0 hlr
      three := by omega
      max := hr4
      few := by omega
      block := subBlock_small hrw64
      nl0 := hl0
      nl_le := hlr
      len := by rw [hmsg, show N - ρ = logN - 6 from Nat.add_sub_cancel _ _]; exact hlen
      fits := hW.fits }

/-- **`rows` of the committed witness returns with the opened rows**, or the process ends at a failed allocation or at the C library's `abort`. -/
theorem SelectedRowsBody_holds [Host] : SelectedRowsBody :=
  fun rt S S0 Sw σ T pool wp cell sc kr logN ρ b packet w msg positions hp hC hS hSw m h =>
    (selectedRowsBody_off rt S S0 Sw σ T pool wp cell sc kr logN ρ b packet w msg positions hp hC hS hSw m h).mono
      fun _ h => h.imp_left fun h => ⟨h.1, h.2.1, h.2.2.rows⟩

/-- **The L0 call of `rows`**, from the group's return to the call's. -/
theorem SelectedRowsAtL0_holds [Host] : SelectedRowsAtL0 := by
  intro hP hB rt S S0 Sw σ T pool wp cell sc k kr logN ρ b w msg qs stackPtr groupPtr m hp hpr hC hS hSw h rows nLanes rw'
  have hl0 := h.2.2.2.2.2.2.2.2.2.1
  have hlr := h.2.2.2.2.2.2.2.2.2.2.1
  have hlen := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hP rt S σ T pool wp cell sc k kr logN ρ b w msg qs stackPtr groupPtr m hp hpr hC.cxa h).mono
    fun st ⟨hpc, hret, hsp, hdi, hsi, hdx, _, _, hD, hL, hM, hpre, hmore⟩ => ⟨hpc, hdi, ?_⟩
  have hrun := hB rt S S0 Sw σ T pool wp cell sc kr logN ρ b (frameAt m 1504) w msg (l0Positions logN ρ w qs) hpr hC hS hSw
    st.data ⟨hD, hL, hl0, hlr, hlen, hM, hdx, ?_, hpre, hmore⟩
  · rw [show st = ⟨st.data, Kraken.label! rowsLabel⟩ from by rw [← hpc]]
    refine hrun.mono fun st' h' => h'.symm.imp id fun ⟨h1, h2, h3⟩ => ⟨h1.trans hret, h2.trans ?_, h3⟩
    rw [hsp]
    exact BitVec.sub_add_cancel _ _
  · rw [hsi]
    show _ = rspOf m + BitVec.ofNat 64 1504 + BitVec.ofNat 64 72
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl

end

#guard_axioms selectedRowsBody_off
#guard_axioms SelectedRowsBody_holds
#guard_axioms SelectedRowsAtL0_holds

end Deployment.C4.Target
