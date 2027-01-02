module

public import ProverAsm.Bus.X64.Balance.ReturnRow
public import ProverAsm.Bus.X64.Balance.Trees.Model
public import ProverAsm.Contract.Bus.Rows.Products
import ProverAsm.Bus.X64.Balance.Runs.AtDrawn
import ProverAsm.Bus.X64.Balance.Runs.BuiltAll
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Balance.Runs.GrpEnd
import ProverAsm.Bus.X64.Balance.Runs.Tasks
import ProverAsm.Bus.X64.Balance.Trees.Glue
import ProverAsm.Bus.X64.Balance.Trees.Products
import ProverAsm.Bus.X64.Balance.Leaves.RunProof
import ProverAsm.Bus.X64.Balance.AtPoint
import ProverAsm.Bus.X64.Balance.Forms.Join
import ProverAsm.Bus.X64.Balance.Share.Begin
import ProverAsm.Bus.X64.Balance.Return
import ProverAsm.Bus.X64.LeafFns.Layout.Abort
import ProverAsm.Bus.X64.LeafFns.Push.Abort
import ProverAsm.Bus.X64.Sort.MainB.Closed
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `leaf::prove_balance` from its entry

The stretches between the cuts of `CutState.lean`, joined. Each row's run ends at the row's cut or at a refused allocation (`BalanceRefused`).

- `to_products`, `leaves_at_products_call` (C8.02): from the entry to the call of `prove_products_with`, 3466. The premise `HonestRoots` is a theorem of `Proofs/prover_end`.
- `to_claims`, `decomposition_loop` (C8.06): to the end of the loop over the sides, 5321. Its premises are the row of `prove_products_with` (`ProductsReturn`, C8.05) and the loop itself (`SidesRun`).
- `to_return`, `bytecode_share_return` (C8.07): to the return, with the same premises.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages
open ProverAsm.Contract.Bus.Callees (PushTermsAbort FillSpec)
open ProverAsm.Bus.X64.Balance.Trees (HonestRoots)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Protocol.Compile (Sponge)
open LeanVM.Protocol.Verifier (ColumnClaim)
open LeanVM.Prover (BusForm)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- The state at the entry of the call `c`. -/
def Call.start [Kraken.Labels] (c : Call) : MachineState := ⟨c.m0, Kraken.label! proveBalanceLabel⟩

/-- **The loop over the three sides** (directives 4805 to 5321), in a run from the entry: from its head with no side done it comes to its end with the three sides decomposed, or an allocation was refused.

Open premise of `to_claims` and `to_return`. Writer: the proof of the loop (`Balance/Decompose`). -/
def SidesRun [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed balanceCode k → ∀ c : Call, c.rt = rt → c.tb = tb → c.cell = cell → busStack S0 ≤ c.S → c.rt.budget = S0 → c.sc.off = offS → AtEntry c →
    ∀ F z Fs Cs pv s sp bytes σ' lines st, AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines st.data → st.pc = Host.addrOf (k + 4805) → Reaches c.start st →
      Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5321) ∧ ∃ Fs Cs pv' fs cs sp' bytes' σ'' lines', AtClaims c F z Fs Cs pv' s fs cs sp' bytes' σ'' lines' st'.data) ∨ BalanceRefused k c.start st') st

end

public section

section
variable [Host] {k S0 Sw offS : Nat} {c : Call}

/-! ## The callees, from the placed code and the library -/

/-- `leaf::layout` and the sort in it, with 23488 bytes of stack more than the library's. -/
theorem layout_or (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) : LeafLayoutOr AllocAbort c.rt (S0 + 23488) := by
  obtain ⟨-, -, hcpy, -, -, -, hmal, hcal, -, -, hfree, -⟩ := hB.contracts.1
  obtain ⟨_, h1⟩ := placed_at hB (d := 0) (i := 62) (P := ProverX64V3Clmul.Bus.LeafLayout.code) rfl rfl
  obtain ⟨_, h2⟩ := placed_at hB (d := 13) (i := 55) (P := ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code) rfl rfl
  obtain ⟨_, h3⟩ := placed_at hB (d := 13) (i := 59) (P := ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code) rfl rfl
  obtain ⟨_, h4⟩ := placed_at hB (d := 13) (i := 62) (P := ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code) rfl rfl
  obtain ⟨_, h5⟩ := placed_at hB (d := 13) (i := 61) (P := ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code) rfl rfl
  obtain ⟨_, h6⟩ := placed_at hB (d := 13) (i := 60) (P := ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code) rfl rfl
  obtain ⟨_, h7⟩ := placed_at hB (d := 13) (i := 56) (P := ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code) rfl rfl
  obtain ⟨_, h8⟩ := placed_at hB (d := 13) (i := 57) (P := ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code) rfl rfl
  obtain ⟨_, h9⟩ := placed_at hB (d := 13) (i := 58) (P := ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code) rfl rfl
  exact ProverAsm.Bus.X64.LeafLayout.leafLayout_abort h1 h2 h3 h4 h5 h6 h7 h8 h9 hmal hcal hfree (hcpy.up (S' := S0 + 1280) (by omega)) (by omega) (by omega) (by omega)

/-- What the stretch of the sides' blocks calls. -/
theorem bltLib_of (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (s0 : MachineState) : BltLib k (S0 + 272) c s0 := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, hre, -⟩ := hB.contracts.1
  have hg := placed_at hB (d := 10) (i := 13) (P := ProverX64V3Clmul.Runtime.FinishGrowCore.code) rfl rfl
  obtain ⟨_, h1⟩ := placed_at hB (d := 0) (i := 74) (P := ProverX64V3Clmul.Bus.LeafPushTerms.code) rfl rfl
  obtain ⟨_, h2⟩ := placed_at hB (d := 0) (i := 42) (P := ProverX64V3Clmul.Bus.LeafAddTerm.code) rfl rfl
  obtain ⟨_, h3⟩ := placed_at hB (d := 0) (i := 75) (P := ProverX64V3Clmul.Bus.LeafSourceGrowOne.code) rfl rfl
  obtain ⟨_, h4⟩ := id hg
  exact ⟨hE, hp, leafJob_allocs hB.list, hmal.up (by omega), hcpy.up (by omega), ProverAsm.Bus.X64.LeafFns.Push.push_abort h1 h2 h3 h4 hmal hre (Nat.le_refl _),
    block_grow (placed_at hB (d := 0) (i := 68) rfl rfl) hg (hmal.up (by omega)) (hre.up (by omega)), by omega⟩

/-- The stable sort of a group's blocks. -/
theorem drift_of (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) : ProverAsm.Contract.Sort.BlocksHoleSpec ProverAsm.Contract.Sort.driftsortBlocksLabel c.rt (S0 + 15072) 21 201 := by
  obtain ⟨-, -, hcpy, -⟩ := hB.contracts.1
  exact ProverAsm.Bus.X64.Sort.MainB.driftsort_closed ⟨placed_at hB (d := 0) (i := 66) rfl rfl, placed_at hB (d := 0) (i := 67) rfl rfl, placed_at hB (d := 0) (i := 64) rfl rfl, placed_at hB (d := 0) (i := 63) rfl rfl⟩
    (placed_at hB (d := 0) (i := 72) rfl rfl) hcpy (by omega) (by decide)

/-- **The dispatch of the leaves and the serial pass** (directives 2457 to 3089), from the library: a claim has the 68848 bytes of stack that `BusCalls` asks of a worker. -/
theorem tasks_to_leaves (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) {F : Fix} {B : Blk} {V : Lev} {G : Grp}
    {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState} (h : AtTasks c F B V G ts s sp σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 2457)) (hr : Reaches c.start st) :
    Eventually (step1 Host.exe) (fun st' ↦ BalanceRefused k c.start st' ∨ st'.pc = Host.addrOf (k + 3089) ∧ (∃ σ2 l2, AtLeaves c F B V G ts s sp σ2 l2 st'.data) ∧ Reaches c.start st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  obtain ⟨-, -, hcpy, -, -, -, hmal, -, -, hpma, hfree, -, htls, hplt, -⟩ := hB.contracts.1
  obtain ⟨kf, hf⟩ := bus_placed hB.list (b := 43) (l := ProverX64V3Clmul.Bus.LeafBlockFill.entryLabel) (F := ProverX64V3Clmul.Bus.LeafBlockFill.code) rfl
  obtain ⟨_, ht⟩ := placed_at hB (d := 0) (i := 0) (P := ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.code) rfl rfl
  obtain ⟨_, hi⟩ := placed_at hB (d := 0) (i := 29) (P := ProverX64V3Clmul.Bus.GkrProductsInto.code) rfl rfl
  obtain ⟨_, hk⟩ := placed_at hB (d := 0) (i := 81) (P := ProverX64V3Clmul.Bus.ProductsIntoClosure0.code) rfl rfl
  have hd := hB.contracts.2.1 (S0 + 68848) (by omega) hB.worker
  rw [← ho] at hd
  refine ProverAsm.Bus.X64.Balance.Trees.tasks_leaves (Sl := S0) (Sd := S0 + 68848) (Sr := S0 + 4096) hp hE hpc h rfl hr htls hplt hd
    (ProverAsm.Bus.X64.Balance.Leaves.leavesRun ht hf hi hk (Sr := S0) (S' := S0 + 4096) (by omega) (by omega) (by omega) (by show S0 + 4096 + 64752 ≤ S0 + 68848; omega) _)
    (ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts (by rw [hbud]; exact hB.contracts.1) (by rw [hbud]; exact hB.df.bcmp)) (fun _ hs _ h ↦ ?_) hf
    (fun cur ↦ ProverAsm.Bus.X64.ProductsInto.products_into_ret hi hk hcpy (by omega) (by omega) cur) (ProverAsm.Bus.X64.LeafFill.fill_spec hf hmal hpma hfree (by omega)) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨⟨_, _⟩, -, hs⟩ := List.mem_filterMap.1 hs
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hs
  exact h.symm

/-! ## The runs -/

/-- **From the entry to the call of `prove_products_with`** (3466), or a refused allocation. -/
theorem to_products (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hroots : HonestRoots) :
    Eventually (step1 Host.exe) (fun st ↦ ((∃ F g s sp σ' lines, AtProducts k c F g s sp σ' lines st) ∧ Reaches c.start st) ∨ BalanceRefused k c.start st) c.start := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  refine (eventually_reaches (drawn_step hB (layout_or hB) (by omega) (by omega) hp hS hE)).bind fun st1 ⟨h1, r1⟩ ↦ h1.elim (fun ⟨p1, F, s, sp, σ1, l1, h1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine (built_step (bltLib_of hB hp hS hE c.start) h1 p1 r1).bind fun st2 h2 ↦ h2.elim (fun h ↦ .done _ (.inr h)) fun ⟨⟨F2, B, σ2, h2⟩, p2, r2⟩ ↦ ?_
  refine (eventually_reaches (levels_step hB hp hS hE h2 p2 r2)).bind fun st3 ⟨h3, r3⟩ ↦ h3.elim (fun ⟨p3, V, σ3, h3⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine groups_step hB (drift_of hB) hp hS hE h3 p3 (r2.trans r3) (fun _ h ↦ .inr h) fun G σ4 st4 h4 p4 r4 ↦ ?_
  refine (eventually_reaches (tasks_step hB hp hS hE h4 p4 r4)).bind fun st5 ⟨h5, r5⟩ ↦ h5.elim (fun ⟨p5, ts, σ5, h5⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine (tasks_to_leaves hB hp hS hbud ho hE h5 p5 (r4.trans r5)).bind fun st6 h6 ↦ h6.elim (fun h ↦ .done _ (.inr h)) fun ⟨p6, ⟨σ6, l6, h6⟩, r6⟩ ↦ ?_
  exact (ProverAsm.Bus.X64.Balance.Trees.leaves_products hB hp hS hE hroots p6 h6 r6).mono fun st7 h7 ↦ h7.elim .inr fun ⟨_, σ7, h7, r7⟩ ↦ .inl ⟨⟨_, _, _, _, σ7, _, h7⟩, r7⟩

/-- **From the entry to the end of the loop over the sides** (5321), or a refused allocation. -/
theorem to_claims (hP : ProductsReturn c.rt S0 Sw c.tb c.cell offS) (hL : SidesRun c.rt S0 Sw c.tb c.cell offS) (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0)
    (ho : c.sc.off = offS) (hE : AtEntry c) (hroots : HonestRoots) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5321) ∧ (∃ F z Fs Cs pv s fs cs sp bytes σ' lines, AtClaims c F z Fs Cs pv s fs cs sp bytes σ' lines st.data) ∧ Reaches c.start st) ∨ BalanceRefused k c.start st) c.start := by
  refine (to_products hB hp hS hbud ho hE hroots).bind fun st1 h1 ↦ h1.elim (fun ⟨⟨F, g, s, sp, σ1, l1, h1⟩, r1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine (eventually_reaches (products_step hP hB hS hbud ho hE h1 r1)).bind fun st2 ⟨h2, r2⟩ ↦ h2.elim (fun ⟨p2, z, pv, s2, sp2, b2, σ2, l2, -, -, h2⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  have r2 := r1.trans r2
  refine (eventually_reaches (forms_step hB hp hS hE h2 p2 r2)).bind fun st3 ⟨h3, r3⟩ ↦ h3.elim (fun ⟨p3, Fs, Cs, σ3, h3⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  have r3 := r2.trans r3
  exact (eventually_reaches (hL hB k hp c rfl rfl rfl hS hbud ho hE _ _ _ _ _ _ _ _ _ _ _ h3 p3 r3)).mono fun st4 ⟨h4, r4⟩ ↦
    h4.imp_left fun ⟨p4, Fs, Cs, pv, fs, cs, sp, bytes, σ4, l4, h4⟩ ↦ ⟨p4, ⟨_, _, Fs, Cs, pv, _, fs, cs, sp, bytes, σ4, l4, h4⟩, r3.trans r4⟩

/-- **From the entry to the return**, or a refused allocation. -/
theorem to_return (hP : ProductsReturn c.rt S0 Sw c.tb c.cell offS) (hL : SidesRun c.rt S0 Sw c.tb c.cell offS) (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0)
    (ho : c.sc.off = offS) (hE : AtEntry c) (hroots : HonestRoots) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ z Fs Cs pv s sp bytes σ', AtReturn c z Fs Cs pv s sp bytes σ' st) ∨ BalanceRefused k c.start st) c.start := by
  refine (to_claims hP hL hB hp hS hbud ho hE hroots).bind fun st1 h1 ↦ h1.elim (fun ⟨p1, ⟨F, z, Fs, Cs, pv, s, fs, cs, sp, bytes, σ1, l1, h1⟩, r1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine (eventually_reaches (Share.shares_step hB hS hbud ho hE hp h1 p1 r1)).bind fun st2 ⟨h2, r2⟩ ↦ h2.elim (fun ⟨p2, wb, sb, pv2, ws, ss, sp2, b2, σ2, l2, h2⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  exact (folded_step hB hp hS hE h2 p2 (r1.trans r2)).mono fun st3 h3 ↦ h3.imp_left fun ⟨pv3, sp3, b3, σ3, h3⟩ ↦ ⟨_, _, _, pv3, _, sp3, b3, σ3, h3⟩

end

/-! ## The rows -/

section
variable [Host] {rt : Runtime} {S0 Sw offS : Nat} {tb cell : BitVec 64}

/-- **C8.02**, from that the push and the pull tree of an honest run have one root. -/
theorem leaves_at_products_call (hroots : HonestRoots) : LeavesAtProductsCall rt S0 Sw tb cell offS := fun hB _ hp S σ T pool wp sc a m0 hS hbud ho hC ↦
  let c : Call := ⟨rt, S, σ, T, pool, wp, tb, cell, sc, a, m0⟩
  have hE : AtEntry c := ⟨hC⟩
  (to_products (c := c) hB hp hS hbud ho hE hroots).mono fun _ h ↦ h.imp_left fun ⟨⟨_, _, _, _, _, _, h⟩, _⟩ ↦ h.row hE

/-- **C8.06**, from C8.05 and the loop over the sides. -/
theorem decomposition_loop (hroots : HonestRoots) (hP : ProductsReturn rt S0 Sw tb cell offS) (hL : SidesRun rt S0 Sw tb cell offS) : DecompositionLoop rt S0 Sw tb cell offS := fun hB _ hp S σ T pool wp sc a m0 hS hbud ho hC ↦
  let c : Call := ⟨rt, S, σ, T, pool, wp, tb, cell, sc, a, m0⟩
  have hE : AtEntry c := ⟨hC⟩
  (to_claims (c := c) hP hL hB hp hS hbud ho hE hroots).mono fun _ h ↦ h.imp_left fun ⟨hpc, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩, _⟩ ↦ ⟨hpc, h.row hE⟩

/-- **C8.07**, from C8.05 and the loop over the sides. -/
theorem bytecode_share_return (hroots : HonestRoots) (hP : ProductsReturn rt S0 Sw tb cell offS) (hL : SidesRun rt S0 Sw tb cell offS) : BytecodeShareReturn rt S0 Sw tb cell offS := fun hB _ hp S σ T pool wp sc a m0 hS hbud ho hC ↦
  let c : Call := ⟨rt, S, σ, T, pool, wp, tb, cell, sc, a, m0⟩
  have hE : AtEntry c := ⟨hC⟩
  (to_return (c := c) hP hL hB hp hS hbud ho hE hroots).mono fun _ h ↦ h.imp_left fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦ h.back_row

end

#guard_axioms leaves_at_products_call
#guard_axioms decomposition_loop
#guard_axioms bytecode_share_return

end

end ProverAsm.Bus.X64.Balance.CutState
