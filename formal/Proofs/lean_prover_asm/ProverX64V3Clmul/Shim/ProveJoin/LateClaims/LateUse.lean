import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumRun
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Image
import ProverAsm.Verifier.X64.WeightsOf.Windows
import ProverAsm.Verifier.X64.WeightsOf.Spec
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# What the output claim's code asks, from the cut and the library

`out_use`: the library's functions, `weights_of` and its two window functions are in the program and meet their contracts; their tables and the table of the reductions' spill are in the file.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Bus (reduceNibbles)
open ProverAsm.Verifier.X64
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Protocol.Verifier

set_option maxRecDepth 4000

/-- The stack that a callee of this part may use, for the library's `S0`. -/
def outStack (S0 : Nat) : Nat := S0 + 632

/-- The two tables of windows. -/
abbrev winOut [Kraken.Labels] : BitVec 64 := addrOf outputWindowsTab
abbrev winIn [Kraken.Labels] : BitVec 64 := addrOf inputWindowsTab

theorem weights_tables : ∀ t ∈ weightsTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by decide +kernel
theorem weights_aligns : ∀ t ∈ weightsAligned, t ∈ proveImageAll.aligns := by decide +kernel
theorem window_tables : ∀ t ∈ ProverAsm.Statement.Build.X64.keccakWindowsTables, t ∈ proveImageAll.tables := by decide +kernel
theorem nib_table : (nibL, reduceNibbles) ∈ proveImageAll.tables ∧ (nibL, 16) ∈ proveImageAll.aligns ∧ reduceNibbles.length = 16 := by decide +kernel

section
variable [Host]

theorem weights_placed (h : PlacedCode.ListPlaced) : ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakWeightsOf.code k :=
  h (_, ProverX64V3Clmul.Verifier.KeccakWeightsOf.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 13) rfl, List.mem_of_getElem? (i := 20) rfl⟩)

theorem windows_placed (h : PlacedCode.MorePlaced) : (∃ k, Placed ProverX64V3Clmul.Verifier.KeccakOutputWordWindows.code k) ∧ ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakInputWordWindows.code k :=
  ⟨h (_, ProverX64V3Clmul.Verifier.KeccakOutputWordWindows.code) (List.mem_of_getElem? (i := 20) rfl), h (_, ProverX64V3Clmul.Verifier.KeccakInputWordWindows.code) (List.mem_of_getElem? (i := 21) rfl)⟩

variable {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

/-- **A window function's table**, for a function that meets its contract. -/
theorem win_use (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) {tab f : Label} {bs : List UInt8} {wins : Nat → List Window} {N len : Nat} (ht : (tab, bs) ∈ proveImageAll.tables) (hl : bs.length = 72 * N) (h0 : 0 < N)
    (his : tabIs bs N wins = true) (hf : WindowFnSpec 8 (addrOf tab) wins N f) (fit : WindowsFit wins N len) : WinUse S 8 σ' T' pool' wp' tb cell sc' own (atEntry mx m) (addrOf tab) f wins N len := by
  have hr : ∀ r ∈ (addrOf tab, 72 * N) :: ProverAsm.Statement.tableRegions weightsTables, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · have := table_fixed ht
      rw [hl] at this
      exact ⟨this, by show 0 < 72 * N; omega⟩
    · exact C.table_regions weights_tables r hr
  have hb : BytesAt m.dmem (addrOf tab) bs := (C.file.table _ ht).1
  have hw : NoWrap (addrOf tab) (72 * N) := C.link.noWrap _ (List.mem_append_left _ (hr _ List.mem_cons_self).1)
  exact ⟨hf, C.image_ro hr, C.fixed_got hr, fun d hd ↦ table_is (fun i hi ↦ (hd _ (ProverAsm.Bus.X64.BodyKit.inRange_lt' (hl ▸ hi))).trans (hb i hi)) hw his, fit⟩

/-- **What the output claim's code asks**, at a cut. -/
theorem out_use {Sw : Nat} (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) (B : BusCalls rt rt.budget Sw tb cell offS) (hS : rt.budget + 127424 ≤ S) :
    OutUse rt S (outStack rt.budget) 8 σ' T' pool' wp' tb cell sc' own (atEntry mx m) winOut winIn ∧
      WinUse S 8 σ' T' pool' wp' tb cell sc' own (atEntry mx m) winIn inWinL inputWordWindows 27 4096 ∧ NibUse S σ' T' pool' wp' tb cell sc' own (atEntry mx m) := by
  obtain ⟨-, -, cpy, -, -, -, mal, -, -, pm, fre, -⟩ := B.contracts.1
  obtain ⟨t4, t5, t6⟩ := nib_table
  have t1 := weights_tables
  have t2 := weights_aligns
  have t3 := window_tables
  obtain ⟨w1, w2, w3, w4⟩ := windows_tables
  obtain ⟨ka, pa⟩ := B.list (_, ProverX64V3Clmul.Isa.RustcRustAlloc.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 42) rfl⟩)
  obtain ⟨kw, pw⟩ := weights_placed B.list
  obtain ⟨⟨ko, po⟩, ki, pi⟩ := windows_placed B.more
  have k : rt.budget ≤ outStack rt.budget := Nat.le_add_right _ _
  have hn : (addrOf nibL, 16) ∈ proveImageAll.fixed := by have := table_fixed t4; rwa [t6] at this
  have hro : ∀ r ∈ [(addrOf nibL, 16)], r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact ⟨hn, show 0 < 16 by decide⟩
  refine ⟨⟨mal.up k, fre.up k, ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec pa (mal.up k) pm (by unfold outStack; omega), cpy.up k, WeightsOf.weightsSpec pw mal (show rt.budget + 624 ≤ rt.budget + 632 by omega) (show 8 + 624 ≤ rt.budget + 632 by omega), C.tables_at t1, fun t ht ↦ C.link.align _ (t2 t ht), ?_, ?_⟩, ?_,
    ⟨C.image_ro hro, (C.file.table _ t4).1, C.link.align _ t5⟩⟩
  · exact win_use C (t3 _ List.mem_cons_self) w3 (by decide) w1 (outputWindows_fn po le_rfl) outputWindows_fit
  · unfold outStack; omega
  · exact win_use C (t3 _ (List.mem_cons_of_mem _ List.mem_cons_self)) w4 (by decide) w2 (inputWindows_fn pi le_rfl) inputWindows_fit

end

#guard_axioms out_use

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
