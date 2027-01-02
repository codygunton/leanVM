module

public import ProverAsm.Bus.X64.Table.Prove.Form.Record
public import ProverAsm.Bus.X64.BodyKit.ReserveFits
public import ProverX64V3Clmul.Execute.ExecOnce.LoopGrow
public import ProverAsm.Bus.X64.Sort.IpnU.Closed
public import ProverAsm.Contract.Bus.Rows.Balance
import ProverAsm.Bus.X64.Table.Prove.Form.Eight
import ProverAsm.Runtime.X64.Reach
import ProverX64V3Clmul.Execute.SegWalk.EventsFit
import ProverAsm.Heavy

/-!
# `Form::new` for the six tables (84 to 1180)

`forms`: from the head of the loop that builds the tables (`FormCut`) to its end (`FormsCut`), where the six tables are the model's. Each allocation can be refused; the code's panics there are not reached.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Statement.RawVec (coreReserveSym eventGrowOneSym)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open LeanVM.Parameters

set_option Elab.async false
set_option linter.unusedSectionVars false


open ProverAsm.Runtime.X64.FinishGrow (fg_spec fg_spec_verifier)

@[expose] public section

/-- **What `Form::new` calls**: the allocator with `Sm` bytes of stack, the growth of `Vec`s from their placed code, `memcpy`, and the placed code of `ipnsort<usize>` (50560 bytes more). -/
structure FormCallees [Host] (c : TCall) (Sm : Nat) : Prop where
  malloc : MallocSpec c.rt Sm
  calloc : CallocSpec c.rt Sm
  realloc : ReallocSpec c.rt Sm
  free : FreeSpec c.rt Sm
  memcpy : MemcpySpec c.rt Sm
  stack : Sm + 54512 ≤ c.S
  reserve : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveCore.code k
  finish : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k
  finish2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k
  block : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k
  event : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k
  usize : ∃ k, Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k
  sorts : ProverAsm.Bus.X64.Sort.IpnU.SortPlaced

end

section
variable [Host] {c : TCall} {k Sm : Nat}

/-- `grow_one` with the layout's bound in the other order. -/
theorem grow_abort_of {sym : Label} {size : Nat} {rt : Runtime} {S : Nat} (h : ProverX64V3Clmul.Execute.ExecOnce.GrowOneSpecForAlloc sym size 8 rt S) (hm : ProverX64V3Clmul.Execute.ExecOnce.minCap size = 4) : GrowOneAbortFor sym size 8 rt S := fun σ v m ⟨hp, hf⟩ ↦
  h σ v m ⟨hp, by rw [hm, Nat.mul_comm]; exact hf⟩

theorem FormCallees.callees (F : FormCallees c Sm) {X : Ctx} (hX : X.c = c) : Callees X Sm (Sm + 128) := by
  subst hX
  obtain ⟨_, h1⟩ := F.reserve
  obtain ⟨_, h2⟩ := F.finish
  obtain ⟨_, h3⟩ := F.finish2
  obtain ⟨_, h4⟩ := F.block
  obtain ⟨_, h5⟩ := F.event
  obtain ⟨_, h6⟩ := F.usize
  have h7 := F.stack
  exact ⟨F.malloc, F.calloc, F.free, by omega, reserve_core_fits h1 h2 F.malloc F.realloc le_rfl (by decide), reserve_core_fits h1 h2 F.malloc F.realloc le_rfl (by decide),
    grow_abort_of (ProverX64V3Clmul.Execute.ExecOnce.streams_grow h4 (fg_spec (S := Sm + 80) h2 F.malloc F.realloc le_rfl) (by omega)) rfl,
    ProverX64V3Clmul.Execute.SegWalk.event_abort h5 (fg_spec (S := Sm + 80) h2 F.malloc F.realloc le_rfl) (by omega),
    grow_abort_of (ProverX64V3Clmul.Execute.ExecOnce.pops_grow h6 (fg_spec_verifier (S := Sm + 80) h3 F.malloc F.realloc le_rfl) (by omega)) rfl, by omega⟩

/-- **From the bus's premises**: the library with `S0` bytes of stack, every function placed. -/
public theorem FormCallees.of_bus {S0 Sw offS : Nat} {tb cell : BitVec 64} (hB : ProverAsm.Contract.Bus.Rows.BusCalls c.rt S0 Sw tb cell offS) (hS : ProverAsm.Contract.Bus.Rows.busStack S0 ≤ c.S) : FormCallees c S0 := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  obtain ⟨-, -, hcpy, -, -, -, hmal, hcal, hre, -, hfree, -⟩ := hB.contracts.1
  exact {
    malloc := hmal
    calloc := hcal
    realloc := hre
    free := hfree
    memcpy := hcpy
    stack := by omega
    reserve := at_ 10 (b := 47) rfl rfl
    finish := at_ 10 (b := 13) rfl rfl
    finish2 := at_ 4 (b := 38) rfl rfl
    block := at_ 0 (b := 44) rfl rfl
    event := at_ 2 (b := 64) rfl rfl
    usize := at_ 10 (b := 30) rfl rfl
    sorts := ⟨at_ 11 (b := 44) rfl rfl, at_ 11 (b := 47) rfl rfl, at_ 11 (b := 46) rfl rfl, at_ 11 (b := 45) rfl rfl⟩ }

/-- **A table** (84 to 84 or 1180). -/
theorem form_turn {X : Ctx} {σ' : RtState} {m : MachineData} {st : MachineState} (G : Good X) (F : FormCallees X.c Sm) (C : FormCut X.c X.i σ' X.lines X.P X.pv m) (hst : st = ⟨m, Host.addrOf (X.k + 84)⟩) (hr : Reaches X.s0 st) :
    Goes X (fun st' ↦ At X.k 84 (fun m ↦ ∃ σ' P, FormCut X.c (X.i + 1) σ' X.lines P X.pv m) st' ∨ At X.k 1180 (fun m ↦ ∃ σ' P, FormsCut X.c σ' X.lines P X.pv m) st') st := by
  have F' : Callees X Sm (Sm + 128) := F.callees rfl
  -- From the groups on.
  have fin : ∀ {σ' v e gv rv gs st}, GroupsDone X σ' v e gv rv gs st → Goes X (fun st' ↦ At X.k 84 (fun m ↦ ∃ σ' P, FormCut X.c (X.i + 1) σ' X.lines P X.pv m) st' ∨ At X.k 1180 (fun m ↦ ∃ σ' P, FormsCut X.c σ' X.lines P X.pv m) st') st := fun C ↦
    (used_part G F' (ProverAsm.Bus.X64.Sort.IpnU.ipnsort_hole F.sorts F.memcpy le_rfl) (by have := F.stack; omega) C).bind fun _ hx ↦ hx.elim (fun C ↦ (record_part G F' C).mono fun _ h ↦ .inl h) fun h ↦ .done _ (.inr h)
  have none : ∀ {σ' v e st}, NoEdges X σ' v e st → Goes X (fun st' ↦ At X.k 84 (fun m ↦ ∃ σ' P, FormCut X.c (X.i + 1) σ' X.lines P X.pv m) st' ∨ At X.k 1180 (fun m ↦ ∃ σ' P, FormsCut X.c σ' X.lines P X.pv m) st') st := fun C ↦
    (no_edges G C).bind fun _ C ↦ fin C
  refine (lin_part G F' C hst hr).bind fun _ hx ↦ ?_
  rcases hx with ⟨_, _, C1⟩ | hx
  swap
  · exact .done _ (.inr hx)
  refine (edges_part G F' C1).bind fun _ hx ↦ ?_
  rcases hx with (⟨_, _, _, C2⟩ | ⟨_, _, _, C2⟩) | hx
  · refine (keep_part G C2).bind fun _ hx ↦ ?_
    rcases hx with ⟨_, _, _, C3⟩ | ⟨_, _, _, C3⟩
    · refine (groups_part G F' (eight_part G) C3).bind fun _ hx ↦ ?_
      rcases hx with ⟨_, _, _, _, C4⟩ | hx
      · exact fin C4
      · exact .done _ (.inr hx)
    · exact none C3
  · exact none C2
  · exact .done _ (.inr hx)

/-- **The six tables are built** (84 to 1180), or an allocation was refused. -/
public theorem forms {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {pv : VecHdr} {i : Nat} (he : Entry c) (hp : Placed tableCode k) (F : FormCallees c Sm) :
    Stretch k 84 (FormCut c i σ' lines P pv) (At k 1180 fun m ↦ ∃ σ' P, FormsCut c σ' lines P pv m) := fun m C ↦ by
  have H : HomeC c := he.home (by have := F.stack; omega)
  refine loop_down (Inv := fun n st ↦ ∃ i σ' P, n = 6 - i ∧ st.pc = Host.addrOf (k + 84) ∧ FormCut c i σ' lines P pv st.data ∧ Reaches ⟨m, Host.addrOf (k + 84)⟩ st) (fun n st ⟨i, σ', P, hn, hpc, C, hr⟩ ↦ ?_) _ _ ⟨i, σ', P, rfl, rfl, C, .refl _⟩
  have G : Good ⟨c, k, i, lines, P, pv, ⟨m, Host.addrOf (k + 84)⟩⟩ := ⟨he, H, hp, C.lt⟩
  have hlt := C.lt
  refine (eventually_reaches (form_turn G F C (by obtain ⟨d, p⟩ := st; simp only at hpc; rw [hpc]) hr)).mono fun st' ⟨hx, hre⟩ ↦ ?_
  rcases hx with (⟨h1, σ2, P2, C2⟩ | h) | h
  · exact .inl ⟨6 - (i + 1), by omega, i + 1, σ2, P2, rfl, h1, C2, hr.trans hre⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

#guard_axioms forms
#guard_axioms FormCallees.of_bus

end

end ProverAsm.Bus.X64.Table.Prove.Form
