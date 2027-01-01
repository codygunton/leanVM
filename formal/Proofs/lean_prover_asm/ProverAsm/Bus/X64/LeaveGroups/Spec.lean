module

public import ProverAsm.Bus.X64.LeaveGroups.FreeSteps

/-!
# `QuaternaryLayerState::leave_groups`' contract

`leave_groups_spec`: the ingested code placed on the host meets `LeaveGroupsSpec` (`Contract/Bus/Callees.lean`),
given `malloc`'s, `memset`'s and `free`'s contracts with `Sr` bytes of stack, and `Sr + 256` bytes for `leave_groups`. From the entry to `malloc`, `memset` and the first group's head
(`entry_step`, `pm_step`, `ms_step`); the group loop as a table of cuts (`node`, `fact`), each step strictly
decreasing `μ`: the groups left times the most a group's steps take (`ly.ones.length + 64`), and the step's rank
within the group (`rank`: the search's size, the copies and identity rows left); then the frees (`Inp.frees`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.Products.Closure (BsInv)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

@[expose] public section

/-- The group loop's cuts. -/
def node : Nat → Cut2
  | 0 => h | 1 => bs | 2 => b6 | 3 => b8 | 4 => cp | _ => on

/-- The group loop's facts. -/
def fact [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PH rt σ0 m0 ly b | 1 => PBs rt σ0 m0 ly b | 2 => PB6 rt σ0 m0 ly b | 3 => PB8 rt σ0 m0 ly b
  | 4 => PCp rt σ0 m0 ly b | _ => POn rt σ0 m0 ly b

/-- A cut's rank within its group: the head, the search's steps by size, its last test, the covering run's end,
then the copies or the identity rows left. -/
def rank (ly : Layer) : Nat → (Nat → BitVec 64) → Nat
  | 0, _ => ly.ones.length + 60
  | 1, g => 40 + (g 38).toNat
  | 2, _ => 39
  | 3, _ => 38
  | 4, g => 30 - (g 50).toNat / 192
  | _, g => 30 - (g 54).toNat / 96

/-- The measure: the groups left, each `ly.ones.length + 64`, and the cut's rank. -/
def μ (ly : Layer) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  (nG ly - (g 27).toNat) * (ly.ones.length + 64) + rank ly j g

end

public section

/-- The measure across a group's end. -/
theorem mu_next {n t M x y : Nat} (ht : t < n) (hxy : x < M + y) : (n - (t + 1)) * M + x < (n - t) * M + y := by
  obtain ⟨a, ha⟩ : ∃ a, n - t = a + 1 := ⟨n - t - 1, by omega⟩
  rw [show n - (t + 1) = a by omega, ha, Nat.succ_mul]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs}
  {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- At a cut of group `gi`: ghost `27`, `gi`, is below the groups' count. -/
theorem Inp.g27 {gi : Nat} (hG : InGroup rt σ0 m0 ly b gi g d) : (g 27).toNat < nG ly := by
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hgi := hG.2.1
  rw [hG.2.2.1.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hgi

/-- At a cut of the loop, ghost `27` is below the groups' count. -/
theorem Inp.fact_g27 {j : Nat} (h : fact rt σ0 m0 ly b j g d) : (g 27).toNat < nG ly :=
  match j, h with
  | 0, h => let ⟨_, hG⟩ := ph_group h; I.g27 hG
  | 1, ⟨_, _, _, hG, _⟩ => I.g27 hG
  | 2, ⟨_, _, hG, _⟩ => I.g27 hG
  | 3, ⟨_, hG, _⟩ => I.g27 hG
  | 4, ⟨_, _, _, hG, _⟩ => I.g27 hG
  | _ + 5, ⟨_, _, hG, _⟩ => I.g27 hG

/-- The search's size is at most the runs' count. -/
theorem Inp.bs_size (h : PBs rt σ0 m0 ly b g d) : (g 38).toNat ≤ ly.ones.length := by
  obtain ⟨gi, base, size, -, -, hinv, -, -, h38, -⟩ := h
  have := hinv.2.1
  have := I.len16
  rw [h38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

omit I in
/-- The copy's index is below `8`. -/
theorem cp_idx (h : PCp rt σ0 m0 ly b g d) : (g 50).toNat / 192 ≤ 7 := by
  obtain ⟨-, j, -, -, hj, -, -, h50, -⟩ := h
  rw [h50, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

omit I in
/-- The identity's index is below `16`. -/
theorem on_idx (h : POn rt σ0 m0 ly b g d) : (g 54).toNat / 96 ≤ 15 := by
  obtain ⟨-, q, -, hq, -, h54, -⟩ := h
  rw [h54, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Each cut of the loop's step**: the frees, or a cut of the loop with a smaller measure. -/
theorem Inp.cut_step (hp : Placed code k) (hS : 256 ≤ S) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtL k S σ0 m0 (node j) (fact rt σ0 m0 ly b j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtL k S σ0 m0 fr (PFr rt σ0 m0 ly b) g' st') ∨
      ∃ j' g', AtL k S σ0 m0 (node j') (fact rt σ0 m0 ly b j') g' st' ∧
        μ ly j' g' st'.data < μ ly j g st.data) st := by
  have hl0 := I.fact_g27 hA.p
  match j, hA with
  | 0, hA =>
    refine (I.h_step hp hS hA).mono fun st' h ↦ .inr ?_
    rcases h with ⟨g', h27, h⟩ | ⟨g', h27, h⟩ | ⟨g', h27, h⟩
    · exact ⟨4, g', h, by simp only [μ, rank, h27]; omega⟩
    · exact ⟨2, g', h, by simp only [μ, rank, h27]; omega⟩
    · exact ⟨1, g', h, by have := I.bs_size h.p; simp only [μ, rank, h27]; omega⟩
  | 1, hA =>
    refine (I.bs_step hp hS hA).mono fun st' h ↦ .inr ?_
    rcases h with ⟨g', h27, h38, h⟩ | ⟨g', h27, h⟩
    · exact ⟨1, g', h, by simp only [μ, rank, h27]; omega⟩
    · exact ⟨2, g', h, by simp only [μ, rank, h27]; omega⟩
  | 2, hA =>
    refine (I.b6_step hp hS hA).mono fun st' h ↦ .inr ?_
    rcases h with ⟨g', h27, h⟩ | ⟨g', h27, h⟩
    · exact ⟨4, g', h, by simp only [μ, rank, h27]; omega⟩
    · exact ⟨3, g', h, by simp only [μ, rank, h27]; omega⟩
  | 3, hA =>
    refine (I.b8_step hp hS hA).mono fun st' h ↦ .inr ?_
    rcases h with ⟨g', h27, h⟩ | ⟨g', h27, h⟩
    · exact ⟨5, g', h, by simp only [μ, rank, h27]; omega⟩
    · exact ⟨4, g', h, by simp only [μ, rank, h27]; omega⟩
  | 4, hA =>
    have hx := cp_idx hA.p
    refine (I.cp_step hp hS hA).mono fun st' h ↦ ?_
    rcases h with ⟨g', h27, h50, h⟩ | h | ⟨g', h27, h⟩
    · exact .inr ⟨4, g', h, by simp only [μ, rank, h27, h50]; omega⟩
    · exact .inl h
    · exact .inr ⟨0, g', h, by simp only [μ, rank, h27]; exact mu_next hl0 (by omega)⟩
  | j + 5, hA =>
    have hx := on_idx hA.p
    refine (I.on_step hp hS hA).mono fun st' h ↦ ?_
    rcases h with ⟨g', h27, h54, h⟩ | h | ⟨g', h27, h⟩
    · exact .inr ⟨5, g', h, by simp only [μ, rank, h27, h54]; omega⟩
    · exact .inl h
    · exact .inr ⟨0, g', h, by simp only [μ, rank, h27]; exact mu_next hl0 (by omega)⟩

end

/-- **`QuaternaryLayerState::leave_groups` meets its contract**, with `malloc`'s, `memset`'s and `free`'s contracts for
`Sr` bytes of stack and `Sr + 256` bytes for `leave_groups`. Its only stop is a refused allocation of the rows. -/
theorem leave_groups_spec [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} (hp : Placed code k)
    (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + 256 ≤ S) :
    LeaveGroupsSpec rt S := by
  intro σ0 ly b m0 hpre
  have I := inp hpre
  have hS : 256 ≤ S := by omega
  have hl : Kraken.label! leaveGroupsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  suffices h : Eventually (step1 Host.exe) (Done rt S σ0 ly b m0) ⟨m0, Host.addrOf k⟩ from
    h.mono fun _ h ↦ h.imp_right fun h ↦ ⟨h.atStop, h⟩
  refine (I.entry_step hp hmal hSr).bind fun st h ↦ h.elim (.done _) fun ⟨g, hA⟩ ↦ ?_
  refine (I.pm_step hp hset hSr hA).bind fun st h ↦ h.elim (.done _) fun ⟨g, hA⟩ ↦ ?_
  refine (I.ms_step hp hS hA).bind fun st ⟨g, hA⟩ ↦ ?_
  refine (Cfg.spec2 node (fun _ ↦ Hp σ0 m0) (fact rt σ0 m0 ly b) (μ ly)
    (Q := fun st ↦ ∃ g, AtL k S σ0 m0 fr (PFr rt σ0 m0 ly b) g st)
    (fun j g st hA ↦ (I.cut_step hp hS j g st hA).mono fun _ h ↦
      h.imp id fun ⟨j', g', h, hlt⟩ ↦ ⟨j', g', h, hlt⟩) (j := 0) hA).bind fun st ⟨g, hA⟩ ↦ ?_
  exact I.frees hp hfree hSr hA

end

#guard_axioms leave_groups_spec

end ProverAsm.Bus.X64.LeaveGroups
