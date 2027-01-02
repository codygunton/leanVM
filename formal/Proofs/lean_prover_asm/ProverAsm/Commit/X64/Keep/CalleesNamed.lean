module

public import ProverAsm.Commit.X64.Merkle.Spec
public import ProverAsm.Commit.X64.StandardSpec
public import ProverAsm.Commit.X64.Finish.FinSpec
public import ProverAsm.Commit.X64.Finish.DropSpec
public import ProverAsm.Commit.X64.HoleHeld
public import ProverAsm.Contract.Commit.RoomNamed
public import ProverAsm.Runtime.X64.CommitStage
import ProverAsm.Heavy

/-!
# `new`, `standard` and `finish` with the calls that fail

From the C library's contracts, a run of each of the three from its entry returns with its postcondition, or is at
`raw_vec::handle_error` after an allocation of its own code that returned null: a named stop of `newStage`, `standardStage` or
`finishStage` for the run from the entry. `new` needs arguments that meet its assertions, `finish` needs every flag set.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room ProverAsm.Model.Merkle
open ProverX64V3Clmul.Field.Inv

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat}

/-- A null answer of one of `calls`, and the run then at `handle_error`, is a named stop of their stage. -/
theorem allocStage_stop {calls : List (Label × Nat)} {s0 r st : MachineState} {l : Label} {d : Nat} (hc : (l, d) ∈ calls)
    (hpc : r.pc = Host.addrOf (k + (d + 1))) (h : NullFrom s0 l r) (hr : Reaches r st) (hf : FailStop st) : StageStop (allocStage k calls) s0 st :=
  h.stop (by rw [hpc]; exact List.mem_map_of_mem (f := fun c : Label × Nat ↦ LibSite.c c.1 (Host.addrOf (k + (c.2 + 1))) VecExit) hc) hr hf

/-- A named stop of a stage that only allocates is a failed allocation. -/
theorem allocStage_alloc {calls : List (Label × Nat)} {s0 st : MachineState} (h : StageStop (allocStage k calls) s0 st) : AllocStop st := by
  cases h with
  | lib mem at_ _ =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact FailStop.alloc at_
  | sub mem => cases mem
  | claim mem => cases mem
  | record mem => cases mem

/-- **`MerkleBuilder::new`**: its return, or a null answer of one of its four allocations. -/
theorem new_named (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k) (hent : Kraken.label! newLabel = Host.addrOf k)
    (hS : 608 + ProverAsm.Commit.X64.Merkle.Sc Sr ≤ S) (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr)
    (hkf : ProverAsm.Statement.Keccak.KeccakFSpec) {lanes nl rw dw lw : Nat} {σ : RtState} (ha : NewArgs nl rw dw lw) (m : MachineData)
    (hm : NewPre rt S σ nl rw dw lw m) : Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ NewPostAligned rt S σ lanes nl rw dw lw m s.data) ∨
        StageStop (newStage k) ⟨m, Kraken.label! newLabel⟩ s) ⟨m, Kraken.label! newLabel⟩ :=
  (eventually_reaches (Merkle.new_specVia hp hent hS (roomsVia_from ⟨m, Kraken.label! newLabel⟩ hmal hcal).cause (fun _ _ h ↦ h.2) hkf 0 σ rw dw lw m hm)).mono
    fun s ⟨h, hr⟩ ↦ h.imp_right fun h ↦ by
      rcases h with h | ⟨j, hj, r, hpc, hN, hrs, hf⟩ | h
      · exact absurd ha h.2
      · simp only [Merkle.nullCuts, List.mem_cons, List.not_mem_nil, or_false] at hj
        replace hN := hN.1
        rcases hj with rfl | rfl | rfl | rfl
        · exact allocStage_stop (l := "malloc") (d := 39) (by decide) hpc hN hrs hf
        · exact allocStage_stop (l := "malloc") (d := 127) (by decide) hpc hN hrs hf
        · exact allocStage_stop (l := "calloc") (d := 189) (by decide) hpc hN hrs hf
        · exact allocStage_stop (l := "calloc") (d := 153) (by decide) hpc hN hrs hf
      · exact absurd hr h

/-- **`AdditiveNttF64::standard`**: its return, or a null answer of one of its three allocations. -/
theorem standard_named (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code k) (hSc : 6648 + Sr ≤ S) (hSi : invStack ≤ Sr)
    (hmal : MallocSpec rt Sr) (hmc : MemcpySpec rt Sr) (hms : MemsetSpec rt Sr) (hinv : Spec (Kraken.label! Standard.invLabel) InvPre InvPost)
    (hfree : FreeSpec rt S) {dim : Nat} {σ : RtState} (m : MachineData) (hm : StandardPre rt S σ dim m) :
    Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ StandardPost rt S σ dim m s.data ∧ StandardCaps dim m s.data) ∨
        StageStop (standardStage k) ⟨m, Kraken.label! standardLabel⟩ s) ⟨m, Kraken.label! standardLabel⟩ :=
  (eventually_reaches (Standard.standard_specVia (R := fun _ ↦ rt) hp hSc hSi (fun _ ↦ Weaker.rfl)
    (fun _ _ hn ↦ mallocVia_from ⟨m, Kraken.label! standardLabel⟩ hmal hn) 0 hmc hms hinv hfree dim σ m hm)).mono
    fun s ⟨h, hr⟩ ↦ h.imp_right fun h ↦ by
      rcases h with ⟨r, hj, hN, hrs, hf⟩ | h
      · simp only [Standard.stdRets, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with hpc | hpc | hpc
        · exact allocStage_stop (l := "malloc") (d := 21) (by decide) hpc hN hrs hf
        · exact allocStage_stop (l := "malloc") (d := 114) (by decide) hpc hN hrs hf
        · exact allocStage_stop (l := "malloc") (d := 292) (by decide) hpc hN hrs hf
      · exact absurd hr h

/-- **`AdditiveNttF64::standard`** stops only at a failed allocation (`standard_named`). -/
theorem standard_alloc (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code k) (hSc : 6648 + Sr ≤ S) (hSi : invStack ≤ Sr)
    (hmal : MallocSpec rt Sr) (hmc : MemcpySpec rt Sr) (hms : MemsetSpec rt Sr) (hinv : Spec (Kraken.label! Standard.invLabel) InvPre InvPost)
    (hfree : FreeSpec rt S) (q : Prop) (σ : RtState) (dim : Nat) :
    SpecOrAllocIf q (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim) := fun m hm ↦
  (standard_named hp hSc hSi hmal hmc hms hinv hfree m hm).mono fun _ h ↦
    h.imp (fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩) fun h ↦ (allocStage_alloc h).to_if

/-- **`MerkleBuilder::finish`** at the batch width `4`, with every flag set: its return with the direction flag clear and the hole left
alone, or a null answer of its `realloc`. -/
theorem finish_named {kd : Nat} (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k)
    (hpd : Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd) (hrea : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) {σ : RtState}
    {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} (m : MachineData)
    (hm : FinishPre rt (Sr + 64) 4 σ st np up ups fp m) (hf : Finish.FlagsSet m.dmem fp) : Eventually (step1 Host.exe) (fun s ↦
      (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ FinishPostCap rt (Sr + 64) σ st np up ups fp m s.data ∧ s.data.df = false ∧
        HoleKept m s.data) ∨ StageStop (finishStage k) ⟨m, Kraken.label! finishLabel⟩ s) ⟨m, Kraken.label! finishLabel⟩ :=
  finish_hold (rt := rt) (rt' := rt) (E := (· = false)) (fun H hH ↦ (eventually_reaches (Finish.finish_specVia Weaker.rfl hp le_rfl
    (Finish.drop_spec hpd hfree.hold (by omega)) (by decide) (by decide) (σ.hold H) st np up ups fp m
    (reallocVia_from ⟨m, Kraken.label! finishLabel⟩ hrea.hold (by have := (Finish.lenOf_pos (Finish.fpre_b hH)).1; omega)) hH)).mono
    fun s ⟨h, hr⟩ ↦ h.imp_right fun h ↦ by
      rcases h with h | ⟨r, hpc, hN, hrs, hfs⟩ | h
      · exact absurd hf h.2
      · exact allocStage_stop (l := "realloc") (d := 45) (by decide) hpc hN hrs hfs
      · exact absurd hr h) hm

end

#guard_axioms new_named
#guard_axioms standard_named
#guard_axioms standard_alloc
#guard_axioms finish_named

end ProverAsm.Commit.X64.Keep
