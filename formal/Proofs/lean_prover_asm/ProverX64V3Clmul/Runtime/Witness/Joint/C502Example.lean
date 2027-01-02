import ProverX64V3Clmul.Runtime.Witness.Joint.JointC5

/-!
# C5.02 on the joint host: a state that meets `new`'s precondition

`c502_joint` gives one host (`hostS`), one runtime (`wrt 64`, two threads, the state `sT` with a live 64-byte block that the library owns) and one state `mN` at the entry of
`MerkleBuilder::new(1, 1, 1, 1)`, where every premise of `Merkle.new_spec` holds at once: the placed code of `new` and of `keccak_f`, `new`'s label, the library's `malloc` and `calloc` contracts, and
`NewPre` on `mN`. The theorem applies `NewSpec` there: the run from `mN` returns with `NewPost` or stops at a failed allocation.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand
open ProverAsm.Contract.Commit.Merkle
open ProverAsm.Witness.TwoState ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells XmssAsm.Witness
open ProverAsm.Witness.Commit (Ent w usizeAt_of storeAll LayOk holdsAt_storeAll)
open ProverAsm.Runtime.LibcWitness.Two (End)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The result's 328 bytes. -/
abbrev rN : BitVec 64 := 0x20010000#64

/-- The call's data: the result, zero bytes. -/
def esN : List Ent := [(rN, 328, (ProverAsm.Witness.Commit.zs 41).flatMap K.toBytes)]

/-- `new`'s stack: its frame and the callees'. -/
abbrev sN : Nat := 608 + ProverAsm.Commit.X64.Merkle.Sc 64

theorem data_N : Data esN where
  len := by unfold esN; decide +kernel
  lay := by unfold esN; decide +kernel
  area := by unfold esN; decide +kernel

/-- The round constants' part of the image. -/
def partsN : List (Label × Nat × Nat) := tabParts ProverAsm.Statement.Keccak.keccakFTables

theorem partsN_ok : (∀ p ∈ partsN, Quiet p.1 ∧ p.2.1 + p.2.2 ≤ 0x4000) ∧ (partsN.map (·.1)).Nodup := by
  have hq : ∀ l ∈ partsN.map (·.1), (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ roLabels := by
    unfold partsN tabParts; decide +kernel
  refine ⟨fun p hp => ?_, by unfold partsN tabParts; decide +kernel⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  have hs : t.2.length ≤ 0x4000 := ProverAsm.Witness.ImageWindows.prove_fits.tables t
    (ProverAsm.Contract.Prove.EntryImage.keccakFTables_sub ht)
  exact ⟨⟨table_label (ProverAsm.Contract.Prove.EntryImage.keccakFTables_sub ht), (hq _ (List.mem_map.mpr ⟨_, hp, rfl⟩))⟩, by dsimp only; omega⟩

section
variable [End]

/-- **The entry of `new(1, 1, 1, 1)`** in the joint call state, the result at `rN`. -/
def mN : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20010000, rsi := 1, rdx := 1, rcx := 1, r8 := 1 }
  dmem := dT slotOf (startOf cellsAt) esN
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mN_dmem : mN.dmem = dT slotOf (startOf cellsAt) esN := by
  dsimp only [mN]

theorem stack_N : StackAt mN sN 0x200F0008 0x20100008 where
  rsp := rfl
  room := by decide
  low := by decide
  top := by decide

omit [End] in
theorem regs_N : CallRegs [(rN, 328)] 0x200F0008 0x20100008 :=
  area_regs (by decide +kernel) (by simp)

/-- **`new(1, 1, 1, 1)`'s precondition holds** on the joint host, with a runtime of two threads and a live block. -/
theorem newPre_N : NewPre (wrt 64) sN sT 1 1 1 1 mN := by
  have hD := data_N
  have hs := stack_N
  have hP := parts_regs (lo := 0x200F0008) (R := 0x20100008) factsS (fun p hp => (partsN_ok.1 p hp).1)
    (fun p hp => (partsN_ok.1 p hp).2) partsN_ok.2 (by decide)
  have hR := regs_N.append factsS (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; decide +kernel) hP partsN_ok.1
  refine ⟨hs.rtPre factsS hD mN_dmem, rfl, show (0x20100008#64).toNat % 16 = 8 by decide, mN_dmem ▸ dT_mapped hD (A := 0x20010000) (n := 328) (by decide),
    hs.tables factsS hD mN_dmem fun t ht => ProverAsm.Contract.Prove.EntryImage.keccakFTables_sub ht, ?_, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide⟩
  have := hR.regions factsS hs
  rw [partsN, ← tab_parts] at this
  exact this

end

/-- **C5.02 on the joint host**: `MerkleBuilder::new` and `keccak_f` are placed, `new`'s label is its code's, the library's `malloc` and `calloc` meet their contracts, `new` meets its contract
`NewSpec`, and a state of the runtime `sT` meets `NewPre` for it. The run from that state returns with `NewPost`, or reaches an allocation stop. -/
theorem c502_joint (lanes : Nat) : ∃ (k kf : Nat) (m : MachineData), Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k ∧
    Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf ∧ Kraken.label! newLabel = Host.addrOf k ∧
    MallocSpec (wrt 64) 64 ∧ CallocSpec (wrt 64) 64 ∧
    NewSpec (wrt 64) sN lanes ∧ NewPre (wrt 64) sN sT 1 1 1 1 m ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      NewPost (wrt 64) sN sT lanes 1 1 1 1 m st.data) ∨ AtStop st) ⟨m, Kraken.label! newLabel⟩ := by
  obtain ⟨k, hk⟩ := placedS_Commit_MerkleBuilderNew
  obtain ⟨kf, hf⟩ := placedS_Keccak_Keccak256KeccakF
  obtain ⟨⟨-, -, -, -, -, -, hmal, hcal, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
  have hent : Kraken.label! newLabel = Host.addrOf k := hk.label (j := 0) rfl
  obtain ⟨E⟩ := ProverAsm.Witness.WarmProve.end_exists
  have hsp := ProverAsm.Commit.X64.Merkle.new_spec (lanes := lanes) hk hent (Nat.le_refl _) hmal hcal
    (ProverAsm.Keccak.X64.Scalar.keccakF_correct hf)
  exact ⟨k, kf, mN, hk, hf, hent, hmal, hcal, hsp, newPre_N, hsp sT 1 1 1 1 mN newPre_N⟩

#guard_axioms c502_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
