import ProverX64V3Clmul.Runtime.Witness.Joint.StateC2
import ProverX64V3Clmul.Runtime.Witness.Joint.Field
import ProverX64V3Clmul.Runtime.Witness.Joint.JointC4

/-!
# C4.01 at a state on the joint host

`standard(1)` on `hostS`, in the memory of a process with a pool of two threads (`TwoState.dT`, no call data): RSP
`0x20100008`, the result's 48 bytes at `0x20070000`, and `6648 + max 64 invStack` bytes of stack, the budget that
`standard_spec` asks (`JointC4.lean`). `standard_pre_T` shows `StandardPre` at this state for the runtime `wrt 64` at `sT`,
with its live block `qT` and the pool's two threads; `c401_joint` applies `standard_spec` there.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.Place.All ProverAsm.Witness.TwoState ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 (StandardPre standardTables RegionsRo Regions nttBytes)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

theorem standardTables_sub : standardTables ⊆ proveImageAll.tables := fun t ht => by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

section
variable [Host] {G C : Label → Nat}

/-- A table of the image: its address, in the windows, and its end below `0x5000000`. -/
theorem table_place (hF : HostFacts G C) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) :
    ∃ A, addrOf t.1 = BitVec.ofNat 64 A ∧ 0x1000000 ≤ A ∧ A + t.2.length ≤ 0x5000000 := by
  obtain ⟨A, e, h2⟩ := region_at hF (List.mem_append_left _ (table_fixed ht))
  have e : addrOf t.1 = BitVec.ofNat 64 A := e
  have h2 : A + t.2.length ≤ 0x5000000 := h2
  have hn : t.2.length ≤ 0x4000 := prove_fits.tables t ht
  obtain ⟨e1, h3, -⟩ := part_at hF (table_label ht) (o := 0) (n := t.2.length) (by omega)
  rw [BitVec.add_zero, e, nat_ofNat (by omega)] at e1
  exact ⟨A, e, by omega, h2⟩

/-- The regions of tables of the image that a call only reads, with the call's arguments in `Area`. -/
theorem regionsRo_c4 {m : MachineData} {S A n : Nat} (hF : HostFacts G C) (hs : StackAt m S 0x200F0008 0x20100008)
    (h0 : 0x20000000 ≤ A) (h1 : A + n ≤ 0x200F0008) {ts : List (Label × List UInt8)}
    (hsub : ∀ t ∈ ts, t ∈ proveImageAll.tables) :
    RegionsRo sT m S [(BitVec.ofNat 64 A, n)] (tableRegions ts) := by
  refine ⟨regions_c2 hF hs h0 h1, fun r hr => ?_, fun r hr r' hr' => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨B, e, hB1, hB2⟩ := table_place hF (hsub t ht)
    have e : (Kraken.label! t.1).toBitVec = BitVec.ofNat 64 B := e
    refine ⟨hs.low_off (by show ((Kraken.label! t.1).toBitVec).toNat + t.2.length ≤ _; rw [e, nat_ofNat (by omega)]; omega),
      fun i hi ho => ?_, got_free hF fun q hq => ?_⟩
    · have := (own_at ho).1
      have e2 : (ProverAsm.Statement.Commit.off (Kraken.label! t.1).toBitVec i).toNat = B + i := by
        show ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i).toNat = _
        rw [e, BitVec.toNat_add, nat_ofNat (by omega), nat_ofNat (by omega)]
        omega
      rw [e2] at this
      omega
    · have := (NativeRustcX64.Sym.inRange_iff (by show ((Kraken.label! t.1).toBitVec).toNat + t.2.length ≤ 2 ^ 64; rw [e, nat_ofNat (by omega)]; omega)).mp hq
      rw [e, nat_ofNat (by omega)] at this
      omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨B, e, hB1, hB2⟩ := table_place hF (hsub t ht)
    have e : (Kraken.label! t.1).toBitVec = BitVec.ofNat 64 B := e
    obtain rfl := List.mem_singleton.mp hr'
    show Apart (Kraken.label! t.1).toBitVec t.2.length (BitVec.ofNat 64 A) n
    unfold Apart
    rw [e, nat_ofNat (by omega), nat_ofNat (by omega)]
    omega

end

section
variable [End] {G C : Label → Nat}

/-- The call of `standard(1)`: the result's 48 bytes at `0x20070000`. -/
def mStd (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20070000, rsi := 1 }
  dmem := dT G C []
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

omit [End] in
theorem nttBytes_eq : nttBytes = 48 := rfl

set_option linter.unusedSimpArgs false in
/-- **`standard(1)`'s precondition holds** at `mStd` for the runtime `wrt 64` at `sT` and `S` bytes of stack, `S ≤ 65536`. -/
theorem standard_pre_T (hF : HostFacts G C) {S : Nat} (hS : S ≤ 65536) : StandardPre (wrt 64) S sT 1 (mStd G C) := by
  have hs : StackAt (mStd G C) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩
  refine ⟨rfl, by simp only [rspOf, reg, mStd]; decide, hs.rtPre hF no_data rfl, ?_,
    hs.tables hF no_data rfl fun t ht => standardTables_sub ht, ?_, by simp only [reg, mStd]; decide, Nat.le_refl _,
    by decide⟩
  · exact dT_mapped (A := 0x20070000) (n := nttBytes) no_data (by decide)
  · exact regionsRo_c4 (A := 0x20070000) (n := nttBytes) hF hs (by decide) (by decide) fun t ht => standardTables_sub ht

end

/-- **C4.01 on the joint host**: `standard`, `F64::inv` and `frobenius` are placed, and from a state that meets `standard(1)`'s
precondition, with the stack of `6648 + max 64 invStack` bytes that the contract asks, a pool of two threads and the runtime's
live block, `standard` returns the table of `standard(1)` or stops. -/
theorem c401_joint : ∃ (k ki kg : Nat) (m : MachineData), Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code k ∧
    Placed ProverX64V3Clmul.Field.F64Inv.code ki ∧ Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kg ∧
    StandardPre (wrt 64) (6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) sT 1 m ∧
    ProverAsm.Statement.Commit.X64.PoolReady sT 2 Two.pE Two.wE cellW (scW (startOf cellsAt)) m.dmem ∧
    (qT, 64) ∈ sT.live ∧
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ProverAsm.Statement.Commit.X64.StandardPost (wrt 64) (6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) sT 1 m
        st.data) ∨ AtStop st) ⟨m, Kraken.label! ProverAsm.Statement.Commit.X64.standardLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Ntt_AdditiveNttF64Standard
  obtain ⟨ki, hi⟩ := placedS_Field_F64Inv
  obtain ⟨kg, hg⟩ := placedS_Field_Gf264Frobenius
  obtain ⟨⟨-, -, hmc, -, hms, -, hmal, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := max 64 ProverX64V3Clmul.Field.Inv.invStack) (Nat.le_max_left _ _) 0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := 6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) (by omega) 0
  have hinv := ProverX64V3Clmul.Field.Inv.inv_spec hi hg
  have hpre := standard_pre_T (G := slotOf) (C := startOf cellsAt) factsS
    (S := 6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) (by decide +kernel)
  exact ⟨k, ki, kg, mStd slotOf (startOf cellsAt), hk, hi, hg, hpre,
    pool_readyT factsS threadsS (no_data), block_live,
    ProverAsm.Commit.X64.Standard.standard_spec hk (Nat.le_refl _) (Nat.le_max_right _ _) hmal hmc hms hinv hfree sT 1 _
      hpre⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
