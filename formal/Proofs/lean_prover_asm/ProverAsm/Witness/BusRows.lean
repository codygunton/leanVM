module

public import ProverAsm.Witness.BusEntry
public import ProverAsm.Contract.Bus.Rows.Products
public import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Heavy

/-!
# The entries of the bus's rows hold of a state

`ProductsCall` and `TableCall` hold of the entry states of `BusEntry.lean`, one thread, three trees of depth 4 and six small tables. So the premises on the state of C8.04, C8.05, C8.09 and C8.10 do not contradict each
other.

**`BalanceCall` has no such example.** Its premise `HonestBus` asks for the layout and the columns of the witness of an execution, and `BusEntry.lean`'s layout `Lb` has five empty columns. Of that state
there is the precondition (`BusEntry.balance_pre`) and the clauses on the pool's threads, the GOT, the bytecode, the hole and the constants (`balance_off`). No state with an execution's columns was made for the kernel: the least recorded one has 75776 words. The recorded runs of `RealRun/Rows/C8State.lean` have at this call
the layout and the columns of their witnesses. That is a comparison by a program and no theorem.
-/

namespace ProverAsm.Witness.BusRows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.Balance ProverAsm.Witness.BusEntry ProverAsm.Witness.Commit

attribute [local instance high] labelsE

public section

theorem few_one : FewThreads 1 := by unfold FewThreads; decide

/-- **The entry of `table_sumcheck::prove` holds** of six small tables. -/
theorem table_call : TableCall rt 0 σE 1 0x4000 0x5000 (scr.tbs 0) 0x6000 scr aT sT :=
  ⟨table_pre, rfl, few_one, by decide⟩

/-- No byte of the regions `rs`, above the pool's memory and the threads' words, is one of them. -/
theorem threadsOffE (rs : List (BitVec 64 × Nat)) (h : ∀ r ∈ scr.regions 1 ++ rs, r.2 = 0 ∨ (r.1.toNat + r.2 ≤ 2 ^ 64 ∧ (0x6500 ≤ r.1.toNat ∨ (0x3900 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x4000))))
    (ht : RegionsApart rs [(scr.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) : ThreadsOff σE 1 0x4000 0x5000 (scr.tbs 0) 0x6000 scr (InRegions rs) dmE := fun q hq ↦ by
  obtain ⟨-, -, -, hs, -, -⟩ := sharedApartE 0 sB rfl rs (ro := []) (by decide) h
  refine ⟨fun hx ↦ (hs q hx).2.2.2 ?_, fun he ↦ ht q hq ⟨_, List.mem_cons_self, ?_⟩⟩
  · obtain ⟨r, hr, hin⟩ := hq
    exact ⟨r, List.mem_append_right _ hr, hin⟩
  · rw [he]
    simp [InRange]

/-- The constants of `prove_products_with` are off the GOT slots. -/
private theorem rodataGotE : ∀ r ∈ tableRegions productsRodata, GotApart r.1 r.2 := fun r hr ↦ by
  have h : ∀ r ∈ tableRegions productsRodata, 0 < r.2 ∧ r.1.toNat + r.2 ≤ 2 ^ 63 ∧ (0x91000 + 104 ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ 0x91000) := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := h r hr
  exact gotApart_at (g := 0x91000) (by decide +kernel) (by omega) (by omega) (by omega)

/-- **The entry of `prove_products_with` holds** of three trees of sixteen ones. -/
theorem products_call : ProductsCall rt 0 σE 1 0x4000 0x5000 (scr.tbs 0) 0x6000 scr aP sP :=
  ⟨products_pre, rfl, rfl, few_one, by decide, fun q hq hx ↦ (threadsOffE _ (by decide) (regionsApart_of _ _ (by decide)) q hq).1 hx,
    fun _ ↦ (by decide : ∀ r ∈ (aP.leaves 0).ones, r.2 ≤ 2 ^ aP.D), scratchPreE _ (by decide), fun hx ↦ regionsApart_of (tableRegions productsRodata) [(scr.tbs 0 + addrOf inTaskDtpoffLabel, 1)] (by decide) _ hx ⟨_, List.mem_cons_self, by simp [InRange]⟩,
    rodataGotE⟩

/-- The constants of `prove_products_with` are among those of `prove_balance`. -/
example : ∀ t ∈ productsRodata, t ∈ balanceRodata := by decide +kernel

/-- **The hole is unmapped**: every region ends below `2 ^ 62`. -/
theorem holeE : HoleUnmapped dmE := fun q hq ↦ by
  have hl : ∀ e ∈ entsE, e.1.toNat + e.2.1 ≤ 2 ^ 62 := by decide +kernel
  rw [dmE_eq, get?_storeAll_out q entsE {} fun e he i hi he' ↦ ?_]
  · simp
  have hr := hl e he
  rw [entsE_len e he] at hi
  have e1 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have := hq.1
  rw [← he', e1] at this
  omega

/-- The inputs are above the GOT slots. -/
theorem inputsGotE : ∀ q, aB.inputs q → GotApart q 1 := fun q ⟨r, hr, hq⟩ ↦ by
  have h : ∀ r ∈ inEnts.map fun e ↦ (e.1, e.2.1), 0x92000 ≤ r.1.toNat ∧ r.1.toNat + r.2 < 2 ^ 63 := by decide +kernel
  have h1 := h r hr
  have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
  exact gotApart_at (g := 0x91000) (by decide +kernel) (by omega) (by decide) (.inl (by omega))

/-- **The last six clauses of `BalanceCall` hold** of the entry state of `prove_balance`. -/
theorem balance_off : ThreadsOff σE 1 0x4000 0x5000 (scr.tbs 0) 0x6000 scr aB.inputs sB.dmem ∧ (∀ q, aB.inputs q → GotApart q 1) ∧
    ThreadsOff σE 1 0x4000 0x5000 (scr.tbs 0) 0x6000 scr (InRegions (vtableRegions (dispatchVtables (balanceVtables ++ gkrVtables ++ mleEvalVtables ++ fillEqVtables)))) sB.dmem ∧
    (BitVec.ofNat 64 (stackArg sB 4) ≠ 0 ∧ (BitVec.ofNat 64 (stackArg sB 4)).toNat % 8 = 0) ∧ HoleUnmapped sB.dmem ∧
    Apart (addrOf inTaskTlsIndexLabel) 16 TranscriptTier.rcAddr TranscriptTier.rcSize :=
  ⟨threadsOffE _ (by decide) (regionsApart_of _ _ (by decide)), inputsGotE, threadsOffE _ (by decide) (regionsApart_of _ _ (by decide)), by rw [stackArg4]; decide, holeE, .inr (by decide +kernel)⟩

end

#guard_axioms products_call
#guard_axioms table_call
#guard_axioms balance_off

end ProverAsm.Witness.BusRows
