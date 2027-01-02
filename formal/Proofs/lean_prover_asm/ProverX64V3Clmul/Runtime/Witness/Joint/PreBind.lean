import ProverX64V3Clmul.Runtime.Witness.Joint.PreC2C3
import ProverX64V3Clmul.Runtime.Witness.Joint.JointC3
import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Callees
import ProverAsm.Heavy

/-!
# `keccak_gkr::prover::bind` on the joint host

`bind_spec`: on `hostS` the code of `bind` and of the functions it calls is placed, so `bind` meets its contract for the runtime `wrt 64` at 144
bytes. `bind_pre`: the state `mBind` of `PreC2C3.lean`'s memory meets the contract's precondition, for the zero sponge, an empty proof, zero
coefficients and an empty point, and both growths fit. No state of a real run is shown, and no state with a full buffer.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Witness ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All
open ProverAsm.Statement ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open ProverX64V3Clmul.KeccakGkr.Layer

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

private theorem placed_bind : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.ProverBind.code k :=
  placedS (f := Place.KeccakGkr2.fProverBind) (Place.Lists.in_KeccakGkr2 (List.mem_of_getElem?
    (show Place.KeccakGkr2.fns[11]? = some Place.KeccakGkr2.fProverBind from rfl))) (by decide +kernel)

private theorem placed_growOne : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.code k :=
  placedS (f := Place.Field1.fGf264x3F192GrowOne3) (Place.Lists.in_Field1 (List.mem_of_getElem?
    (show Place.Field1.fns[14]? = some Place.Field1.fGf264x3F192GrowOne3 from rfl))) (by decide +kernel)

private theorem placed_finishGrow : ∃ k, Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code k :=
  placedS (f := Place.Std1.fRawVecInnerFinishGrow2) (Place.Lists.in_Std1 (List.mem_of_getElem?
    (show Place.Std1.fns[32]? = some Place.Std1.fRawVecInnerFinishGrow2 from rfl))) (by decide +kernel)

/-- **`bind` meets its contract on the joint host**, for the runtime `wrt 64` at 144 bytes. -/
theorem bind_spec : Bind.BindSpec (wrt 64) 144 := by
  obtain ⟨_, h⟩ := placed_bind
  obtain ⟨_, ha⟩ := placed_addScalar
  obtain ⟨_, hd⟩ := placedS_Transcript_FiatShamirStateDuplex
  obtain ⟨_, hr⟩ := placedS_Runtime_ReserveFiatShamir
  obtain ⟨_, hf⟩ := placedS_Runtime_FinishGrowFiatShamir
  obtain ⟨_, hg⟩ := placed_growOne
  obtain ⟨_, hq⟩ := placed_finishGrow
  obtain ⟨hmal, hre⟩ : MallocSpec (wrt 64) 64 ∧ ReallocSpec (wrt 64) 64 := by
    obtain ⟨⟨-, -, -, -, -, -, hmal, -, hre, -⟩, -⟩ := stand_contracts (Nat.le_refl 64) 0
    exact ⟨hmal, hre⟩
  exact Bind.bind_of_placed h ha hd hr hf hg hq hmal hre (by decide)

/-- The constant of `bind` is a table of Prove's image. -/
theorem tab_mem : (Bind.tabLabel, ProverX64V3Clmul.Field.Powers.spillBytes) ∈ proveImageAll.tables := by heavy_decide

/-- It is aligned to 16. -/
theorem tab_align : (addrOf Bind.tabLabel).toNat % 16 = 0 := by
  rw [factsS.data Bind.tabLabel (by decide +kernel), BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]
  exact ProverAsm.Witness.ImageWindows.idxAddr_align _ _ (by decide)

/-- The arguments: the challenge at `0x20005000`, the `ProverState` at `0x20006000`, the coefficients at `0x20004000`, the value at `0x20004100`,
the point's `Vec` at `0x20004200`. -/
def argsBind : Bind.Args := ⟨0x20005000, 0x20006000, 0x20004000, 0x20004100, 0x20004200⟩

/-- A call of `bind` on these arguments. -/
def mBind : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20005000, rsi := 0x20006000, rdx := 0x20004000, rcx := 0x20004100, r8 := 0x20004200 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atBind : AtP mBind := ⟨rfl, rfl⟩

/-- The regions of the call are apart: the stack, the round constants, and the five arguments. -/
theorem disjointBind {n : Nat} (hn : n ≤ 0x1000000) : Disjoint [stackRegion mBind n, (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize),
    (0x20004000#64, 72), (0x20004100#64, 24), (0x20004200#64, 24), (0x20005000#64, 24), (0x20006000#64, 288)] := by
  have hrc : ∀ {A k : Nat}, 0x5000000 ≤ A → A + k ≤ 0x30000000 → 0 < k →
      Apart ProverAsm.Statement.TranscriptTier.rcAddr rcSize (BitVec.ofNat 64 A) k := fun h0 h1 hk ↦ apart_comm (apartTable h0 h1 hk rc_mem rc_pos)
  have hst : ∀ {A k : Nat}, A + k ≤ 0x28000000 → Apart (stackRegion mBind n).1 (stackRegion mBind n).2 (BitVec.ofNat 64 A) k :=
    fun h ↦ stackArg atBind hn h
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [atBind.stackRegion_eq n hn]; unfold NoWrap; rw [ofNat_toNat (by omega)]; omega
    · exact tableNoWrap rc_mem
    all_goals unfold NoWrap; decide
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      IsEmpty.forall_iff, implies_true]
    refine ⟨⟨stackTable atBind hn rc_mem rc_pos, hst (by decide), hst (by decide), hst (by decide), hst (by decide), hst (by decide)⟩,
      ⟨hrc (by decide) (by decide) (by decide), hrc (by decide) (by decide) (by decide), hrc (by decide) (by decide) (by decide),
        hrc (by decide) (by decide) (by decide), hrc (by decide) (by decide) (by decide)⟩, ?_⟩
    unfold Apart
    decide

/-- **`mBind` meets `bind`'s precondition**, and the two growths fit. -/
theorem bind_pre : Bind.BindPre (wrt 64) 144 ColdFill.σC argsBind sponge0 [] [] h00 [0, 0, 0] [] ⟨0, 0⟩ mBind ∧
    ([] : List UInt8).length + 24 < 2 ^ 61 ∧ ProverX64V3Clmul.Runtime.GrowFits Bind.f192Bytes ⟨0, 0⟩ := by
  have hn : Bind.bindStack 144 ≤ 0x1000000 := by decide
  have hpos : 0 < ProverX64V3Clmul.Field.Powers.spillBytes.length := by decide
  have hT := tableData tab_mem
  have hap : ∀ {A k : Nat}, 0x5000000 ≤ A → A + k ≤ 0x30000000 → 0 < k → Apart (addrOf Bind.tabLabel) 16 (BitVec.ofNat 64 A) k :=
    fun h0 h1 hk ↦ apart_comm (apartTable h0 h1 hk tab_mem hpos)
  refine ⟨⟨⟨by decide, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, by decide, atBind.rtPre hn, psAt (A := 0x20006000) (by decide) (by decide), disjointBind hn, notOwned ?_, gotApart (A := 0x20006000) (by decide) (by decide)⟩,
    rcAt atBind, ⟨hT.1, tab_align, tableNoWrap tab_mem, ?_, ?_⟩, rfl, rfl, zeroAt (A := 0x20004000) (by decide) (by decide) (by decide),
    atBind.mapped (A := 0x20004100) (by decide), atBind.mapped (A := 0x20005000) (by decide),
    ⟨vecHdr0 (A := 0x20004200) (by decide) (by decide), fun b hb ↦ by simp [VecHdr.block] at hb, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, ?_⟩,
    by decide, by unfold ProverX64V3Clmul.Runtime.GrowFits; decide⟩
  · intro r hr
    change r ∈ [((0x20006000 : BitVec 64), psSize), (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (0x20004000, 72), (0x20004100, 24),
      (0x20004200, 24), (0x20005000, 24)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨0x20006000, psSize, rfl, by decide, by decide⟩
    · exact .inl rfl
    · exact .inr ⟨0x20004000, 72, rfl, by decide, by decide⟩
    · exact .inr ⟨0x20004100, 24, rfl, by decide, by decide⟩
    · exact .inr ⟨0x20004200, 24, rfl, by decide, by decide⟩
    · exact .inr ⟨0x20005000, 24, rfl, by decide, by decide⟩
  · rintro p ⟨r, hr, hp⟩
    obtain rfl := List.mem_singleton.1 hr
    exact not_own_table tab_mem hp
  · intro r hr
    change r ∈ [stackRegion mBind (Bind.bindStack 144), ((0x20005000 : BitVec 64), 24), (0x20004100, 24), (0x20004200, 24), (0x20006000, 288)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact apart_comm (stackTable atBind hn tab_mem hpos)
    · exact hap (A := 0x20005000) (by decide) (by decide) (by decide)
    · exact hap (A := 0x20004100) (by decide) (by decide) (by decide)
    · exact hap (A := 0x20004200) (by decide) (by decide) (by decide)
    · exact hap (A := 0x20006000) (by decide) (by decide) (by decide)
  · intro r hr
    change r ∈ [((0x20005000 : BitVec 64), 24), (0x20004100, 24), (0x20004200, 24), (0x20006000, 288)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact gotApart (A := 0x20005000) (by decide) (by decide)
    · exact gotApart (A := 0x20004100) (by decide) (by decide)
    · exact gotApart (A := 0x20004200) (by decide) (by decide)
    · exact gotApart (A := 0x20006000) (by decide) (by decide)

#guard_axioms bind_spec
#guard_axioms bind_pre

end ProverX64V3Clmul.Runtime.Witness.Joint
