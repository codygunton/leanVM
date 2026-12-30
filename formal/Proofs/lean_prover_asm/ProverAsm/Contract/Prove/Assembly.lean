module

public import ProverAsm.Contract.Prove.HoldWarm

/-!
# A warm start at the state where the held set starts

`WarmAtStart`: the pool is set up at the state `m₀`, and the held set starts there. `WarmBaseAt.at` and
`WarmBaseAt.heldTo` give it, and the held bytes, at a later state.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt)

open LeanVM.Prover LeanVM.Protocol LeanVM.Parameters

@[expose] public section

/-! ## The states at the stages' ends -/

section
variable {cold : Option Nat}
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {m m' : MachineData}

/-- **What a warm call has at directive 118**, where `layout::build` starts, for Prove's entry `m`: the pool and
`TABLES` ready, the dispatcher in no task, the hole unmapped, the image's bytes as at the entry; and the `IN_TASK`
byte is none of the runtime's, in no heap block, off the stack and the frame, and in no thread's `SCRATCH`. -/
structure WarmAtStart (cold : Option Nat) (m : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec
    64) (sc : Scratches)
    (m1 : MachineData) : Prop where
  ready : PoolAtStart cold σ T pool wp cell sc m1.dmem
  tables : GPowTablesAt σ m1.dmem
  inTask : ProverAsm.Runtime.WordAt m1.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleUnmapped m1.dmem
  image : HeldTo m S σ T sc m1
  cellOff : ProverAsm.Commit.X64.Keep.OffHeap σ (tb + addrOf inTaskDtpoffLabel) ∧
    ¬ scratch m1 S (tb + addrOf inTaskDtpoffLabel) ∧ ¬ Fragment.InFrag m1 2888 (tb + addrOf inTaskDtpoffLabel)
  cellScr : ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)

end

section
variable {cold : Option Nat}
variable [Host] {rt : Runtime} {S T k : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}

/-! ## The front: the entry to 118 -/

variable {σ₀ : RtState} {m₀ : MachineData} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}

/-- **`HeldTo` before the first dispatch**, from the warm set held at `prove_execution`'s entry `mx` and here. -/
theorem WarmBaseAt.heldTo (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc) {σx σ1 : RtState}
    {mx m1 : MachineData} {Sx : Nat}
    (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σx mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem)
    (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q) : HeldTo m₀ S σ1 T sc m1 :=
  .of_at hx h rfl (fun _ hq ↦ ⟨.inr (.inl (.inl hq)), hole_isSome W.hole (fixedByte_isSome W.image hq)⟩)
    (fun b hb _ hq ↦ (warmFlat_off W.image W.poolReady (.inl hq)).2.2 b (mem_warm.mp hb).1) hs W.cells

/-- **`WarmAt`** before the first dispatch. -/
theorem WarmBaseAt.at (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (hT : GPowTablesAt σ₀ m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) {σx σ1 : RtState} {mx m1 : MachineData} {Sx : Nat}
    (hx : HeldAt (warmHold σ₀ tb T pool wp sc m₀.dmem) Sx σx mx)
    (h : ProverAsm.Runtime.Held (warmHold σ₀ tb T pool wp sc m₀.dmem) σ1 m1.dmem) (hla1 : LiveApart σ1 m1.dmem)
    (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q) :
    WarmAtStart cold m₀ S σ1 T pool wp cell tb sc m1 := by
  have hit : WarmFlat tb T sc (tb + addrOf inTaskDtpoffLabel) := .inr (.inr (.inl (inRange_self (by decide))))
  have hF : (warmHold σ₀ tb T pool wp sc m₀.dmem).F (tb + addrOf inTaskDtpoffLabel) := .inr (.inl hit)
  obtain ⟨h1, -, h3⟩ := warmFlat_off W.image W.poolReady hit
  have hn := hole_isSome W.hole h1
  exact {
    ready := poolReady_held hla W.poolReady (warmHold_held W.image hla W.poolReady W.hole) h hla1
    tables := gPowTables_held hT W.image W.poolReady rfl hla h
    inTask := W.inTask.of_agree fun _ hi ↦
      h.same _ (.inr (.inl (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))))
    hole := fun q hq ↦ by
      rw [h.same q (.inl hq)]
      exact h.hole q (.inl hq) hq
    image := W.heldTo hx h hs
    cellOff := ⟨⟨h.own _ hF hn, fun e he hin ↦ by
        by_cases hL : e ∈ (warmHold σ₀ tb T pool wp sc m₀.dmem).L
        · exact h3 e (mem_warm.mp hL).1 hin
        · exact h.not_live he hL hF hin⟩,
      fun hq ↦ hx.stack _ hF (hs _ (.inl hq)), fun hq ↦ hx.stack _ hF (hs _ (.inr hq))⟩
    cellScr := fun i hi hin ↦ by
      by_cases h0 : 0 < i
      · exact W.threads i h0 hi hin
      · obtain rfl : i = 0 := by omega
        rw [W.tbs, W.offEq] at hin
        unfold scratchCell at hin
        rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from W.image.loader.scratch] at hin
        exact W.image.held.cellsApart (scratchDtpoffLabel, scratchCellBytes) (by decide +kernel) (inTaskDtpoffLabel, 1)
          (by decide +kernel) (by decide +kernel) _ hin (inRange_self (by decide)) }

end

end

end ProverAsm.Contract.Prove.EntryImage
