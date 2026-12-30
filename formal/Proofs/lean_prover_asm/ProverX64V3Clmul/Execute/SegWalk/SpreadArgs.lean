module

public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Locals

/-!
# The word `Segment::spread` takes, in the walk's frame (x86-64)

`SpreadArgs.of_frame`: `walk::<Segment>` passes the address of a copy of the word in its own frame,
which gives `SpreadArgs`: the frame is none of the runtime's, above the callees' stack, and apart from
the segment's machine and from `TABLE` (`FrameOk`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

/-- **`spread`'s arguments, the word at frame offset `j`** (from a callee's return slot, `R - 8`). -/
theorem SpreadArgs.of_frame [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState}
    {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
    {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {d : DataMem} {R : BitVec 64} {v : E}
    {m : MachineData} {j : Nat} (hF : FrameOk σ d R sa h s pg pgt ga n gh tb)
    (hP : SegCallPre rt S σ sa h s pg pgt ga n gh tb m) (hr : rspOf m = R - 8#64) (h8 : 8 ≤ j)
    (hj : j + 24 ≤ 2808) (hp : reg m .rdx = R - 8#64 + BitVec.ofNat 64 j)
    (hv : WordE m.dmem (reg m .rdx) v) (hpg : ∀ t, s.own t = true → t < pageCells * n) :
    SpreadArgs σ m S sa ga pgt n pg h s gh tb v := by
  have hnw : (R - 8#64).toNat + 2808 ≤ 2 ^ 64 := hF.noWrap
  have hT : S ≤ (rspOf m).toNat := hP.rt.1.1
  have hlt : (R - 8#64 + BitVec.ofNat 64 j).toNat = (R - 8#64).toNat + j :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have sub : ∀ {a : BitVec 64} {k : Nat}, Apart (R - 8#64) 2808 a k →
      Apart (R - 8#64 + BitVec.ofNat 64 j) 24 a k := fun h ↦ by
    unfold Apart at h ⊢
    omega
  unfold SpreadArgs
  rw [hp] at hv ⊢
  refine ⟨hv, fun r hr ↦ sub (hF.seg r hr), ⟨?_, ?_, fun i hi ↦ ?_⟩, fun r hr ↦ ?_, hpg⟩
  · unfold NoWrap
    omega
  · unfold Apart
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT, hlt, hr]
    rw [hr] at hT
    omega
  · refine hF.notOwned _ ⟨_, List.mem_singleton_self _, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverX64V3Clmul.Runtime.inRange_add (n := 2808) (by decide) (by omega)
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨hT', hB⟩ := hF.table _ (List.mem_singleton_self _)
    exact ⟨sub hT', fun g hg b hb ↦ sub (hB g hg b hb)⟩

end

end ProverX64V3Clmul.Execute.SegWalk
