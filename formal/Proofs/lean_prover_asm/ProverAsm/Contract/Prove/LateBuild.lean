module

public import ProverAsm.Contract.Prove.LateStart
public import ProverAsm.Contract.Prove.CommitArgs
import ProverAsm.Heavy

/-!
# The state at 2656, from the build

`lateState_of_build`: `LateState` at the end of `layout::build`, from the state at 118 (`WarmAt`, `BuildPre`) and
`BuildEnd`. The message is the stack of the build's `Witness`; the rows' facts (`RunRows`) say that the build has one.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood (shared_back)
open ProverAsm.Commit.X64.Ood.Entry (shared_safe itR msgR)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

@[expose] public section

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {S T : Nat} {σe σ1 σ2 : RtState} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {me m1 m2 : MachineData} {o n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {a : BuildArgs}
  {lines' : Nat → BitVec 64 × Nat}

theorem BuildEnd.post (h : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) :
    BuildPostRt rt S σ1 T pool wp cell tb sc proveBuildLoc a m1 m2 := by
  obtain ⟨chunk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := h
  exact ⟨σ2, chunk, h1, h2, h3, h4, h5, ⟨lines', h6, h16, h19⟩, h7, h8, h9, h10, h11, h12, h17, h18, h13, h14, h15⟩

/-- `BuildPostRt` is `BuildEnd` at some end state and lines. -/
theorem BuildPostRt.toEnd (h : BuildPostRt rt S σ1 T pool wp cell tb sc proveBuildLoc a m1 m2) :
    ∃ σ2 lines', BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2 := by
  obtain ⟨σ2, chunk, h1, h2, h3, h4, h5, ⟨lines', h6, h16, h19⟩, h7, h8, h9, h10, h11, h12, h17, h18, h13, h14,
    h15⟩ := h
  exact ⟨σ2, lines', chunk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- A slot that the build leaves with a value, at its end. -/
theorem BuildEnd.slot (h : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) {k v : Nat}
    (hs : (frameAt m1 k, 8, v) ∈ proveBuildLoc.slots m1) : frameWord m2 k = v := by
  obtain ⟨_, -, hr, -, -, hsl, -⟩ := h
  show wordOf m2.dmem (off (rspOf m2) k) 8 = v
  rw [hr]
  exact (hsl _ hs).2

/-- The callees' stack at 118 holds no byte that the build changes the owner of. -/
theorem build_stack (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1) {q : BitVec 64}
    (hq : scratchRet m1 S q) : Calm σ1 m1 T sc a.taken q := by
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, hrs, -⟩ := hB
  refine ⟨⟨?_, hRt.2.2.2.1 q hq⟩, hF.stackScratch hq, fun ⟨b, hb, hx⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact hRt.1.2.2 i hi
  · exact Fragment.not_scratchRet_of_offStack hRt.1 (hrs.1.1 b (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hb)))).1 hx hq

/-- **The frame at 2656.** -/
theorem build_frame (hS : 8 ≤ S) (hb : WarmAt me S σ1 T pool wp cell tb sc m1)
    (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2)
    (hR : HeldTo me S σ2 T { sc with lines := lines' } m2) :
    FragmentFrame σ2 pool wp cell T { sc with lines := lines' } S 2888 [] m2 := by
  obtain ⟨_, -, hr, -, -, -, hD, hk, -⟩ := hE
  have hst : ∀ q, InRegions a.taken q → ¬ scratchRet m1 S q := fun q hq hx ↦ (build_stack hB hx).2.2 hq
  obtain ⟨-, -, hF, hRt, hP, -, -, -, -, -, -, -, hlv, hrs, -⟩ := hB
  have hix : ∀ r ∈ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel], r ∉ a.taken ∧
      r ≠ (Fragment.fragBase m1, 2888 + 8) := fun r hr ↦ by
    have h16 : r.2 = 16 := by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
      rfl
    refine ⟨fun hb ↦ ?_, fun he ↦ by
      rw [he] at h16
      exact absurd h16 (show ¬ 2888 + 8 = 16 by decide)⟩
    have := (List.pairwise_append.mp hrs.1.2).2.2 r (List.mem_append_left _ (List.mem_append_right _ hb)) r
      (List.mem_append_left _ (List.mem_append_right _ hr))
    unfold Apart at this
    omega
  exact frame_dispatch hF hix hRt hS hP hD hk hr (fun b hb ↦ hlv b (List.mem_append_left _ hb))
    (fun b hb ↦ by
      simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inr hb))))))
    hst fun q hq ↦ (hR.same q (threadRo_fixed hq)).trans (hb.image.same q (threadRo_fixed hq)).symm

/-- **The runtime at 2656.** -/
theorem build_rt (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) : RtPre rt S σ2 m2 := by
  obtain ⟨_, -, hr, -, -, -, hD, hk, -⟩ := hE
  have hs : ∀ q, scratchRet m2 S q → scratchRet m1 S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢
    rwa [hr] at hq
  have hst := fun q (hq : scratchRet m1 S q) ↦ (build_stack hB hq).after hD hk
  obtain ⟨-, -, -, hRt, -⟩ := hB
  refine ⟨⟨by rw [hr]; exact hRt.1.1, by rw [hr]; exact hRt.1.2.1, fun i hi ↦ ?_⟩, hD.1.1, hD.1.2.1,
    fun q hq ↦ (hst q (hs q hq)).1.2, hD.1.2.2, fun l hl i hi hq ↦ hRt.2.2.2.2.2 l hl i hi (hs _ hq)⟩
  rw [hr]
  exact (hst _ (ProverAsm.Runtime.inRange_add hi)).1.1

/-- **The `IN_TASK` byte at 2656.** -/
theorem build_it (hb : WarmAt me S σ1 T pool wp cell tb sc m1)
    (h : CallImage proveImageAll σe tb o n unit R buf cap me) (htb : sc.tbs 0 = tb)
    (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2) :
    RegOk S σ2 T pool wp cell { sc with lines := lines' } m2 (itR sc) ∧ ∀ q, InRange (itR sc).1 1 q →
      ¬ Fragment.InFrag m2 2888 q ∧ ∀ b ∈ σ2.live, ¬ InRange b.1 b.2 q := by
  have hE' := hE
  obtain ⟨_, -, hr, -, -, -, hD, hk, -⟩ := hE
  obtain ⟨-, -, hF, hRt, hP, -, -, -, hw, -, -, -, hlv, -⟩ := hB
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hb.cellOff
  have hcell : (tb + addrOf inTaskDtpoffLabel, 1) ∈ proveImageAll.cells tb :=
    List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩
  have one : ∀ {q}, InRange (itR sc).1 1 q → q = tb + addrOf inTaskDtpoffLabel := fun hq ↦ by
    have := BarFix.one hq
    rw [this]
    show sc.tbs 0 + _ = _
    rw [htb]
  have hC : Calm σ1 m1 T sc a.taken (tb + addrOf inTaskDtpoffLabel) := by
    refine ⟨⟨?_, c1⟩, fun ⟨r, hr, hx⟩ ↦ ?_, fun ⟨b, hb', hx⟩ ↦ c2 b (hlv b (List.mem_append_left _ hb')) hx⟩
    · have := hw.1 0 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hb.cellScr i hi hx
      · obtain rfl := List.mem_singleton.mp hr
        by_cases h0 : 0 < (sc.lines i).2
        · exact c2 _ ((hP.1.2.2.2.1 i hi).2.1 h0) hx
        · have : (lineBlock (sc.lines i)).2 = 0 := by
            show lineBytes * (sc.lines i).2 = 0
            rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero]
          unfold InRange at hx
          omega
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hC.after hD hk
  have hsh : ∀ q, q = tb + addrOf inTaskDtpoffLabel →
      ¬ Shared σ2 T pool wp cell { sc with lines := lines' } m2.dmem q := by
    rintro q rfl hx
    refine (hF.sharedApart.2.2.2.1 _ (shared_back hD hx)).2.2.2 ⟨(tb + addrOf inTaskDtpoffLabel, 1), ?_,
      inRange_self (show 0 < 1 by decide)⟩
    refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_singleton_self _)))))
  have hnf : ¬ Fragment.InFrag m2 2888 (tb + addrOf inTaskDtpoffLabel) := by
    unfold Fragment.InFrag Fragment.fragBase at c4 ⊢
    rwa [hr]
  refine ⟨{
    pos := Nat.one_pos
    noWrap := by
      show NoWrap (sc.tbs 0 + _) 1
      rw [htb]
      exact h.held.cellsNoWrap _ hcell
    got := by
      show GotApart (sc.tbs 0 + _) 1
      rw [htb]
      exact h.held.cellsGot _ hcell
    some := fun q hq ↦ one hq ▸ a1
    own := fun q hq ↦ one hq ▸ a2
    stack := fun q hq hx ↦ by
      rw [one hq] at hx
      unfold scratchRet at hx
      rw [hr] at hx
      exact not_scratchRet_of hRt.1 hF.1 hF.2.1 c3 c4 hx
    shared := fun q hq ↦ hsh q (one hq)
    scratch := fun q hq ↦ one hq ▸ a3 }, fun q hq ↦ ?_⟩
  rw [one hq]
  exact ⟨hnf, fun b hb' hx ↦ c2 b (a4 b hb' hx) hx⟩

variable {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}

/-- The block of the build's message: the buffer and the capacity of the `Vec` at `1824(%rsp)`. -/
def msgBlock (m1 m2 : MachineData) : BitVec 64 × Nat := vecBlock m2.dmem (frameAt m1 1824) 8

/-- **`LateState` at the build's end**, for the `Witness` `w` that the memory holds. `hrate`: R13 is the rate at 118. -/
theorem lateState_of_witness (hS : 8 ≤ S) (h : CallImage proveImageAll σe tb o n unit R buf cap me)
    (htb : sc.tbs 0 = tb)
    (hb : WarmAt me S σ1 T pool wp cell tb sc m1) (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a
    m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2)
    (hR : HeldTo me S σ2 T { sc with lines := lines' } m2) (hhole : HoleUnmapped m2.dmem)
    {w : ProverAsm.Model.Witness.Columns.StackWitness}
    (hW : ProverAsm.Statement.WitnessAt (fun _ ↦ True) m2.dmem (frameAt m2 1824) w.q.toList
      (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
      (fun d p ↦ ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2
      (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) LeanVM.Protocol.Verifier.keccakDepth
      a.trace.keccak.size)
    (hsz : CommitSizes w.q.toList m2) (hrate : 1 ≤ (reg m1 .r13).toNat ∧ (reg m1 .r13).toNat ≤ 4) :
    LateState rt me S σ2 T pool wp cell { sc with lines := lines' } w.q.toList (frameWord m2 1824) m2 ∧
      proveCommitLoc.msg m2 ≠ 0 := by
  have hF := build_frame hS hb hB hE hR
  have hRt := build_rt hB hE
  have hit := build_it hb h htb hB hE
  have h136 := hE.slot (k := 136) (v := (reg m1 .r13).toNat) (by simp [proveBuildLoc])
  have h920 := hE.slot (k := 920) (v := 2 ^ 63 - 8) (by simp [proveBuildLoc])
  have hE' := hE
  obtain ⟨_, -, hr, hdf, -, -, hD, hk, hw, -, -, hfresh, -, -, -, -, hlines, -⟩ := hE
  have hline := hlines (msgBlock m1 m2) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have hP2 := hD.2.2.1
  have hfr : ∀ k, frameAt m1 k = frameAt m2 k := fun k ↦ by
    unfold frameAt
    rw [hr]
  have hblk : msgBlock m1 m2 = (proveCommitLoc.msg m2, 8 * frameWord m2 1824) := by
    unfold msgBlock vecBlock
    rw [hfr]
    refine Prod.ext ?_ rfl
    show BitVec.ofNat 64 (wordOf m2.dmem (off (frameAt m2 1824) 8) 8) =
      BitVec.ofNat 64 (wordOf m2.dmem (frameAt m2 1832) 8)
    rw [show off (frameAt m2 1824) 8 = frameAt m2 1832 from frameAt_add m2 1824 8]
  have hf := hfresh (msgBlock m1 m2) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have hlv : msgBlock m1 m2 ∈ σ2.live := hf.2.1
  have hks := vec_message hW.1
  obtain ⟨-, hal, hF1, hRt1, hP1, -⟩ := hB
  refine ⟨{
    rt := hRt
    eight := hS
    df := hdf
    align := by rw [hr]; exact hal
    ready := hP2
    frame := hF
    image := hR
    hole := hhole
    inTask := by
      show ProverAsm.Runtime.WordAt m2.dmem (sc.tbs 0 + _) 1 0
      rw [htb]
      exact hw
    itOk := hit
    live := h920
    rate := by rw [h136]; exact hrate
    sizes := hsz
    ks := hks.1
    capLe := hks.2
    block := hblk ▸ hlv
    off := fun q hq ↦ ?_ }, witness_msgNe hW⟩
  have hq' : InRange (msgBlock m1 m2).1 (msgBlock m1 m2).2 q := by rw [hblk]; exact hq
  obtain ⟨i, hi, rfl⟩ := range_offset hq'
  obtain ⟨g1, -, g3⟩ := hf.1.2.2 i hi
  refine ⟨fun hx ↦ g3 ?_, fun hx ↦ ?_, fun ⟨r, hr', hx⟩ ↦ ?_⟩
  · unfold scratchRet at hx ⊢
    rwa [hr] at hx
  · -- the pool used it at 118, so it was data memory of its owner
    have hs := (shared_safe hP1 hF1 (shared_back hD hx)).1
    rcases g1 with g1 | g1 | g1
    · exact hs.2 g1
    · exact ProverAsm.Runtime.not_none_of_some hs.1 g1
    · exact g1
  · obtain ⟨j, hj, hr'⟩ := List.mem_flatMap.mp hr'
    have hj := List.mem_range.mp hj
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (hP2.1.2.2.2.1 j hj).2.2.2.2.2.2 _ (.inl hx) _ hlv hq'
    · obtain rfl := List.mem_singleton.mp hr'
      by_cases h0 : 0 < (lines' j).2
      · exact hline j hj (live_eq hRt.2.2.1 hlv ((hP2.1.2.2.2.1 j hj).2.1 h0) hq' hx)
      · have : (lineBlock (lines' j)).2 = 0 := by
          show lineBytes * (lines' j).2 = 0
          rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero]
        unfold InRange at hx
        dsimp only at hx
        omega

/-- **`LateState` at the build's end**, with the `Witness` that the memory holds. `hrows` to `hmu`: the arguments are a
run's, at the layout of its sizes, whose `mu` passed the check. `hrate`: R13 is the rate at 118. -/
theorem lateState_of_build (hS : 8 ≤ S) (h : CallImage proveImageAll σe tb o n unit R buf cap me) (htb : sc.tbs 0 = tb)
    (hb : WarmAt me S σ1 T pool wp cell tb sc m1) (hB : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a
    m1)
    (hE : BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2)
    (hR : HeldTo me S σ2 T { sc with lines := lines' } m2) (hhole : HoleUnmapped m2.dmem)
    (hrows : RunRows prog img steps a)
    (hl : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps))
    (hmu : a.layout.shape.mu ≤ Whir.maxLogStack) (hrate : 1 ≤ (reg m1 .r13).toNat ∧ (reg m1 .r13).toNat ≤ 4) :
    ∃ msg, LateState rt me S σ2 T pool wp cell { sc with lines := lines' } msg (frameWord m2 1824) m2 ∧
      proveCommitLoc.msg m2 ≠ 0 := by
  obtain ⟨w, hW, hsz⟩ := commitSizes_of_build hE.post hrows hl hmu
  exact ⟨_, lateState_of_witness hS h htb hb hB hE hR hhole hW hsz hrate⟩

end

end

#guard_axioms build_frame
#guard_axioms build_it
#guard_axioms lateState_of_witness
#guard_axioms lateState_of_build

end ProverAsm.Contract.Prove.EntryImage
