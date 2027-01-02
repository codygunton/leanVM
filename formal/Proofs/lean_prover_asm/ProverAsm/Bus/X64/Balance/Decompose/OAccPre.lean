module

public import ProverAsm.Bus.X64.Balance.Decompose.OFoWalk
public import ProverAsm.Bus.X64.LeafFns.Contract
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Contract.Layout.ArgsUnique
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame

/-!
# `decompose_prove`'s owned blocks: `accumulate_form`'s entry state

`acc_pre`: at the call of `accumulate_form` on a block's coordinate, its contract's precondition (`AccumulatePre`, `AccumulateFit`), from the side's facts (`form_open`): the coordinate an input, the weight in the
frame, the form and its buffers in blocks handed out since the entry, the constants and the jump table as at the entry. The regions are apart byte by byte: a byte of a new block is the runtime's or unmapped at
the entry, one of the frame is on the entry's stack, one of a table is neither.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Contract.Bus (accumulateFormJT accumulateFormArms)
open ProverAsm.Contract.Bus.Callees (AccumulatePre AccumulatePost accumulateTable accumulateRodata bufBlock coordHeight accumulateTable_mem)
open ProverAsm.Bus.X64.LeafFns (AccumulateFit)
open ProverAsm.Bus.X64.Balance.CutState (vb)
open ProverAsm.Runtime.Fragment (not_apart)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- Ranges that are not apart have a common byte. -/
theorem common_byte {x y : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m) (h : ¬Apart x n y m) : ∃ i < n, ∃ j < m, x + BitVec.ofNat 64 i = y + BitVec.ofNat 64 j := by
  unfold Apart at h
  have hx := x.isLt
  have hy := y.isLt
  rcases Nat.le_total x.toNat y.toNat with hl | hl
  · refine ⟨y.toNat - x.toNat, by omega, 0, hm, BitVec.eq_of_toNat_eq ?_⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · refine ⟨0, hn, x.toNat - y.toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **A read-only range of the entry**: off the stack, none of the runtime's, off the GOT slots, apart from what the function writes, data memory. -/
def TabRg [Kraken.Labels] (S : Nat) (σ0 : RtState) (a : BalanceArgs) (m0 : MachineData) (t : BitVec 64) (n : Nat) : Prop :=
  OffStack m0 S t n ∧ (∀ i < n, ¬σ0.own (off t i)) ∧ GotApart t n ∧ (∀ x ∈ preRs m0 a, Apart t n x.1 x.2) ∧ Mapped m0.dmem t n

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- A table's byte is none of a new block's. -/
theorem TabRg.src {t : BitVec 64} {n : Nat} (h : TabRg S σ0 a m0 t n) (hin : BalanceInputs rt S σ0 a m0) {i : Nat} (hi : i < n) : ¬((widen a σ0).own (t + BitVec.ofNat 64 i) ∨ Unm m0 (t + BitVec.ofNat 64 i)) := by
  obtain ⟨hoff, hown, -, hap, hmap⟩ := h
  refine not_srcW (hmap i hi) (hown i hi) fun ⟨x, hx, hr⟩ => ?_
  have hx' : x ∈ preRs m0 a := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (pb_mem (m0 := m0) hx))
  exact not_apart hoff.1 (hin.regionsRo.1.1 x (List.mem_append_left _ hx')).1.1 (inRange_off hi) hr (hap x hx')

/-- **The regions of a call** with a new block's ranges `new`, a range `(p, n)` of the frame above the callee's stack, and read-only ranges `tabs` of the entry. -/
theorem call_regions (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {σ : RtState} {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hrt : RtAt rt (widen a σ0) m0 σ d)
    {x0 : BitVec 64 × Nat} {new tabs : List (BitVec 64 × Nat)} {o n : Nat} (ho : 8 ≤ o) (hon : o + n ≤ fsz) (hn : 0 < n)
    (hnew : ∀ x ∈ x0 :: new, 0 < x.2 ∧ NewBlk (widen a σ0) m0 σ d x.1 x.2) (hpw : (x0 :: new).Pairwise fun x y => Apart x.1 x.2 y.1 y.2) (htab : ∀ t ∈ tabs, 0 < t.2 ∧ TabRg S σ0 a m0 t.1 t.2) :
    RegionsRo σ d Sr (x0 :: (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o, n) :: new) tabs := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hls := toNat_sub_ofNat (x := rspOf d) (n := Sr) (by rw [hd, hlf]; omega)
  have hlo : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - fsz + o := by rw [toNat_add_ofNat _ _ (by omega), hlf]
  have hstk : ∀ i < Sr + 8, scratchRet m0 S (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) := fun i hi => by
    refine (callee_stack h.toBalanceEntry hSr hd ?_).1
    unfold scratchRet
    exact inRange_off hi
  have hfr : ∀ i < n, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_scr h hS (by omega)
  have hgotS : ∀ {p}, scratchRet m0 S p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun hp l hl i hi he => (pre_rt h.toBalanceEntry).2.2.2.2.2 l hl i hi (he ▸ hp)
  have hnb : ∀ x ∈ x0 :: new, OffStack d Sr x.1 x.2 ∧ (∀ i < x.2, ¬σ.own (off x.1 i)) ∧ GotApart x.1 x.2 := fun x hx => by
    obtain ⟨hp, hm, hw, hs⟩ := hnew x hx
    refine ⟨⟨hw, Classical.byContradiction fun hap => ?_⟩, fun i hi => (hs i hi).2, fun l hl i hi hr => ?_⟩
    · obtain ⟨i, hi, j, hj, he⟩ := common_byte hp (by omega) hap
      exact stack_srcW h (he ▸ hstk j hj) (hs i hi).1
    · obtain ⟨j, hj, he⟩ := range_byte hr
      exact got_srcW h hl hi (he ▸ (hs j hj).1)
  have hfrm : OffStack d Sr (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n ∧ (∀ i < n, ¬σ.own (off (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) i)) ∧ GotApart (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n := by
    refine ⟨⟨by unfold NoWrap; rw [hlo]; omega, ?_⟩, fun i hi ho => stack_srcW h (hfr i hi) (hrt.2.2 _ ho), fun l hl i hi hr => ?_⟩
    · unfold Apart
      rw [hlo, hls, hd, hlf]
      omega
    · obtain ⟨j, hj, he⟩ := range_byte hr
      exact hgotS (hfr j hj) l hl i hi he.symm
  have hnf : ∀ x ∈ x0 :: new, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n := fun x hx => Classical.byContradiction fun hap => by
    obtain ⟨hp, hb⟩ := hnew x hx
    obtain ⟨i, hi, j, hj, he⟩ := common_byte hp hn hap
    exact stack_srcW h (he ▸ hfr j hj) (hb.2.2 i hi).1
  refine ⟨⟨fun x hx => ?_, ?_⟩, fun t ht => ?_, fun t ht x hx => Classical.byContradiction fun hap => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hnb _ List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hfrm
      · exact hnb x (List.mem_cons_of_mem _ hx)
  · obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hpw
    refine .cons (fun y hy => ?_) (.cons (fun y hy => Or.symm (hnf y (List.mem_cons_of_mem _ hy))) h2)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hnf _ List.mem_cons_self
    · exact h1 y hy
  · obtain ⟨hp, hT⟩ := htab t ht
    refine ⟨⟨hT.1.1, Classical.byContradiction fun hap => ?_⟩, fun i hi ho => hT.src h hi (hrt.2.2 _ ho), hT.2.2.1⟩
    obtain ⟨i, hi, j, hj, he⟩ := common_byte hp (by omega) hap
    exact offStack_not_ret h.toBalanceEntry hT.1 hi (he ▸ hstk j hj)
  · obtain ⟨hp, hT⟩ := htab t ht
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨i, hi, j, hj, he⟩ := common_byte hp (hnew _ List.mem_cons_self).1 hap
      exact hT.src h hi (he ▸ ((hnew _ List.mem_cons_self).2.2.2 j hj).1)
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨i, hi, j, hj, he⟩ := common_byte hp hn hap
        exact offStack_not_ret h.toBalanceEntry hT.1 hi (he ▸ hfr j hj)
      · obtain ⟨i, hi, j, hj, he⟩ := common_byte hp (hnew x (List.mem_cons_of_mem _ hx)).1 hap
        exact hT.src h hi (he ▸ ((hnew x (List.mem_cons_of_mem _ hx)).2.2.2 j hj).1)

/-- `accumulate_form`'s constants and jump table are such ranges. -/
theorem acc_tabs (h : BalanceInputs rt S σ0 a m0) (hj : JumpOk S σ0 a m0) : ∀ t ∈ accumulateRodata, 0 < t.2 ∧ TabRg S σ0 a m0 t.1 t.2 := fun t ht => by
  simp only [accumulateRodata, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hy := table_mem accumulateTable_mem
    obtain ⟨hoff, hown, hgot⟩ := h.regionsRo.entry (List.mem_append_right _ hy)
    obtain ⟨-, hmap, -⟩ := h.tables _ accumulateTable_mem
    exact ⟨show 0 < 16 by decide, hoff, hown, hgot, fun x hx => Or.comm.mp (tables_apart h (List.mem_append_left _ hx) hy), hmap⟩
  · exact ⟨show 0 < 4 * accumulateFormArms.length by decide, hj.stk, hj.own, hj.got, hj.apart, hj.at0.1⟩

/-- **`accumulate_form`'s precondition** at the call on coordinate `i` of the block. -/
theorem acc_pre (h : BalanceInputs rt S σ0 a m0) {Sa : Nat} (hSa : Sa + 80 + fsz ≤ S) (hj : JumpOk S σ0 a m0) {s b i : Nat} (hs : s < 3) {g : Nat → BitVec 64} {m : MachineData} {σ : RtState} (hd : rspOf m = rspOf m0 - BitVec.ofNat 64 fsz)
    (hkm : KeptRel (rtRel (widen a σ0).own) m0.dmem m.dmem) (hrt : RtAt rt (widen a σ0) m0 σ m) (hdf : m.df = false) (hin : InputsKept a m0 m.dmem) {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)}
    (hq : OwQ m0 a s b (accO a s b i) r cs L g m) (hi : i < (blkOf a s b).coords.length) (hB : Blocks (widen a σ0) m0 σ m (oW a s b g ++ claimsW g ++ L)) {c pr : BitVec 64 × Nat} (hXL : ∀ x ∈ formX (g (78 + s)) c pr, x ∈ L)
    (hpw : (formX (g (78 + s)) c pr).Pairwise fun x y => Apart x.1 x.2 y.1 y.2) {f : BusForm} (hf : (accO a s b i r cs).1[ownT a s b]? = some f) (hc : HdrAt m.dmem (off (g (78 + s)) (72 * ownT a s b)) c)
    (hpr : HdrAt m.dmem (off (g (78 + s)) (72 * ownT a s b + 24)) pr) (hform : FormIn m.dmem (vb 24 c ++ vb 40 pr) (off (g (78 + s)) (72 * ownT a s b)) f) (hco : CoP m0 a s b i g)
    (rdi : reg m .rdi = g 112) (rsi : reg m .rsi = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 280) (rdx : reg m .rdx = g 99) (rcx : reg m .rcx = off (g (78 + s)) (72 * ownT a s b)) {w : E}
    (hwt : BytesAt m.dmem (reg m .rsi) w.toBytes) (hro : ∀ t ∈ accumulateRodata, ∀ j < t.2, m.dmem.get? (t.1 + BitVec.ofNat 64 j) = m0.dmem.get? (t.1 + BitVec.ofNat 64 j)) :
    AccumulatePre rt Sa σ (blkOf a s b).coords[i] w (ownC a s b) f pr.1 pr.2 a.inputs m ∧ AccumulateFit (reg m .rdi) (ownC a s b) (blkOf a s b).coords[i] f := by
  obtain ⟨hbf, hown, -, -, h99, -⟩ := hq
  have hbk := hbf.1
  have ht := own_lt h.bounded hs hown
  rw [show tableSpans.length = 6 from rfl] at ht
  obtain ⟨hfit, hht, hat⟩ := own_fit h.built hs hown _ (List.getElem_mem hi)
  have hSr : Sa + 80 * coordHeight (blkOf a s b).coords[i] + fsz ≤ S := by omega
  obtain ⟨-, ⟨p, hpn, hpc, h112⟩, -⟩ := hco
  have hXB : ∀ x ∈ formX (g (78 + s)) c pr, x ∈ oW a s b g ++ claimsW g ++ L := fun x hx => List.mem_append_right _ (hXL x hx)
  have hbm : (g (78 + s), 432) ∈ formX (g (78 + s)) c pr := List.mem_cons_self
  have hcz : c.2 = f.coeffs.size := ProverAsm.Contract.Layout.usize_unique hc.1 hform.2.2.2
  have hwo : BitVec.ofNat 64 (Runtime.wordOf m.dmem (off (off (g (78 + s)) (72 * ownT a s b)) 8) 8) = c.1 := by
    rw [(LayoutTables.Pair.wordAt_of_usizeAt hc.2).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsz : f.coeffs.size = (tableSpans.getD (ownT a s b) (0, 0)).2 := (accO_sz hbk).2 _ _ hf
  have hprods : f.prods.length ≤ 2 ^ 21 := by
    obtain ⟨f0, hf0, rfl⟩ : ∃ f0, (blocksRun a r s cs b).1[ownT a s b]? = some f0 ∧ blkForm a r s b i f0 = f := by
      have hf' := hf
      rw [show (accO a s b i r cs).1 = (blocksRun a r s cs b).1.modify (ownT a s b) (blkForm a r s b i) from rfl, Array.getElem?_modify, ite_eq_left rfl] at hf'
      exact Option.map_eq_some_iff.mp hf'
    exact blkForm_prods h.built hs hbk hf0
  have hform72 := ((hB.2 _ (hXB _ hbm)).2.1).sub (o := 72 * ownT a s b) (n' := 72) (by show _ + _ ≤ 432; omega) (by decide)
  have hpl : pr.2 = 0 ∨ (pr.1, 40 * pr.2) ∈ vb 40 pr := by
    by_cases h0 : pr.2 = 0
    · exact .inl h0
    · exact .inr (by unfold vb; rw [ite_eq_right h0]; exact List.mem_singleton_self _)
  have hcl : c.2 = 0 ∨ (c.1, 24 * c.2) ∈ vb 24 c := by
    by_cases h0 : c.2 = 0
    · exact .inl h0
    · exact .inr (by unfold vb; rw [ite_eq_right h0]; exact List.mem_singleton_self _)
  have hvc : ∀ x ∈ vb 24 c, x ∈ formX (g (78 + s)) c pr := fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have hvp : ∀ x ∈ vb 40 pr, x ∈ formX (g (78 + s)) c pr := fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hnin : ∀ {q}, a.inputs q → ¬InBlk (formX (g (78 + s)) c pr) q := fun hq hx => input_srcW h hq (blk_byte hB (InBlk.mono hXB hx)).1
  have hinp : ∀ {q}, a.inputs q → m.dmem.get? q = m0.dmem.get? q := fun hq => hin _ hq
  refine ⟨⟨ProverAsm.Runtime.CallRule.of_sub h.toBalanceEntry.align hd (by decide) hdf, callee_rtPreW h hSr hd hkm hrt, ?_, fun d hdk => ?_, hwt, by rw [rdx]; exact h99, by rw [rcx]; exact hform.busFormAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [rdi, h112]; exact (hpc _ hin).get hi
  · rw [rdi, h112]; exact (hpc d fun q hq => (hdk q hq).trans (hin q hq)).get hi
  · rw [rcx, off_off', show 72 * ownT a s b + 32 = 72 * ownT a s b + 24 + 8 by omega, ← off_off']; exact hpr.2
  · rw [rcx, off_off']; exact hpr.1
  · exact hpl.imp_right fun hx => (hB.2 _ (hXB _ (hvp _ hx))).2.2
  · rcases hpl with h0 | hx
    · rw [h0]; decide
    · have := (hrt.2.1.1.2.2 _ (hB.2 _ (hXB _ (hvp _ hx))).2.2).2.2.2.1
      dsimp only at this; omega
  · rw [rcx, hwo, ← hcz]
    exact hcl.imp_right fun hx => (hB.2 _ (hXB _ (hvc _ hx))).2.2
  · have hT := h.tables _ ProverAsm.Contract.Bus.Callees.accumulateTable_mem
    have hk := hro (addrOf accumulateTable.1, 16) (by simp [accumulateRodata])
    exact ⟨fun j hj => (hk j hj).trans (hT.1.1 j hj), hT.1.2⟩
  · have hk := hro _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    obtain ⟨h1, h2, h3⟩ := hj.at0
    refine ⟨fun j hj => by
      have := hk j hj
      dsimp only [ProverAsm.Contract.Bus.jumpTableRegion] at this
      exact this ▸ h1 j hj, h2, fun j hj => ?_⟩
    obtain ⟨v, hv, he⟩ := h3 j hj
    refine ⟨v, fun t ht => ?_, he⟩
    have ht4 : t < 4 := by simpa using ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hv t ht, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk (4 * j + t) (by show _ < 4 * accumulateFormArms.length; omega)
  · rw [rcx, rsi, hwo, ← hcz]
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hpw
    have hnewB : ∀ x ∈ vb 40 pr ++ vb 24 c, 0 < x.2 ∧ NewBlk (widen a σ0) m0 σ m x.1 x.2 := fun x hx => by
      have := hB.2 x (hXB x ((List.mem_append.mp hx).elim (hvp x) (hvc x)))
      exact ⟨this.1, this.2.1⟩
    have hbn := hB.nw _ (hXB _ hbm)
    unfold NoWrap at hbn
    dsimp only at hbn
    refine call_regions h hSr hd hrt (x0 := (off (g (78 + s)) (72 * ownT a s b), 72)) (new := vb 40 pr ++ vb 24 c) (o := 280) (n := 24) (by decide) (by decide) (by decide) (fun x hx => ?_) (.cons (fun y hy => ?_) ?_) (acc_tabs h hj)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨show 0 < 72 by decide, hform72⟩
      · exact hnewB x hx
    · have := hp1 y ((List.mem_append.mp hy).elim (fun h => List.mem_append_right _ h) fun h => List.mem_append_left _ h)
      unfold Apart at this ⊢
      dsimp only at this ⊢
      rw [toNat_off (by omega)]
      omega
    · exact (List.perm_append_comm.pairwise_iff fun h => Or.symm h).mp hp2
  · intro q hq
    rw [rcx, hwo, ← hcz]
    obtain ⟨hno, hns⟩ := input_ok h hrt hq
    refine ⟨hno, fun hs => hns (callee_stack h.toBalanceEntry hSr hd hs).1, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := range_byte hr
      refine hnin hq ?_
      rw [off, off_off]
      exact inBlk_of hbm (hB.nw _ (hXB _ hbm)) (by show _ < 432; omega)
    · obtain ⟨j, hj, rfl⟩ := range_byte hr
      rcases hpl with h0 | hx
      · rw [h0] at hj; omega
      · exact hnin hq (inBlk_of (hvp _ hx) (hB.nw _ (hXB _ (hvp _ hx))) hj)
    · obtain ⟨j, hj, rfl⟩ := range_byte hr
      rcases hcl with h0 | hx
      · rw [h0] at hj; omega
      · exact hnin hq (inBlk_of (hvc _ hx) (hB.nw _ (hXB _ (hvc _ hx))) hj)
  · rw [rdi, h112]
    unfold NoWrap at hpn ⊢
    rw [toNat_off (by omega)]; omega
  · rw [hsz]; exact hfit
  · omega

end

end

end ProverAsm.Bus.X64.Balance.Decompose
