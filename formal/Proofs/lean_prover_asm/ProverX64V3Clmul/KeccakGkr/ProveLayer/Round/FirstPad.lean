module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstPadWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstSum
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadLoop
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Model.KeccakGkr.Layer.Basic
import ProverAsm.Heavy

/-!
# The first table's groups that are padding alone (x86-64)

- `YM`, `YR`: the state between two segments;
- `YM.turn`, `YM.loop`: a segment's padding groups, all of them;
- `FirstSummed.passed`: from `5465` over the number of segments, by a division, to the sums of the pass at `11456` (`5638`): they are the model's (`firstAll`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Layer (RoundData Rows)
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (WordsAt AddSpec roundAddLabel addFrame)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- The sums of the first table's pass, of the model. -/
def firstAll (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) : SumsW := passSumsW (basisAt x.s) x.s (roundData a x.s) (firstL a) padsW (a.claim.point.drop 5) (firstWrite a d x)

/-- … after the padding groups of the first `j` segments. -/
abbrev firstTo (a : LayerArgs) (d : Nat) (x : LayerState) (padsW : Array WRow) (j : Nat) : SumsW := padSums (basisAt x.s) x.s (roundData a x.s) (firstL a) padsW (a.claim.point.drop 5) j (firstSums a d x padsW)

/-- **Between two segments**: the padding groups of the first `j` are added. Conditions not shown together. -/
structure YM [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (x : LayerState) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (cw eb : BitVec 64) (j : Nat) (m : MachineData) : Prop extends FirstSummed rt S a d m0 lines P x padsW sp pf pv σ cw eb (firstTo a d x padsW j) m where
  segs : FW m0 m 32 2

/-- The registers of the loop: the number of a segment's padding groups, those of them that go by eights, the first segment's weights, the segment, the groups of a segment. -/
structure YR (a : LayerArgs) (eb : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  rbx : reg m .rbx = BitVec.ofNat 64 (firstGroups a - firstTasks a)
  r12 : reg m .r12 = BitVec.ofNat 64 (8 * ((firstGroups a - firstTasks a) / 8))
  r13 : reg m .r13 = eb + BitVec.ofNat 64 (24 * firstTasks a)
  r15 : reg m .r15 = BitVec.ofNat 64 j
  rsi : reg m .rsi = BitVec.ofNat 64 (firstGroups a)

end

public section

/-- The count of the loop that takes eight weights a turn. -/
theorem and_down8 {n : Nat} (hn : n < 2 ^ 64) : BitVec.ofNat 64 n &&& BitVec.ofNat 64 18446744073709551608 = BitVec.ofNat 64 (8 * (n / 8)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 hn, nat64 (by decide), nat64 (by omega)]
  have e1 : (18446744073709551608 : Nat) = (2 ^ 61 - 1) <<< 3 := by decide
  have e2 : 8 * (n / 8) = (n >>> 3) <<< 3 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h : 3 ≤ i
  · rw [show 3 + (i - 3) = i by omega]
    by_cases h' : i - 3 < 61
    · simp [h, h']
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h]

/-- **The facts of the sums' state after a stretch** that keeps the objects and writes none of their words. -/
theorem FirstSummed.set [Host] {rt : Runtime} {S d : Nat} {a : LayerArgs} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ σ' : RtState}
    {cw eb : BitVec 64} {s s' : SumsW} {W : List (Nat × Nat)} (H : FirstSummed rt S a d m0 lines P x padsW sp pf pv σ cw eb s m) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d)
    (E : Eff (a.call rt S m0) (firstK a P cw eb) W m.dmem m'.dmem) (hW : offR firstR W = true) (hB : Base (a.call rt S m0) lines (firstBl a P cw eb) sp pf pv σ' 16 m') (hs : SumsF m0 m'.dmem 11456 s') :
    FirstSummed rt S a d m0 lines P x padsW sp pf pv σ' cw eb s' m' := ⟨hB, H.keep.eff E hW, hs, first_rows H.keep.sizes.1 (first_room N) E H.rows⟩

section
variable [Host] {k S Si d : Nat} {rt : Runtime} {a : LayerArgs} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {cw eb : BitVec 64} {j : Nat} {st : MachineState}

theorem YM.set (H : YM rt S a d m0 lines P x padsW sp pf pv σ cw eb j m) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) {W : List (Nat × Nat)} {j' : Nat} (E : Eff (a.call rt S m0) (firstK a P cw eb) W m.dmem m'.dmem)
    (hW : offR (firstR ++ [(32, 40)]) W = true) (hB : Base (a.call rt S m0) lines (firstBl a P cw eb) sp pf pv σ 16 m') (hs : SumsF m0 m'.dmem 11456 (firstTo a d x padsW j')) : YM rt S a d m0 lines P x padsW sp pf pv σ cw eb j' m' :=
  ⟨H.toFirstSummed.set N E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)) hB hs,
    fwSame (E.fr (R := [(32, 40)]) (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_right firstR hab))) (by decide) H.segs⟩

/-- **The padding groups of one segment.** -/
theorem YM.turn (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d)
    (hT : firstTasks a < firstGroups a) (hj : j < 2) (H : YM rt S a d m0 lines P x padsW sp pf pv σ cw eb j st.data) (R : YR a eb j st.data) (hpc : st.pc = Host.addrOf (k + 5526)) :
    Eventually (step1 Host.exe) (fun st' ↦ YM rt S a d m0 lines P x padsW sp pf pv σ cw eb (j + 1) st'.data ∧
      (j + 1 < 2 ∧ st'.pc = Host.addrOf (k + 5526) ∧ YR a eb (j + 1) st'.data ∨ j + 1 = 2 ∧ st'.pc = Host.addrOf (k + 5638))) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ firstK a P cw eb, KeptB (a.call rt S m0) (firstBl a P cw eb) b := firstK_kept fun _ h ↦ h
  have hG : firstGroups a * 2 ≤ 2 ^ (firstPt a).length := first_groups N.low N.point
  have pdN : a.pads.1.toNat + 8 * a.pads.2 ≤ 2 ^ 64 := (he.rsOk (a.pads.1, 8 * a.pads.2) (scratch_rs (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).1
  set G := firstGroups a with hGd
  set Ta := firstTasks a with hTd
  have hN : 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64 := by
    have h1 : eb.toNat + 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64 := KeptB.ok he H.pt.run (b := (eb, 24 * 2 ^ (firstPt a).length)) (.inl (List.mem_cons_self ..))
    omega
  have hGj : G * j + G ≤ 2 ^ (firstPt a).length := by
    have := Nat.mul_le_mul_left G (Nat.succ_le_of_lt hj); rw [Nat.mul_succ] at this; omega
  have hn0 : 0 < G - Ta := by omega
  have hn60 : G - Ta < 2 ^ 60 := by omega
  have hle : 24 * (G * j + Ta) + 24 * (G - Ta) ≤ 24 * 2 ^ (firstPt a).length := by omega
  -- The head.
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := []) ycRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  have head : ∃ g, T = toYC g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    exact hTm.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨g, rfl⟩ := head
  have E1 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16), (5328, 5392)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
  have M1 := H.set N E1 (by decide) p1 (SumsF.keep (c := a.call rt S m0) H.sums E1 (by decide))
  have c1 : (!decide (G - Ta < 8)) = g := by
    have := W1.conds (.not (.cmp .ult .W64 (.reg .rbx) (.lit 8)), g) (by simp [toYC])
    have : (!decide (reg st.data .rbx < BitVec.ofNat 64 8)) = g := this
    rw [R.rbx, decNatLt (by omega) (by decide)] at this
    exact this
  have hp1 : pdF.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = a.pads.1 + BitVec.ofNat 64 (38400 * j) := by
    show (fL 464).eval _ + reg st.data .r15 * BitVec.ofNat 64 38400 = _
    rw [show (fL 464).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = _ from fl_eval64 (c := a.call rt S m0) H.keep.pads.1, R.r15, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hax : reg s1.data .rax = eb + BitVec.ofNat 64 (24 * (G * j + Ta)) := by
    refine (W1.regs (.rax, wtF) (by simp [toYC])).trans ?_
    show reg st.data .r13 + (reg st.data .r15 * reg st.data .rsi + reg st.data .r15 * reg st.data .rsi * 2#64) * 8#64 = _
    rw [R.r13, R.r15, R.rsi, ← BitVec.ofNat_mul, Round.tri_toNat, Prove.add_add_ofNat, Nat.mul_comm j]
    congr 2
    show 24 * Ta + 24 * (G * j) = 24 * (G * j + Ta)
    omega
  have kr1 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s1.data r = reg st.data r := fun r hr ↦ W1.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have rw1 : ∀ q < 4, WordAt s1.data.dmem (lf m0 (5312 + 16 * q)) 8 (a.pads.1 + BitVec.ofNat 64 (38400 * j)).toNat ∧ WordAt s1.data.dmem (lf m0 (5312 + 16 * q + 8)) 8 4800 := fun q hq ↦ by
    have m1 : ∀ w ∈ [(0, 5328 + 16 * q, pdF), (0, 5336 + 16 * q, .lit 4800)], w ∈ (toYC g).words := fun w hw ↦ List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, hw⟩
    have a1 := W1.wordS (r := 0) (o := 5328 + 16 * q) (v := pdF) (m1 _ (by simp)) rfl hp1
    have a2 := W1.wordS (r := 0) (o := 5336 + 16 * q) (v := .lit 4800) (m1 _ (by simp)) rfl (y := 4800#64) rfl
    exact ⟨fw_of (c := a.call rt S m0) (o := 5312 + 16 * q) (by rw [show 5312 + 16 * q + 16 = 5328 + 16 * q by omega]; exact a1), fw_of (c := a.call rt S m0) (o := 5312 + 16 * q + 8) (by rw [show 5312 + 16 * q + 8 + 16 = 5336 + 16 * q by omega]; exact a2)⟩
  obtain ⟨S1, hm1, hl1⟩ := W1.raw
  have zl : ∀ r ∈ (if g then [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] else [.mm0]), ∀ q < (if g then 4 else 2), lane64 (s1.data.zmms.get512 r) q = 0#64 := fun r hr q hq ↦ by
    have hl1 : ((if g then [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5] else [.mm0]).all fun r ↦ (List.range (if g then 4 else 2)).all fun j ↦ laneIs S1 r j (· = .lit 0)) = true := hl1
    rw [List.all_eq_true] at hl1
    have := List.all_eq_true.mp (hl1 r hr) q (List.mem_range.mpr hq)
    exact lane_eq hm1 (by cases g <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hq <;> omega) this rfl
  -- The sum of the weights.
  set f : Nat → E := fun e ↦ (passEq (firstL a) (a.claim.point.drop 5)).getD (G * j + Ta + e) 0 with hf
  have S1' : PdS (a.call rt S m0) lines (firstBl a P cw eb) sp pf pv σ (firstK a P cw eb) (eb, 24 * 2 ^ (firstPt a).length) (24 * (G * j + Ta)) (G - Ta) f s1.data s1.data :=
    ⟨p1, .refl, fun e he' ↦ by rw [show 24 * (G * j + Ta) + 24 * e = 24 * (G * j + Ta + e) by omega]; exact M1.keep.eqs _ (by omega), hax, fun _ _ ↦ rfl⟩
  have b0 : (eb, 24 * 2 ^ (firstPt a).length) ∈ firstK a P cw eb := List.mem_cons_self ..
  have q12 := (kr1 .r12 (by simp)).trans R.r12
  have qn : reg s1.data firstAt.rn = BitVec.ofNat 64 (G - Ta) := (kr1 .rbx (by simp)).trans R.rbx
  refine (S1'.all firstAt_ok hp he hKb b0 hle q12 qn hn60 hn0 (g := g) (fun h ↦ by subst h; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1; omega) (W1.regs (.rcx, .lit 0) (by simp [toYC])) (fun h ↦ by subst h; exact W1.regs (.rdx, .lit 0) (by simp [toYC])) zl
    (by have h := W1.stop; cases g <;> exact h)).bind fun s2 ⟨H2, g2, a0, a1, a2⟩ ↦ ?_
  rw [show firstAt.sum = 5625 from rfl] at g2
  have M2 := M1.set N H2.eff (by decide) H2.pt (SumsF.keep (c := a.call rt S m0) M1.sums H2.eff (by decide))
  -- The call.
  refine H2.pt.walkS hp he g2 5634 (fx := []) (w := []) (r := []) ygRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have E3 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16), (3024, 3048)] s2.data.dmem s3.data.dmem := walk_eff he H2.pt.run L3 hKb fun _ h ↦ no h
  have K3 := M2.keep.eff E3 (by decide)
  have sums3 := SumsF.keep (c := a.call rt S m0) M2.sums E3 (by decide)
  have kr3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s3.data r = reg st.data r := fun r hr ↦ (W3.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans ((H2.kr r hr).trans (kr1 r hr))
  have hsum : (∑ e ∈ Finset.range (G - Ta), f e) = padEq (firstL a) (a.claim.point.drop 5) j := by
    unfold padEq
    rw [ProverAsm.Model.KeccakGkr.Layer.sumRange_eq]
  rw [hsum] at a0 a1 a2
  have hel : ElemAt s3.data.dmem (lf m0 3008) (padEq (firstL a) (a.claim.point.drop 5) j) := by
    refine ⟨?_, ?_, ?_⟩
    · exact word_kw (fw_of (c := a.call rt S m0) (o := 3008) (W3.wordS (r := 0) (o := 3024) (v := .vreg .mm0 0) (by simp [toYG]) rfl a0))
    · rw [show lf m0 3008 + 8#64 = lf m0 3016 from lf_add m0 3008 8]; exact word_kw (fw_of (c := a.call rt S m0) (o := 3016) (W3.wordS (r := 0) (o := 3032) (v := .vreg .mm0 1) (by simp [toYG]) rfl a1))
    · rw [show lf m0 3008 + 16#64 = lf m0 3024 from lf_add m0 3008 16]; exact word_kw (fw_of (c := a.call rt S m0) (o := 3024) (W3.wordS (r := 0) (o := 3040) (v := .reg .rcx) (by simp [toYG]) rfl a2))
  have S13 : Same (FrB m0 [(5312, 5376)]) s1.data.dmem s3.data.dmem := fun q hq ↦ (E3.fr (R := [(5312, 5376)]) (by decide) q hq).trans (H2.eff.fr (R := [(5312, 5376)]) (by decide) q hq)
  have rw3 : ∀ q < 4, WordAt s3.data.dmem (lf m0 (5312 + 16 * q)) 8 (a.pads.1 + BitVec.ofNat 64 (38400 * j)).toNat ∧ WordAt s3.data.dmem (lf m0 (5312 + 16 * q + 8)) 8 4800 := fun q hq ↦
    ⟨fwSame S13 (by interval_cases q <;> decide) (rw1 q hq).1, fwSame S13 (by interval_cases q <;> decide) (rw1 q hq).2⟩
  have hcl : (a.call rt S m0).l.toNat + 74480 ≤ 2 ^ 64 := he.frameOk.1.frame_nw
  have hsN : NoWrap (lf m0 11456) 576 := by
    have : ((a.call rt S m0).l + BitVec.ofNat 64 11472).toNat = (a.call rt S m0).l.toNat + 11472 := he.frameOk.1.base_add (o := 11472) (by show 11472 < 74480; decide)
    rw [show lf m0 11456 = (a.call rt S m0).l + BitVec.ofNat 64 11472 from lf_eq (a.call rt S m0) 11456]; unfold NoWrap; omega
  have rg : ∀ {q : Reg64} {o : Nat}, (q, Sym.ptr 0 (.ofNat (o + 16))) ∈ toYG.regs → reg s3.data q = lf m0 o := fun {q o} hq ↦ (W3.regs _ hq).trans ((ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm)
  have hrow := K3.padRows j hj
  have hD := K3.roundOk.addData he p3.run K3.field K3.words4.2.2.1.2 K3.words4.2.2.2.2 (u := 11456) (r := 5312) (e := 3008) hrow rw3 hel ⟨hsN, fun n hn ↦ by rw [lf_add]; exact sums3 n hn⟩ (rg (o := 1136) (by simp [toYG])) (rg (o := 11456) (by simp [toYG]))
    (rg (o := 5312) (by simp [toYG])) (rg (o := 3008) (by simp [toYG]))
  have A3 : AtCall k (a.call rt S m0) lines _ sp pf pv σ roundAddLabel 5634 s3 := ⟨p3, W3.stop.1, W3.stop.2⟩
  refine p3.run.add hadd hSi he p3.rsp p3.df A3.pc hD (os := 11472) (lf_eq (a.call rt S m0) 11456) (by decide) (addReads he p3.run (fun b hb ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp [firstBl, Ptrs2.blocks]) hrow (by decide)
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), fun q hq ↦ sub_in (b := (a.pads.1, 8 * a.pads.2)) (show _ + 38400 ≤ 8 * a.pads.2 by rw [K3.sizes.2]; omega) hq⟩) fun s4 h1 h2 h3 L4 h5 ↦ ?_
  have L4' : LSt (a.call rt S m0).dc 16 (KeepBut (a.call rt S m0) σ s3.data.dmem (fun _ ↦ False) fun _ ↦ False) _ s3.data σ s4.data := L4.sub fun q hq ↦ hq.1
  have A4 := A3.back he h1 h2 L4' (fun _ hq ↦ hq.elim False.elim False.elim) h3
  have E4 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16), (11472, 12048)] s3.data.dmem s4.data.dmem := L4.eff fun b hb q hq ↦ (hKb b hb).keep he p3.run hq
  have M4 := M2.set N ((E3.mono (W' := [(0, 16), (3024, 3048), (11472, 12048)]) (fun _ h ↦ h) (by decide)).trans (E4.mono (fun _ h ↦ h) (by decide))) (by decide) A4.toBase (j' := j + 1) (fun n hn ↦ by
    have := h5.2 n hn
    rw [show (a.call rt S m0).l + BitVec.ofNat 64 11472 = lf m0 11456 from (lf_eq (a.call rt S m0) 11456).symm, lf_add] at this
    unfold firstTo
    rw [padSums_succ]
    exact this)
  have kr4 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s4.data r = reg st.data r := fun r hr ↦ (h2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans (kr3 r hr)
  -- The end of the turn.
  refine A4.toBase.walkS hp he A4.pc 0 (fx := []) (w := []) (r := []) yhRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s5 W5 p5 L5 ↦ ?_
  have tail : ∃ g, T = toYH g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    exact hTm.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨g', rfl⟩ := tail
  have E5 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16)] s4.data.dmem s5.data.dmem := walk_eff he A4.run L5 hKb fun _ h ↦ no h
  have M5 := M4.set N E5 (by decide) p5 (SumsF.keep (c := a.call rt S m0) M4.sums E5 (by decide))
  have eb5 : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval (sE s4.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (j + 1) := by
    show reg s4.data .r15 + BitVec.ofNat 64 1 = _
    rw [(kr4 .r15 (by simp)).trans R.r15, ← BitVec.ofNat_add]
  have c5 : decide (j + 1 < 2) = g' := by
    have := W5.conds (.cmp .ult .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (fL 32), g') (by simp [toYH])
    have : decide ((Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval (sE s4.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) < (fL 32).eval (sE s4.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec)) = g' := this
    rw [eb5, show (fL 32).eval (sE s4.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = _ from fl_eval (c := a.call rt S m0) M4.segs, decNatLt (by omega) (by omega)] at this
    exact this
  have kr5 : ∀ r ∈ [Reg64.rbx, .r12, .r13], reg s5.data r = reg st.data r := fun r hr ↦ (W5.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (kr4 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp))
  refine .done _ ⟨M5, ?_⟩
  cases g' with
  | true =>
    exact .inl ⟨of_decide_eq_true c5, W5.stop, (kr5 .rbx (by simp)).trans R.rbx, (kr5 .r12 (by simp)).trans R.r12, (kr5 .r13 (by simp)).trans R.r13, (W5.regs (.r15, .bin .add .W64 (.reg .r15) (.lit 1)) (by simp [toYH])).trans eb5,
      (W5.regs (.rsi, fL 160) (by simp [toYH])).trans (fl_eval (c := a.call rt S m0) M4.keep.counts.2)⟩
  | false => exact .inr ⟨by have := of_decide_eq_false c5; omega, W5.stop⟩

/-- **The segments that are left.** -/
theorem YM.loop (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d)
    (hT : firstTasks a < firstGroups a) : ∀ (n j : Nat) (st : MachineState), 2 - j = n → j < 2 → YM rt S a d m0 lines P x padsW sp pf pv σ cw eb j st.data → YR a eb j st.data → st.pc = Host.addrOf (k + 5526) →
      Eventually (step1 Host.exe) (fun st' ↦ YM rt S a d m0 lines P x padsW sp pf pv σ cw eb 2 st'.data ∧ st'.pc = Host.addrOf (k + 5638)) st := by
  intro n
  induction n with
  | zero => intro j st hN hj; omega
  | succ n ih =>
    intro j st hN hj H R hpc
    refine (H.turn hadd hSi hp he N hT hj R hpc).bind fun s1 ⟨H1, h1⟩ ↦ ?_
    rcases h1 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact ih (j + 1) s1 (by omega) h1 H1 h3 h2
    · exact .done _ ⟨h1 ▸ H1, h2⟩

/-- The weights are two segments' groups. -/
theorem first_groups_eq (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d) : 2 ^ (firstPt a).length / firstGroups a = 2 := by
  have hP := N.low
  have hlen : a.claim.point.length = ProverAsm.Model.KeccakGkr.Stage.packLog a.steps + 1 := N.point
  have e1 : (firstL a).m = 2 * 2 ^ (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps - 5) := rfl
  unfold firstGroups firstPt
  rcases Nat.eq_or_lt_of_le hP with h | h
  · have e2 : (firstL a).m = 2 := by rw [e1, ← h]; rfl
    rw [e2, ite_eq_right (by decide), List.length_drop, hlen, ← h]
    decide
  · obtain ⟨k, hk⟩ : ∃ k, ProverAsm.Model.KeccakGkr.Stage.packLog a.steps = k + 6 := ⟨ProverAsm.Model.KeccakGkr.Stage.packLog a.steps - 6, by omega⟩
    have e2 : (firstL a).m = 4 * 2 ^ k := by rw [e1, hk, show k + 6 - 5 = k + 1 by omega, Nat.pow_succ]; omega
    have hk0 := Nat.two_pow_pos k
    rw [e2, Nat.min_eq_right (by omega), ite_eq_left rfl, List.length_drop, List.length_drop, hlen, hk, show k + 6 + 1 - 5 - 1 = k + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ hk0]

/-- **The groups that are padding alone** (`5465` to `5638`). -/
theorem FirstSummed.passed (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (ProverAsm.Model.KeccakGkr.Stage.packLog a.steps) d)
    (H : FirstSummed rt S a d m0 lines P x padsW sp pf pv σ cw eb (firstSums a d x padsW) st.data) (r15 : reg st.data .r15 = BitVec.ofNat 64 (firstTasks a)) (hpc : st.pc = Host.addrOf (k + 5465)) :
    Eventually (step1 Host.exe) (fun st' ↦ FirstSummed rt S a d m0 lines P x padsW sp pf pv σ cw eb (firstAll a d x padsW) st'.data ∧ st'.pc = Host.addrOf (k + 5638)) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ firstK a P cw eb, KeptB (a.call rt S m0) (firstBl a P cw eb) b := firstK_kept fun _ h ↦ h
  obtain ⟨z1, z2, z3, z4, z5⟩ := first_sizes N.low N.written
  have t1 : firstTasks a ≤ firstGroups a := (tasks_le z2 z3).1
  have hG : firstGroups a * 2 ≤ 2 ^ (firstPt a).length := first_groups N.low N.point
  have hGq := first_groups_eq N
  have hpad : firstAll a d x padsW = if firstTasks a < firstGroups a then firstTo a d x padsW 2 else firstSums a d x padsW :=
    passSums_eq (basisAt x.s) x.s (roundData a x.s) (firstL a) padsW (a.claim.point.drop 5) (firstWrite a d x)
  set G := firstGroups a with hGd
  set Ta := firstTasks a with hTd
  have hN : 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64 := by
    have h1 : eb.toNat + 24 * 2 ^ (firstPt a).length ≤ 2 ^ 64 := KeptB.ok he H.pt.run (b := (eb, 24 * 2 ^ (firstPt a).length)) (.inl (List.mem_cons_self ..))
    omega
  have f1 : (fL 160).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 G := fl_eval (c := a.call rt S m0) H.keep.counts.2
  have f3 : (fL 1264).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (2 ^ (firstPt a).length) := fl_eval (c := a.call rt S m0) H.keep.eq.2.2
  have f4 : two5.eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = 2#64 := by
    show BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 7870610804782742023) ((fL 416).eval _)) (BitVec.ofNat 64 11) = _
    rw [show (fL 416).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = _ from fl_eval (c := a.call rt S m0) H.keep.pads.2]
    decide +kernel
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := []) yaRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  have cn : ∀ {g : Bool}, (npF, g) ∈ T.conds → (decide (G < Ta) || decide (G = Ta)) = g := fun hg ↦ by
    have := W1.conds _ hg
    have : (decide ((fL 160).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) < reg st.data .r15) || decide ((fL 160).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = reg st.data .r15)) = _ := this
    rw [f1, r15, decNatLt (by omega) (by omega), decNat (by omega) (by omega)] at this
    exact this
  simp only [toYAs, List.mem_cons, List.not_mem_nil, or_false] at hTm
  have main : ∀ g, T = toYA g → Eventually (step1 Host.exe) (fun st' ↦ FirstSummed rt S a d m0 lines P x padsW sp pf pv σ cw eb (firstAll a d x padsW) st'.data ∧ st'.pc = Host.addrOf (k + 5638)) s1 := by
    rintro g rfl
    have hlt : Ta < G := by
      have := cn (g := false) (by simp [toYA])
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
      omega
    have E1 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
    have c1 : decide (BinOp.apply .shr .W64 ((fL 1264).eval _ ||| (fL 160).eval _) (BitVec.ofNat 64 32) = 0#64) = g := W1.conds (smC (fL 1264) (fL 160), g) (by simp [toYA])
    rw [f1, f3] at c1
    have sz : (if g then Width.W32 else .W64) = .W32 ∧ 2 ^ (firstPt a).length < 2 ^ 32 ∧ G < 2 ^ 32 ∨ (if g then Width.W32 else .W64) = .W64 ∧ 2 ^ (firstPt a).length < 2 ^ 64 ∧ G < 2 ^ 64 := by
      cases g
      · exact .inr ⟨rfl, by omega, by omega⟩
      · rw [decide_eq_true_eq, shr32] at c1
        exact .inl ⟨rfl, or_shr (by omega) (by omega) c1⟩
    have A1 : AtL k (a.call rt S m0) lines (firstBl a P cw eb) sp pf pv σ (if g then 5512 else 5479) s1 := ⟨p1, W1.stop⟩
    refine (A1.divN hp he sz (r := .rsi) (by cases g <;> decide +kernel) (by omega) ((W1.regs (.rax, fL 1264) (by simp [toYA])).trans f3) (W1.regs (.rdx, .lit 0) (by simp [toYA])) ((W1.regs (.rsi, fL 160) (by simp [toYA])).trans f1)).bind fun s2 ⟨A2, m2, a2, _, r2⟩ ↦ ?_
    rw [hGq] at a2
    have E2 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16)] st.data.dmem s2.data.dmem := E1.trans fun q _ ↦ m2 q
    have H2 := H.set N E2 (by decide) A2.toBase (SumsF.keep (c := a.call rt S m0) H.sums E2 (by decide))
    have si2 : reg s2.data .rsi = BitVec.ofNat 64 G := (r2 .rsi (by decide) (by decide)).trans ((W1.regs (.rsi, fL 160) (by simp [toYA])).trans f1)
    have di2 : reg s2.data .rdi = 2#64 := (r2 .rdi (by decide) (by decide)).trans ((W1.regs (.rdi, two5) (by simp [toYA])).trans f4)
    have q152 : reg s2.data .r15 = BitVec.ofNat 64 Ta := (r2 .r15 (by decide) (by decide)).trans ((W1.keptS (by simp [toYA, keepRs])).trans r15)
    have bx2 : reg s2.data .rbx = BitVec.ofNat 64 (G - Ta) := by
      refine (r2 .rbx (by decide) (by decide)).trans ((W1.regs (.rbx, .bin .sub .W64 (fL 160) (.reg .r15)) (by simp [toYA])).trans ?_)
      show (fL 160).eval _ - reg st.data .r15 = _
      rw [f1, r15, sub64 (by omega) (by omega)]
    have g2 : s2.pc = Host.addrOf (k + if g then 5513 else 5480) := by rw [A2.pc]; cases g <;> rfl
    refine H2.pt.walkS hp he g2 0 (fx := []) (w := []) (r := []) (ybRun g) rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
    have hsg : sgF.eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = 2#64 := by
      show (if decide (reg s2.data .rax < reg s2.data .rdi) = true then reg s2.data .rax else reg s2.data .rdi) = _
      rw [a2, di2]; rfl
    simp only [toYB, List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with rfl | rfl
    · have hz : decide (sgF.eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) &&& sgF.eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 0) = true :=
        W3.conds (.cmp .eq .W64 (.bin .and .W64 sgF sgF) (.lit 0), true) (by simp)
      rw [hsg] at hz
      exact absurd hz (by decide)
    have E3 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16), (48, 56)] s2.data.dmem s3.data.dmem := walk_eff he H2.pt.run L3 hKb fun _ h ↦ no h
    have s3' := SumsF.keep (c := a.call rt S m0) H2.sums E3 (by decide)
    rw [← padSums_zero (tb := basisAt x.s) (s := x.s) (rd := roundData a x.s) (dst := firstL a) (pads := padsW) (pt := a.claim.point.drop 5) (sums := firstSums a d x padsW)] at s3'
    have M3 : YM rt S a d m0 lines P x padsW sp pf pv σ cw eb 0 s3.data := ⟨H2.set N E3 (by decide) p3 s3', fw_of (c := a.call rt S m0) (o := 32) (W3.wordS (r := 0) (o := 48) (v := sgF) (by simp) rfl hsg)⟩
    have R3 : YR a eb 0 s3.data := by
      refine ⟨(W3.keptS (by simp [keepRs])).trans bx2, (W3.regs (.r12, .bin .and .W64 (.reg .rbx) (.lit 18446744073709551608)) (by simp)).trans ?_,
        (W3.regs (.r13, .bin .add .W64 (fL 1256) (.bin .shl .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 3))) (by simp)).trans ?_, W3.regs (.r15, .lit 0) (by simp), (W3.keptS (by simp [keepRs])).trans si2⟩
      · show reg s2.data .rbx &&& BitVec.ofNat 64 18446744073709551608 = _
        rw [bx2]; exact and_down8 (by omega)
      · show (fL 1256).eval _ + BinOp.apply .shl .W64 (reg s2.data .r15 + reg s2.data .r15 * 2#64) (BitVec.ofNat 64 3) = _
        rw [show (fL 1256).eval (sE s2.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = eb from fl_eval64 (c := a.call rt S m0) H2.keep.eq.2.1, q152, Round.tri_toNat', shl3]
        congr 2; omega
    refine (M3.loop hadd hSi hp he N hlt _ 0 s3 rfl (by decide) R3 W3.stop).mono fun s4 ⟨H4, h4⟩ ↦ ⟨?_, h4⟩
    rw [hpad, ite_eq_left hlt]
    exact H4.toFirstSummed
  rcases hTm with rfl | rfl | rfl
  · have hge : ¬Ta < G := by
      have := cn (g := true) (by simp)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      omega
    have E1 : Eff (a.call rt S m0) (firstK a P cw eb) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
    refine .done _ ⟨?_, W1.stop⟩
    rw [hpad, ite_eq_right hge]
    exact H.set N E1 (by decide) p1 (SumsF.keep (c := a.call rt S m0) H.sums E1 (by decide))
  · exact main _ rfl
  · exact main _ rfl

end

end

#guard_axioms YM.turn
#guard_axioms FirstSummed.passed

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
