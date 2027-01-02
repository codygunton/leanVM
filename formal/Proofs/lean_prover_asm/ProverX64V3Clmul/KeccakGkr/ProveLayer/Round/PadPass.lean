module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadLoop
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Model.KeccakGkr.Layer.Basic
import ProverAsm.Heavy

/-!
# From the slots' sums to the pass's (x86-64)

`SummedCut.passed`: from `7357` over the number of segments, by a division, and the groups that are padding alone, to `PassedCut` (`7538`): the sums of the pass are the model's (`passSumsW`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Layer (TailState RoundData Rows)
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (WordsAt AddSpec roundAddLabel addFrame)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

public section

section
variable [Host] {k S Si : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb : BitVec 64} {j : Nat} {st : MachineState}

/-- **The loop's registers** (`7369`, or `7403` after a division of 32 bits, to `7425`). -/
theorem PadQ.start {g : Bool} (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hsg : (nextL tw.layout (tw.bound ++ [ch])).segments = 1 ∨ (nextL tw.layout (tw.bound ++ [ch])).segments = 2)
    (hN : 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64) (hG : grpN tw ch ≤ 2 ^ (taskPt a i tw ch).length) (hT : taskN tw ch < grpN tw ch) (H : PadQ rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (hpc : st.pc = Host.addrOf (k + if g then 7403 else 7369)) :
    Eventually (step1 Host.exe) (fun st' ↦ PadM rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb 0 st'.data ∧ PadR tw ch 0 st'.data ∧ reg st'.data .rsi = BitVec.ofNat 64 (grpN tw ch) ∧ st'.pc = Host.addrOf (k + 7425)) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) (foldBl a i P ch tw pw eb) b := foldK_kept fun _ h ↦ h
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := []) (gbRun g) (by cases g <;> rfl) ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s3 W3 p3 L3 ↦ ?_
  set env := sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec with henv
  obtain ⟨hsgE, hby, hnu, h12⟩ := gb_eval (env := env) (g := g) hsg (show 24 * (grpN tw ch - taskN tw ch) < 2 ^ 64 by omega) H.rax H.rcx (fl_eval (c := a.call rt S m0) H.keep.held.table.padWords.2.2)
  simp only [toGB, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl
  · have hz : decide ((sgS g).eval env &&& (sgS g).eval env = BitVec.ofNat 64 0) = true := W3.conds (.cmp .eq .W64 (.bin .and .W64 (sgS g) (sgS g)) (.lit 0), true) (by simp)
    rw [hsgE, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hz
    omega
  have E3 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (112, 120), (208, 216)] st.data.dmem s3.data.dmem := walk_eff he H.pt.run L3 hKb fun _ h ↦ no h
  have R3 : PadR tw ch 0 s3.data := by
    have q1 := W3.regs (.rbx, .lit 0) (by simp)
    have q2 := W3.regs (.r12, .bin .and .W64 (.lit 1152921504606846968) nuS) (by simp)
    have q3 := W3.regs (.r13, nuS) (by simp)
    have q4 := W3.regs (.r15, sgS g) (by simp)
    dsimp only at q1 q2 q3 q4
    rw [h12] at q2
    rw [hnu] at q3
    rw [hsgE] at q4
    exact ⟨q1, q2, q3, q4⟩
  have w1 : FW m0 s3.data 96 (eb + BitVec.ofNat 64 (24 * taskN tw ch)).toNat := by
    refine fw_of (c := a.call rt S m0) (o := 96) (W3.wordS (r := 0) (o := 112) (v := .bin .add .W64 (fL 1016) (.bin .shl .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdi) (.lit 2))) (.lit 3))) (by simp) rfl ?_)
    show (fL 1016).eval env + BinOp.apply .shl .W64 (reg st.data .rdi + reg st.data .rdi * 2#64) (BitVec.ofNat 64 3) = _
    rw [show (fL 1016).eval env = eb from fl_eval64 (c := a.call rt S m0) H.keep.eq.2, H.rdi, Round.tri_toNat', shl3]
    congr 2; omega
  have w2 : FW m0 s3.data 192 (24 * (grpN tw ch - taskN tw ch)) := by
    have := fw_of (c := a.call rt S m0) (o := 192) (W3.wordS (r := 0) (o := 208) (v := byS) (by simp) rfl hby)
    rwa [nat64 (by omega)] at this
  have eqs3 : ∀ b < 2 ^ (taskPt a i tw ch).length, ElemAt s3.data.dmem (eb + BitVec.ofNat 64 (24 * b)) ((passEq (nextL tw.layout (tw.bound ++ [ch])) (a.claim.point.drop (i + 2))).getD b 0) := fun q hq ↦
    elemSame (E3.blk (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (List.mem_cons_self ..)) (H.eqs q hq) fun u hu ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 24 * 2 ^ (taskPt a i tw ch).length by omega)
  have sums3 := SumsF.keep (c := a.call rt S m0) H.sums E3 (by decide)
  rw [← padSums_zero (tb := basisAt x.s) (s := x.s) (rd := roundData a x.s) (dst := nextL tw.layout (tw.bound ++ [ch])) (pads := padsW) (pt := a.claim.point.drop (i + 2)) (sums := foldSums a i x ch tw padsW)] at sums3
  have g3 : FW m0 s3.data 352 (grpN tw ch) := fwSame (E3.fr (R := [(352, 360)]) (by decide)) (by decide) H.grp
  exact .done _ ⟨⟨p3, H.keep.eff (foldK_allK E3) (by decide), eqs3, sums3, g3, w1, w2⟩, R3, (W3.regs (.rsi, .reg .rsi) (by simp)).trans H.rsi, W3.stop⟩

/-- **The groups that are padding alone** (`7357` to `7538`). -/
theorem SummedCut.passed (hadd : AddSpec rt Si) (hSi : Fits (a.call rt S m0) (Si + addFrame)) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length)
    (H : SummedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st.data) (hpc : st.pc = Host.addrOf (k + 7357)) :
    Eventually (step1 Host.exe) (fun st' ↦ PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st'.data ∧ st'.pc = Host.addrOf (k + 7538)) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hKb : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) (foldBl a i P ch tw pw eb) b := foldK_kept fun _ h ↦ h
  obtain ⟨hlive, hroom⟩ := hc.foldRoom hi ch H.keep.held
  have hlay := hc.foldLay hi ch
  obtain ⟨t1, t2, t3⟩ := tasks_le hlive hlay.pow
  have hG := groups_eq (ch := ch) hc hi
  have hseg : 1 ≤ (nextL tw.layout (tw.bound ++ [ch])).segments ∧ (nextL tw.layout (tw.bound ++ [ch])).segments ≤ 2 := by rcases hlay.segs with h | h <;> omega
  have hpad := passSums_eq (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) (foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]))
  have t1 : taskN tw ch ≤ grpN tw ch := t1
  have hpad : passS a i x ch tw padsW = if taskN tw ch < grpN tw ch then padSums (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) (nextL tw.layout (tw.bound ++ [ch])).segments (foldSums a i x ch tw padsW)
    else foldSums a i x ch tw padsW := hpad
  have K0 : FoldT a i m0 P h x ch tw padsW pw eb st.data := ⟨⟨H.keep.held, H.keep.round.2, ⟨H.keep.vec.1, H.keep.vec.2.1⟩, H.keep.task, ⟨H.keep.eq.1, H.keep.eq.2.1⟩, H.rows, hlive, hroom⟩, H.keep.round.1, H.keep.point⟩
  set G := grpN tw ch with hGd
  set Ta := taskN tw ch with hTd
  set D := nextL tw.layout (tw.bound ++ [ch]) with hDd
  have hN : 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64 := by
    have h1 : eb.toNat + 24 * 2 ^ (taskPt a i tw ch).length ≤ 2 ^ 64 := KeptB.ok he H.pt.run (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (.inl (List.mem_cons_self ..))
    omega
  have hGle : G ≤ 2 ^ (taskPt a i tw ch).length := by rw [← hG]; exact Nat.le_mul_of_pos_right _ hseg.1
  have f1 : (fL 352).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 G := fl_eval (c := a.call rt S m0) H.keep.groups
  have f2 : (fL 192).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 Ta := fl_eval (c := a.call rt S m0) H.keep.tasks
  have f3 : (fL 1024).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (2 ^ (taskPt a i tw ch).length) := fl_eval (c := a.call rt S m0) H.keep.eq.2.2
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := []) gaRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hTm s1 W1 p1 L1 ↦ ?_
  have cn : ∀ {g : Bool}, (npC, g) ∈ T.conds → (decide (G < Ta) || decide (G = Ta)) = g := fun hg ↦ by
    have := W1.conds _ hg
    have : (decide ((fL 352).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) < (fL 192).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec)) ||
      decide ((fL 352).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec) = (fL 192).eval (sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 0)).toBitVec))) = _ := this
    rw [f1, f2, decNatLt (by omega) (by omega), decNat (by omega) (by omega)] at this
    exact this
  simp only [toGAs, List.mem_cons, List.not_mem_nil, or_false] at hTm
  have main : ∀ g, T = toGA g → Eventually (step1 Host.exe) (fun st' ↦ PassedCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb st'.data ∧ st'.pc = Host.addrOf (k + 7538)) s1 := by
    rintro g rfl
    have hlt : Ta < G := by
      have := cn (g := false) (by simp [toGA])
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
      omega
    have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
    have c1 : decide (BinOp.apply .shr .W64 ((fL 1024).eval _ ||| (fL 352).eval _) (BitVec.ofNat 64 32) = 0#64) = g := W1.conds (smC (fL 1024) (fL 352), g) (by simp [toGA])
    rw [f1, f3] at c1
    have sz : (if g then Width.W32 else .W64) = .W32 ∧ 2 ^ (taskPt a i tw ch).length < 2 ^ 32 ∧ G < 2 ^ 32 ∨ (if g then Width.W32 else .W64) = .W64 ∧ 2 ^ (taskPt a i tw ch).length < 2 ^ 64 ∧ G < 2 ^ 64 := by
      cases g
      · exact .inr ⟨rfl, by omega, by omega⟩
      · rw [decide_eq_true_eq, shr32] at c1
        exact .inl ⟨rfl, or_shr (by omega) (by omega) c1⟩
    have A1 : AtL k (a.call rt S m0) lines (foldBl a i P ch tw pw eb) sp pf pv σ (if g then 7402 else 7368) s1 := ⟨p1, W1.stop⟩
    refine (A1.divN hp he sz (r := .rsi) (by cases g <;> decide +kernel) (by omega) ((W1.regs (.rax, fL 1024) (by simp [toGA])).trans f3) (W1.regs (.rdx, .lit 0) (by simp [toGA])) ((W1.regs (.rsi, fL 352) (by simp [toGA])).trans f1)).bind fun s2 ⟨A2, m2, a2, _, r2⟩ ↦ ?_
    have hq : 2 ^ (taskPt a i tw ch).length / G = D.segments := by rw [← hG]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [hq] at a2
    have E2 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16)] st.data.dmem s2.data.dmem := E1.trans fun q _ ↦ m2 q
    have si2 : reg s2.data .rsi = BitVec.ofNat 64 G := (r2 .rsi (by decide) (by decide)).trans ((W1.regs (.rsi, fL 352) (by simp [toGA])).trans f1)
    have di2 : reg s2.data .rdi = BitVec.ofNat 64 Ta := (r2 .rdi (by decide) (by decide)).trans ((W1.regs (.rdi, fL 192) (by simp [toGA])).trans f2)
    have cx2 : reg s2.data .rcx = BitVec.ofNat 64 (G - Ta) := by
      refine (r2 .rcx (by decide) (by decide)).trans ((W1.regs (.rcx, .bin .sub .W64 (fL 352) (fL 192)) (by simp [toGA])).trans ?_)
      show (fL 352).eval _ - (fL 192).eval _ = _
      rw [f1, f2, sub64 (by omega) (by omega)]
    have Q2 : PadQ rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb s2.data := ⟨A2.toBase, K0.eff (foldK_allK E2) (by decide), fun q hq ↦ elemSame (E2.blk (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (List.mem_cons_self ..)) (H.keep.eqs q hq) fun u hu ↦ by
        rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 24 * 2 ^ (taskPt a i tw ch).length by omega),
      SumsF.keep (c := a.call rt S m0) H.sums E2 (by decide), fwSame (E2.fr (R := [(352, 360)]) (by decide)) (by decide) H.keep.groups, a2, cx2, si2, di2⟩
    refine ((Q2.start (g := g) hp he hlay.segs hN hGle hlt (by rw [A2.pc]; cases g <;> rfl)).bind fun s3 ⟨M3, R3, h3, g3⟩ ↦ M3.loop hadd hSi hp he hG hlt hseg.2 _ 0 s3 rfl hseg.1 R3 h3 g3).mono fun s4 ⟨H4, h4⟩ ↦ ⟨⟨H4.pt, H4.keep, ?_⟩, h4⟩
    rw [hpad, ite_eq_left hlt]
    exact H4.sums
  rcases hTm with rfl | rfl | rfl
  · have hge : ¬Ta < G := by
      have := cn (g := true) (by simp)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      omega
    have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hKb fun _ h ↦ no h
    refine .done _ ⟨⟨p1, K0.eff (foldK_allK E1) (by decide), ?_⟩, W1.stop⟩
    rw [hpad, ite_eq_right hge]
    exact SumsF.keep (c := a.call rt S m0) H.sums E1 (by decide)
  · exact main _ rfl
  · exact main _ rfl

end

end

#guard_axioms SummedCut.passed

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
