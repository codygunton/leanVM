module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotFolds
public import ProverX64V3Clmul.KeccakGkr.OpenFn.EndCut
import ProverAsm.Heavy

/-!
# `open`: a round over the slot, from cut to cut (x86-64)

`slotCut_round`: from `SlotCut r` at `2748` the run comes to `SlotCut (r + 1)` at `2748`, or from `r = 5` to `SlotsCut` at `3058`, or an allocation was refused.
`slots_run`: the rounds from `SlotCut 0` to `SlotsCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec addScalarStack)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr (foldSlots)
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.KeccakGkr.Prove (drive vecBlock)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldSpec)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr

set_option Elab.async false

@[expose] public section

/-- **After a round over the slot**: the next cut with its directive. -/
def SlotNext [Host] (k : Nat) (c : OCall) (r : Nat) (lines : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  ∃ P x sp pf pv σ, (SlotCut c (r + 1) lines P x sp pf pv σ st.data ∧ st.pc = Host.addrOf (k + 2748)) ∨ (r = 5 ∧ SlotsCut c lines P x sp pf pv σ st.data ∧ st.pc = Host.addrOf (k + 3058))

end

public section

variable [Host] {k S Sa Sg Sf r : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {P : SlotPtrs} {x : SlotState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}

/-- **A round over the slot.** -/
theorem slotCut_round (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hdup : DuplexSpec) (hg : GrowOneAbortFor f192GrowOneSym 24 8 c.rt Sg) (hSg : Fits c Sg)
    (hf : ∀ σ T cp tab ch, FoldSpec c.rt Sf σ T cp tab ch) (hSf : Fits c (Sf + 400)) (h8 : 8 ≤ Sf) (Q : SlotCut c r lines P x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 2748)) :
    Eventually (step1 Host.exe) (OutL k st (SlotNext k c r lines)) st := by
  have hr := Q.lt
  have B := Q.body
  have H : AtL k c lines (P.blocks c) sp pf pv σ 2748 st := B.atL hpc
  obtain ⟨hpr, hp59⟩ := Q.pointCap
  obtain ⟨cs, cw⟩ := Q.caps
  obtain ⟨a, b, T⟩ := slotTabs (by omega) Q.drive
  rw [show 6 - r = (5 - r) + 1 by omega] at T
  have e6 : 2 ^ (6 - r) = 2 * 2 ^ (5 - r) := by rw [show 6 - r = (5 - r) + 1 by omega, pow_succ]; omega
  have e5 : 2 ^ (5 - r + 1) = 2 * 2 ^ (5 - r) := by rw [pow_succ]; omega
  have h1 : 1 ≤ 2 ^ (5 - r) := Nat.one_le_two_pow
  have h32 : 2 ^ (5 - r) ≤ 32 := Nat.pow_le_pow_right (by decide) (by omega : 5 - r ≤ 5)
  have sa : a.size = 64 * 2 ^ (6 - r) := by rw [T.sa, e5, e6]
  have sb : b.size = 64 * 2 ^ (6 - r) := by rw [T.sb, e5, e6]
  have msl : vecBlock P.slices ∈ P.blocks c := by simp [SlotPtrs.blocks]
  have mwt : vecBlock P.weights ∈ P.blocks c := by simp [SlotPtrs.blocks]
  have mpt : (P.ptP, 24 * c.nv) ∈ P.blocks c := by simp [SlotPtrs.blocks]
  have cap : ∀ b : BitVec 64 × Nat, vecBlock b ∈ P.blocks c → 24 * b.2 < 2 ^ 56 := fun b hb ↦ (H.run.frame.2.2.1.2.2 _ (H.run.blocks _ hb).1).2.2.2.1
  obtain ⟨n9, n56⟩ := nv_lt he H.run mpt
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have c1 := cap P.slices msl
  have c2 := cap c.mv.cb (by simp [SlotPtrs.blocks, OCall.tabs])
  have c3 := cap c.mv.bb (by simp [SlotPtrs.blocks, OCall.tabs])
  have hrs := openSlots_length Q.drive
  have fw : FWs c st.data.dmem ((408, c.ps + 8#64) :: (Wpt P.point r ++ Wen c P.inP P.ptP P.slices)) := fun w hw ↦ by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fw_of Q.pos rfl
    · exact fw_of Q.point.1 (nat (by omega))
    · exact fw_of Q.point.2.1 rfl
    · exact fw_of Q.point.2.2 (nat (by omega))
    · exact fw_of Q.wordsA.ps rfl
    · exact fw_of Q.wordsA.out rfl
    · exact fw_of Q.wordsA.inCap rfl
    · exact fw_of Q.wordsA.inPtr rfl
    · exact fw_of Q.wordsA.lim rfl
    · exact fw_of Q.wordsC.cwPtr rfl
    · exact fw_of Q.wordsC.cwCap (nat (by omega))
    · exact fw_of Q.wordsC.bwPtr rfl
    · exact fw_of Q.wordsC.bwCap (nat (by omega))
    · exact fw_of Q.stepPt.cap (nat (by omega))
    · exact fw_of Q.stepPt.ptr rfl
    · exact fw_of Q.stepPt.len (nat (by omega))
    · exact fw_of Q.slCap (nat (by omega))
  have es : EsF st.data.dmem P.slices.1 (64 * 2 ^ (6 - r)) fun i ↦ a.getD i 0 := by
    have h := esF_of Q.slices
    rw [show 2 ^ (6 - r) = 2 ^ (5 - r + 1) by rw [e5, e6], T.slices_eq, Array.length_toList, T.sa] at h
    rw [show 2 ^ (6 - r) = 2 ^ (5 - r + 1) by rw [e5, e6]]
    exact h.congr fun i _ ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have ew : EsF st.data.dmem P.weights.1 (64 * 2 ^ (6 - r)) fun i ↦ b.getD i 0 := by
    have h := esF_of Q.weights
    rw [show 2 ^ (6 - r) = 2 ^ (5 - r + 1) by rw [e5, e6], T.weights_eq, Array.length_toList, T.sb] at h
    rw [show 2 ^ (6 - r) = 2 ^ (5 - r + 1) by rw [e5, e6]]
    exact h.congr fun i _ ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hlen := slots_sent Q.drive
  have hpf := he.facts.proof
  have hnv : c.input.P + 4 = c.nv := rfl
  have hnx := slot_next Q.drive
  dsimp only at hnx
  -- The sums, the sends, the draw.
  refine bindR (slot_send hp he hadd hSa hdup H hr ⟨msl, mwt, cs, cw, es, ew⟩ (fw.pick [4] rfl) Q.rax Q.rcx Q.r12 Q.r13 Q.r14 (slots_ground Q.drive) (by omega) (slot_sums T)) fun s1 ⟨pv1, σ1, D⟩ _ ↦ ?_
  generalize hch : (sampled (observed (observed sp ((openRound x.st).headD 0)) ((openRound x.st).getD 2 0))).1 = ch at D hnx
  -- The point.
  let keep := vecBlock P.slices :: vecBlock P.weights :: (P.inP, 98304) :: (P.ptP, 24 * c.nv) :: c.tabs
  have pm : (ptBlock P.point ++ keep).Perm (P.blocks c) := by
    show (ptBlock P.point ++ (vecBlock P.slices :: vecBlock P.weights :: (P.inP, 98304) :: (P.ptP, 24 * c.nv) :: c.tabs)).Perm ((P.inP, 98304) :: (P.ptP, 24 * c.nv) :: vecBlock P.slices :: vecBlock P.weights :: (ptBlock P.point ++ c.tabs))
    generalize ptBlock P.point = pt
    generalize c.tabs = tb
    generalize vecBlock P.slices = u1
    generalize vecBlock P.weights = u2
    generalize (P.inP, 98304) = u3
    generalize (P.ptP, 24 * c.nv) = u4
    refine (List.perm_append_comm (l₁ := pt) (l₂ := [u1, u2, u3, u4] ++ tb)).trans ?_
    rw [List.append_assoc]
    refine (List.Perm.append (l₂ := [u3, u4, u1, u2]) ?_ List.perm_append_comm)
    exact (List.perm_append_comm (l₁ := [u1, u2]) (l₂ := [u3, u4]))
  have mk : ∀ {b}, b ∈ keep → b ∈ P.blocks c := fun h ↦ pm.subset (List.mem_append_right _ h)
  have fw1 := D.stay.fws fw
  have hpt1 : EsF s1.data.dmem P.point.1 r fun i ↦ x.rs.getD i 0 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0]; exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
    have h := esF_of Q.pointAt
    rw [hrs.2] at h
    exact h.same D.stay.bl (m := 24 * P.point.2) (by unfold SlotPtrs.blocks; rw [ite_eq_right (by omega)]; simp [vecBlock]) (by omega)
  have fp0 : FWs c s1.data.dmem [(24, P.slices.1)] := D.ws.pick [0] rfl
  have fp1 : FWs c s1.data.dmem ((24, P.slices.1) :: Wpt P.point r) := fp0.append (fw1.pick [1, 2, 3] rfl)
  refine bindR (slot_push (np := P.point) (rs := x.rs) (sl := P.slices.1) (keep := keep) hp he hg hSg D.at_ pm hrs.2 hr hpr hp59 Q.pointOk.2 fp1 D.ch hpt1) fun s2 ⟨np, σ2, R⟩ _ ↦ ?_
  have hxl : (x.rs ++ [ch]).length = r + 1 := by rw [List.length_append, hrs.2]; rfl
  have E1 := R.point
  have E2 := R.ws
  have E3 := R.cap
  rw [hxl] at E1 E2 E3
  -- The folds.
  have ks : vecBlock P.slices ∈ keep := List.mem_cons_self ..
  have kw : vecBlock P.weights ∈ keep := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have Y2 := ((D.stay.mono (fun _ h ↦ mk h) (fun _ h ↦ h)).cover (dr' := (192, 216) :: (104, 128) :: slDs)).trans R.stay.cover
  let keep2 := (P.inP, 98304) :: (P.ptP, 24 * c.nv) :: vecBlock np :: c.tabs
  have pm2 : (vecBlock P.slices :: vecBlock P.weights :: keep2).Perm (vecBlock np :: keep) := by
    refine (List.Perm.cons _ (List.Perm.cons _ ?_)).trans (List.perm_middle (l₁ := [vecBlock P.slices, vecBlock P.weights]))
    exact List.perm_middle (l₁ := [(P.inP, 98304), (P.ptP, 24 * c.nv)])
  have E4 := R.at_.perm pm2
  have hsv := R.saved
  have fq0 : FWs c s1.data.dmem [(128, BitVec.ofNat 64 P.slices.2), (624, BitVec.ofNat 64 (64 * 2 ^ (6 - r)))] := FWs.cons (fw1.get 16 rfl) (D.ws.pick [1] rfl)
  have fq : FWs c s2.data.dmem [(128, BitVec.ofNat 64 P.slices.2), (624, BitVec.ofNat 64 a.size)] := by rw [sa]; exact R.stay.fws fq0
  refine bindR (slot_folds (a := a) (b := b) (ch := ch) (keep := keep2) (sl := P.slices) (wt := P.weights) hp L he hf hSf h8 E4 (sb.trans sa.symm) (by rw [sa, e6]; omega) (by rw [sa]; exact cs) (by rw [sa]; exact cw)
    (by rw [sa]; exact es.same Y2.bl ks (Nat.mul_le_mul_left _ cs)) (by rw [sa]; exact ew.same Y2.bl kw (Nat.mul_le_mul_left _ cw))
    fq (R.stay.eAt D.ch) R.ch R.r14 ((hsv .r12 (by simp [slK5])).trans D.r12) ((hsv .rbp (by simp [slK5])).trans D.rbp) R.rdi R.rsi (by rw [sa]; exact R.rdx.trans D.r15) R.rcx)
    fun s3 ⟨sl, wt, σ3, F⟩ _ ↦ ?_
  have hn : 64 * (a.size / 128) = 64 * 2 ^ (5 - r) := by rw [sa, e6]; omega
  rw [hn] at F
  have H3 := F.at_
  have mnp : vecBlock np ∈ keep2 := by simp [keep2]
  have hnp : np.2 < 2 ^ 59 := by
    have := (H3.run.frame.2.2.1.2.2 _ (H3.run.blocks (vecBlock np) (by simp [keep2])).1).2.2.2.1
    have : 24 * np.2 < 2 ^ 56 := this
    omega
  have hc1 : 24 * sl.2 < 2 ^ 56 := (H3.run.frame.2.2.1.2.2 _ (H3.run.blocks (vecBlock sl) (by simp)).1).2.2.2.1
  have f3 := F.stay.fws E2
  -- The end of the round.
  refine H3.go hp he [] [] (vals [BitVec.ofNat 64 wt.2, wt.1, BitVec.ofNat 64 (64 * 2 ^ (5 - r)), BitVec.ofNat 64 np.2, np.1, BitVec.ofNat 64 (r + 1)]) 0 (known := [(.r13, .lit (64 * 2 ^ (5 - r)))]) (walkOk.ex (List.all_eq_true.mp okslR r (List.mem_range.mpr hr))) trivial trivial
    (fun _ _ _ _ h ↦ by cases h) ⟨F.r13, trivial⟩ ⟨F.ws.get 1 rfl, F.ws.get 2 rfl, F.ws.get 3 rfl, f3.get 0 rfl, f3.get 1 rfl, f3.get 2 rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s4 W _ ↦ .done _ (.inl ?_), trivial⟩
  have H4 := W.at he H3 (ours0 rfl) (j := if r = 5 then 3058 else 2748) (.inl rfl) rfl
  have Y4 := W.stay he H3.run
  let P' : SlotPtrs := ⟨P.inP, P.ptP, sl, wt, np⟩
  have bl' : P'.blocks c = (P.inP, 98304) :: (P.ptP, 24 * c.nv) :: vecBlock sl :: vecBlock wt :: vecBlock np :: c.tabs := by
    unfold SlotPtrs.blocks
    rw [ite_eq_right (show ¬np.2 = 0 by omega)]
    rfl
  have pm3 : (P'.blocks c).Perm (vecBlock wt :: vecBlock sl :: keep2) := by
    rw [bl']
    refine (List.perm_append_comm (l₁ := [(P.inP, 98304), (P.ptP, 24 * c.nv)]) (l₂ := [vecBlock sl, vecBlock wt])).append_right (vecBlock np :: c.tabs) |>.trans ?_
    exact List.Perm.swap ..
  have H5 := H4.perm pm3
  have Y24 : Stay c keep2 (slDv ++ [(0, 16)]) s2.data.dmem s4.data.dmem := (F.stay.mono (fun _ h ↦ h) (fun _ h ↦ List.mem_append_left _ h)).trans ((Y4.mono (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (fun _ h ↦ h)).cover)
  have g1 : FWs c s1.data.dmem ((408, c.ps + 8#64) :: (Wen c P.inP P.ptP P.slices).take 12) := fw1.pick [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] rfl
  have g2 : FWs c s3.data.dmem [(128, BitVec.ofNat 64 sl.2)] := F.ws.pick [0] rfl
  have f4 := Y4.fws f3
  have fe := (Y24.fws (R.stay.fws g1)).append ((Y4.fws g2).append f4)
  have T' := T.fold ch
  have nw : ∀ {p : BitVec 64} {C n : Nat}, (p, 24 * C) ∈ vecBlock wt :: vecBlock sl :: keep2 → n ≤ C → NoWrap p (24 * n) := fun {p C n} hb hn ↦ by
    have h : NoWrap p (24 * C) := (H4.run.block_reg he hb).2.2.1
    unfold NoWrap at h ⊢
    omega
  have gd : ∀ (t : Array E) (i : Nat), t.getD i 0 = t.toList.getD i 0 := fun t i ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have sl4 : EsAt s4.data.dmem sl.1 (foldSlots a ch).toList := esAt_of (n := 64 * 2 ^ (5 - r)) (by rw [Array.length_toList, T'.sa]) (nw (C := sl.2) (by simp [vecBlock]) F.caps.1) ((F.slices.same Y4.bl (m := 24 * sl.2) (by simp [vecBlock]) (Nat.mul_le_mul_left _ F.caps.1)).congr fun i _ ↦ gd _ i)
  have wt4 : EsAt s4.data.dmem wt.1 (foldSlots b ch).toList := esAt_of (n := 64 * 2 ^ (5 - r)) (by rw [Array.length_toList, T'.sb]) (nw (C := wt.2) (by simp [vecBlock]) F.caps.2) ((F.weights.same Y4.bl (m := 24 * wt.2) (by simp [vecBlock]) (Nat.mul_le_mul_left _ F.caps.2)).congr fun i _ ↦ gd _ i)
  have pt4 : EsAt s4.data.dmem np.1 (x.rs ++ [ch]) := esAt_of (n := r + 1) hxl (nw (C := np.2) (by simp [vecBlock, keep2]) E3) (E1.same Y24.bl (m := 24 * np.2) (by simp [vecBlock, keep2]) (Nat.mul_le_mul_left _ E3))
  have sp4 : EsF s4.data.dmem P.ptP c.nv fun i ↦ x.steps.rs.getD i 0 := by
    have h := esF_of Q.stepPt.vals
    rw [hrs.1, hnv] at h
    exact (h.same Y2.bl (m := 24 * c.nv) (by simp [keep]) (Nat.le_refl _)).same Y24.bl (m := 24 * c.nv) (by simp [keep2]) (Nat.le_refl _)
  have FWof : ∀ {o v : Nat} {y : BitVec 64}, WordAt s4.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 y.toNat → y.toNat = v → FW c s4.data o v := fun h hy ↦ by rw [← hy]; unfold FW; rw [of_eq]; exact h
  have wA : WordsA c P'.inP s4.data := ⟨FWof (fe.get 1 rfl) rfl, FWof (fe.get 2 rfl) rfl, FWof (fe.get 3 rfl) rfl, FWof (fe.get 4 rfl) rfl, FWof (fe.get 5 rfl) rfl⟩
  have wC : WordsC c s4.data := ⟨FWof (fe.get 6 rfl) rfl, FWof (fe.get 7 rfl) (nat (by omega)), FWof (fe.get 8 rfl) rfl, FWof (fe.get 9 rfl) (nat (by omega))⟩
  have sP : StepPt c P'.ptP x.steps.rs s4.data := ⟨FWof (fe.get 10 rfl) (nat (by omega)), FWof (fe.get 11 rfl) rfl, FWof (fe.get 12 rfl) (nat (by omega)), esAt_of (n := c.nv) (hrs.1.trans hnv) (nw (p := P.ptP) (C := c.nv) (by simp [keep2]) (Nat.le_refl _)) sp4⟩
  have slC : FW c s4.data 112 P'.slices.2 := FWof (fe.get 13 rfl) (nat (by show sl.2 < _; omega))
  have r14 : reg s4.data .r14 = sl.1 := W.sam F.r14 (by simp [toSlR])
  have rcx : reg s4.data .rcx = BitVec.ofNat 64 wt.2 := W.reg (v := .var 0) (by simp [toSlR]) rfl
  have rax : reg s4.data .rax = wt.1 := W.reg (v := .var 1) (by simp [toSlR]) rfl
  have r13 : reg s4.data .r13 = BitVec.ofNat 64 (64 * 2 ^ (5 - r)) := W.reg (v := .lit (64 * 2 ^ (5 - r))) (by simp [toSlR]) rfl
  refine ⟨P', ⟨x.steps, x.rs ++ [ch], openFold x.st ch⟩, (sampled (observed (observed sp ((openRound x.st).headD 0)) ((openRound x.st).getD 2 0))).2, pf ++ ((openRound x.st).headD 0).toBytes ++ ((openRound x.st).getD 2 0).toBytes, pv1, σ3, ?_⟩
  by_cases h5 : r = 5
  · subst h5
    refine .inr ⟨rfl, { body := H5.body, rax := rax, rcx := rcx, rbx := W.reg (v := .var 3) (by simp [toSlR]) rfl, rbp := W.reg (v := .var 5) (by simp [toSlR]) rfl, r12 := W.reg (v := .var 4) (by simp [toSlR]) rfl, r13 := r13, r14 := r14, wordsA := wA, wordsC := wC
                        stepPt := sP, slCap := slC, pointCap := ⟨E3, hnp⟩, slAl := F.al, slLen := F.caps.1, slices := by rw [T'.last]; exact sl4, pointAt := pt4, drive := hnx }, H5.pc⟩
  · have e6' : 2 ^ (6 - (r + 1)) = 2 ^ (5 - r) := by rw [show 6 - (r + 1) = 5 - r by omega]
    have H6 : s4.pc = Host.addrOf (k + 2748) := by have := H5.pc; rwa [ite_eq_right h5] at this
    refine .inl ⟨{ lt := by omega, body := H5.body, rax := rax, rcx := rcx, r12 := (W.reg (v := .var 2) (by simp [toSlR, h5]) rfl).trans (by rw [e6']; rfl), r13 := by rw [e6']; exact r13, r14 := r14, wordsA := wA, wordsC := wC, stepPt := sP, pos := FWof (fe.get 0 rfl) rfl, slCap := slC
                   point := ⟨FWof (fe.get 14 rfl) (nat (by show np.2 < _; omega)), FWof (fe.get 15 rfl) rfl, FWof (fe.get 16 rfl) (nat (by omega))⟩, pointOk := ⟨(H3.run.frame.2.2.1.2.2 _ (H3.run.blocks (vecBlock np) (by simp [keep2])).1).2.2.1, R.al⟩, pointCap := ⟨E3, hnp⟩, caps := by rw [e6']; exact F.caps
                   slices := by rw [e6', T'.slices_eq]; exact sl4, weights := by rw [e6', T'.weights_eq]; exact wt4, pointAt := pt4, drive := hnx }, H6⟩

/-- **The start of a later round over the slot**, `m` rounds on. -/
theorem slots_upTo (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hdup : DuplexSpec) (hg : GrowOneAbortFor f192GrowOneSym 24 8 c.rt Sg) (hSg : Fits c Sg)
    (hf : ∀ σ T cp tab ch, FoldSpec c.rt Sf σ T cp tab ch) (hSf : Fits c (Sf + 400)) (h8 : 8 ≤ Sf) : ∀ (m : Nat) {r : Nat} {P : SlotPtrs} {x : SlotState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}, r + m < 6 →
      SlotCut c r lines P x sp pf pv σ st.data → st.pc = Host.addrOf (k + 2748) →
      Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ P x sp pf pv σ, SlotCut c (r + m) lines P x sp pf pv σ st'.data ∧ st'.pc = Host.addrOf (k + 2748)) st := by
  intro m
  induction m with
  | zero => exact fun _ Q hpc ↦ .done _ (.inl ⟨_, _, _, _, _, _, Q, hpc⟩)
  | succ m ih =>
    intro r P x sp pf pv σ st h Q hpc
    refine bindR (slotCut_round hp L he hadd hSa hdup hg hSg hf hSf h8 Q hpc) fun s1 ⟨P, x, sp, pf, pv, σ, h'⟩ _ ↦ ?_
    rcases h' with ⟨Q', h'⟩ | ⟨h5, -⟩
    · have h := ih (r := r + 1) (by omega) Q' h'
      rwa [show r + 1 + m = r + (m + 1) by omega] at h
    · omega

/-- **All rounds over the slot**, from the round `r` on. -/
theorem slots_run (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hdup : DuplexSpec) (hg : GrowOneAbortFor f192GrowOneSym 24 8 c.rt Sg) (hSg : Fits c Sg)
    (hf : ∀ σ T cp tab ch, FoldSpec c.rt Sf σ T cp tab ch) (hSf : Fits c (Sf + 400)) (h8 : 8 ≤ Sf) : ∀ (m : Nat) {r : Nat} {P : SlotPtrs} {x : SlotState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}, m + r = 5 →
      SlotCut c r lines P x sp pf pv σ st.data → st.pc = Host.addrOf (k + 2748) →
      Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ P x sp pf pv σ, SlotsCut c lines P x sp pf pv σ st'.data ∧ st'.pc = Host.addrOf (k + 3058)) st := by
  intro m
  induction m with
  | zero =>
    intro r P x sp pf pv σ st h Q hpc
    refine bindR (slotCut_round hp L he hadd hSa hdup hg hSg hf hSf h8 Q hpc) fun s1 ⟨P, x, sp, pf, pv, σ, h'⟩ _ ↦ ?_
    rcases h' with ⟨Q', -⟩ | ⟨-, Q', h'⟩
    · have := Q'.lt; omega
    · exact .done _ (.inl ⟨P, x, sp, pf, pv, σ, Q', h'⟩)
  | succ m ih =>
    intro r P x sp pf pv σ st h Q hpc
    refine bindR (slotCut_round hp L he hadd hSa hdup hg hSg hf hSf h8 Q hpc) fun s1 ⟨P, x, sp, pf, pv, σ, h'⟩ _ ↦ ?_
    rcases h' with ⟨Q', h'⟩ | ⟨h5, -⟩
    · exact ih (by omega) Q' h'
    · omega

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slots_run
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slotCut_round
