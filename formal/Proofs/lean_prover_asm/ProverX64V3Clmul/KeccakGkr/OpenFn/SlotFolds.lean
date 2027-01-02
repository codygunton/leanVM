module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotPush
import ProverAsm.Heavy

/-!
# `open`: the two tables of a round over the slot are folded (x86-64)

`slot_folds`: from `3023` to `3048`: the slices and the weights are folded into new blocks and the old ones are freed, or a fold ends at a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr (foldSlots)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.Prove (vecBlock)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldSpec)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the folds write. -/
abbrev slDv : List (Nat × Nat) := [(0, 16), (128, 136), (272, 312), (512, 536)]

/-- **The tables are folded** (directive `3048`), of `n` entries now, in the blocks `sl`, `wt`; `keep` are the other blocks. -/
structure SlFolded [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (keep : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (sl wt : BitVec 64 × Nat) (a b : Array E) (n : Nat) (s st : MachineState) : Prop where
  at_ : AtL k c lines (vecBlock wt :: vecBlock sl :: keep) sp pf pv σ 3048 st
  stay : Stay c keep slDv s.data.dmem st.data.dmem
  ws : FWs c st.data.dmem [(128, BitVec.ofNat 64 sl.2), (512, BitVec.ofNat 64 wt.2), (520, wt.1), (528, BitVec.ofNat 64 n)]
  caps : n ≤ sl.2 ∧ n ≤ wt.2
  slices : EsF st.data.dmem sl.1 n fun i ↦ a.getD i 0
  weights : EsF st.data.dmem wt.1 n fun i ↦ b.getD i 0
  al : sl.1.toNat % 8 = 0
  r13 : reg st.data .r13 = BitVec.ofNat 64 n
  r14 : reg st.data .r14 = sl.1

end

public section

section
variable [Host] {k S Sf : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {keep : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState} {sl wt : BitVec 64 × Nat} {a b : Array E} {ch : E}

/-- **The two folds.** -/
theorem slot_folds (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) (hf : ∀ σ T cp tab ch, FoldSpec c.rt Sf σ T cp tab ch) (hS : Fits c (Sf + 400)) (h8 : 8 ≤ Sf) (H : AtL k c lines (vecBlock sl :: vecBlock wt :: keep) sp pf pv σ 3023 st) (hab : b.size = a.size)
    (h128 : 128 ≤ a.size) (cs : a.size ≤ sl.2) (cw : a.size ≤ wt.2) (ha : EsF st.data.dmem sl.1 a.size fun i ↦ a.getD i 0) (hb : EsF st.data.dmem wt.1 a.size fun i ↦ b.getD i 0) (fw : FWs c st.data.dmem [(128, BitVec.ofNat 64 sl.2), (624, BitVec.ofNat 64 a.size)])
    (c1 : EAt st.data.dmem (c.l + BitVec.ofNat 64 192) ch) (c2 : EAt st.data.dmem (c.l + BitVec.ofNat 64 288) ch) (r14 : reg st.data .r14 = sl.1) (r12 : reg st.data .r12 = wt.1) (rbp : reg st.data .rbp = BitVec.ofNat 64 wt.2) (rdi : reg st.data .rdi = c.l + BitVec.ofNat 64 512)
    (rsi : reg st.data .rsi = sl.1) (rdx : reg st.data .rdx = BitVec.ofNat 64 a.size) (rcx : reg st.data .rcx = c.l + BitVec.ofNat 64 288) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ sl' wt' σ', SlFolded k c lines keep sp pf pv σ' sl' wt' (foldSlots a ch) (foldSlots b ch) (64 * (a.size / 128)) st st') st := by
  -- The slices.
  refine H.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3024)).toBitVec (known := []) (walkOk.ex okslL) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := KeccakGkr.SlotSumcheckClosure0.entryLabel) (j := 3024) rfl rfl
  have Y1 := W1.stay he H.run
  refine H1.fold hf hS h8 he W1.reach slot_calls.2.2.2.1 (b := vecBlock sl) (by simp) (tab := a) (ch := ch) (W1.sam rdi (by simp [toSlL, OpenFn.same])) (W1.sam rsi (by simp [toSlL, OpenFn.same])) (W1.sam rdx (by simp [toSlL, OpenFn.same])) (W1.sam rcx (by simp [toSlL, OpenFn.same])) h128
    (Nat.mul_le_mul_left _ cs) (ha.same Y1.bl (m := 24 * sl.2) (by simp [vecBlock]) (Nat.mul_le_mul_left _ cs)) (Y1.eAt c2) fun s2 σ2 p1 C1 H2 K2 f2 h2 e2 al2 B2 hre2 ↦ ?_
  have Y2 : Stay c (vecBlock sl :: vecBlock wt :: keep) [(0, 16), (512, 536)] s1.data.dmem s2.data.dmem := ⟨fun j hj ho ↦ K2.lst.frame j hj ho, B2⟩
  have Y12 := (Y1.cover (dr' := [(0, 16), (512, 536)])).trans Y2
  have r14₂ : reg s2.data .r14 = sl.1 := (K2.regs .r14 rfl).trans (W1.sam r14 (by simp [toSlL, OpenFn.same]))
  have r12₂ : reg s2.data .r12 = wt.1 := (K2.regs .r12 rfl).trans (W1.sam r12 (by simp [toSlL, OpenFn.same]))
  have rbp₂ : reg s2.data .rbp = BitVec.ofNat 64 wt.2 := (K2.regs .rbp rfl).trans (W1.sam rbp (by simp [toSlL, OpenFn.same]))
  have g0 := H2.got he (f := "free") (by decide)
  refine H2.go hp he [(gotAddr "free", 8)] [1] (vals [BitVec.ofNat 64 sl.2]) (Host.addrOf (k + 3028)).toBitVec (known := []) (walkOk.ex okslM) ⟨rfl, trivial⟩ ⟨g0.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g0.2, (Y12.fws fw).get 0 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩
    ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_var, env_var, ev_lit]
    intro h
    exact cap_ne H.run (b := sl) (by simp) (by simpa [CmpOp.apply, low, vals] using h)
  have H3 := W3.call he H2 (ours0 rfl) (l := "free") (j := 3028) rfl rfl
  have Y3 := W3.stay he H2.run
  have E4 : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k c lines ([(p1, 24 * C1)] ++ vecBlock wt :: keep) sp pf pv σ' 3028 st' ∧ Kp c σ2 [(0, 16)] (InRange (vecBlock sl).1 (vecBlock sl).2) (fun _ ↦ False) σ' s3 st' ∧ BlSame ([(p1, 24 * C1)] ++ vecBlock wt :: keep) s3.data.dmem st'.data.dmem) s3 :=
    H3.freeMid (l1 := [(p1, 24 * C1)]) (b := vecBlock sl) (l2 := vecBlock wt :: keep) L he (.refl _) (W3.reg (v := .reg .r14) (by simp [toSlM]) r14₂) fun s4 σ4 h1 h2 h3 ↦ .done _ ⟨σ4, h1, h2, h3⟩
  refine (eventually_reaches E4).bind fun s4 ⟨⟨σ4, H4, K4, B4⟩, h4⟩ ↦ ?_
  have Y4 : Stay c ((p1, 24 * C1) :: vecBlock wt :: keep) [(0, 16)] s3.data.dmem s4.data.dmem := ⟨fun j hj ho ↦ K4.lst.frame j hj ho, B4⟩
  have Y34 : Stay c ((p1, 24 * C1) :: vecBlock wt :: keep) [(0, 16)] s2.data.dmem s4.data.dmem := (Y3.mono (fun _ h ↦ (List.mem_cons.mp h).elim (fun h ↦ h ▸ List.mem_cons_self ..) fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (fun _ h ↦ h)).trans Y4
  have Y14 : Stay c (vecBlock wt :: keep) [(0, 16), (512, 536)] st.data.dmem s4.data.dmem := (Y12.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h)).trans ((Y34.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h)).cover)
  have sv4 : ∀ {r : Reg64} {x : BitVec 64}, calleeSaved r = true → (r, Sym.reg r) ∈ toSlM.regs → reg s2.data r = x → reg s4.data r = x := fun hr hm hx ↦ (K4.regs _ hr).trans (W3.sam hx hm)
  -- The weights.
  have f4 := Y34.fws f2
  have fc := fws_of_eAt (Y14.eAt c1)
  refine H4.goW hp he [] (vals [BitVec.ofNat 64 C1, p1, BitVec.ofNat 64 (64 * (a.size / 128)), BitVec.ofNat 64 a.size, (lE ch).c0, (lE ch).c1, (lE ch).c2]) (known := []) (walkOk.ex okslP) trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial
    ⟨f4.get 0 rfl, f4.get 1 rfl, f4.get 2 rfl, (Y14.fws fw).get 1 rfl, fc.get 0 rfl, fc.get 1 rfl, fc.get 2 rfl, trivial⟩ trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s5 H5 W5 ↦ ?_, trivial⟩
  have Y5 := W5.stay he H4.run
  have f5 := W5.fws [(128, .var 0, BitVec.ofNat 64 C1), (288, .var 4, (lE ch).c0), (296, .var 5, (lE ch).c1), (304, .var 6, (lE ch).c2)] (by simp [toSlP]) ⟨rfl, rfl, rfl, rfl, trivial⟩
  refine H5.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3044)).toBitVec (known := []) (walkOk.ex okslL2) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s6 W6 _ ↦ ?_, trivial⟩
  have H6 := W6.call he H5 (ours0 rfl) (l := KeccakGkr.SlotSumcheckClosure0.entryLabel) (j := 3044) rfl rfl
  have Y6 := W6.stay he H5.run
  have Y56 := Y5.trans (Y6.cover (dr' := (0, 16) :: toSlP.fr))
  have h06 : Reaches st s6 := hre2.trans (W3.reach.trans (h4.trans (W5.reach.trans W6.reach)))
  have r5 : ∀ {r : Reg64} {v : Sym} {x : BitVec 64}, (r, v) ∈ toSlP.regs → (r, Sym.reg r) ∈ (toSlL 3044 [.r14, .r13, .r12, .rbp]).regs → v.eval (VEnv s4.data c.dc [] [] (vals [BitVec.ofNat 64 C1, p1, BitVec.ofNat 64 (64 * (a.size / 128)), BitVec.ofNat 64 a.size, (lE ch).c0, (lE ch).c1, (lE ch).c2])) = x → reg s6.data r = x :=
    fun h1 h2 hx ↦ W6.sam (W5.reg h1 hx) h2
  refine H6.fold hf hS h8 he h06 slot_calls.2.2.2.2 (b := vecBlock wt) (by simp) (tab := b) (ch := ch) (r5 (v := .ptr 0 512) (by simp [toSlP]) (by simp [toSlL, OpenFn.same]) (ev_vptr 512)) (r5 (v := .reg .r12) (by simp [toSlP]) (by simp [toSlL, OpenFn.same]) (sv4 rfl (by simp [toSlM, OpenFn.same]) r12₂))
    (r5 (v := .var 3) (by simp [toSlP]) (by simp [toSlL, OpenFn.same]) (by rw [hab]; rfl)) (r5 (v := .ptr 0 288) (by simp [toSlP]) (by simp [toSlL, OpenFn.same]) (ev_vptr 288)) (by rw [hab]; exact h128) (by rw [hab]; exact Nat.mul_le_mul_left _ cw)
    (by rw [hab]; exact (hb.same Y14.bl (m := 24 * wt.2) (by simp [vecBlock]) (Nat.mul_le_mul_left _ cw)).same Y56.bl (m := 24 * wt.2) (by simp [vecBlock]) (Nat.mul_le_mul_left _ cw)) (Y6.eAt (eAt_of_fws (f5.pick [1, 2, 3] rfl))) fun s7 σ7 p2 C2 H7 K7 f7 h7 e7 al7 B7 hre7 ↦ ?_
  have Y7 : Stay c ((p1, 24 * C1) :: vecBlock wt :: keep) [(0, 16), (512, 536)] s6.data.dmem s7.data.dmem := ⟨fun j hj ho ↦ K7.lst.frame j hj ho, B7⟩
  have r7 : ∀ {r : Reg64} {v : Sym} {x : BitVec 64}, calleeSaved r = true → (r, v) ∈ toSlP.regs → (r, Sym.reg r) ∈ (toSlL 3044 [.r14, .r13, .r12, .rbp]).regs → v.eval (VEnv s4.data c.dc [] [] (vals [BitVec.ofNat 64 C1, p1, BitVec.ofNat 64 (64 * (a.size / 128)), BitVec.ofNat 64 a.size, (lE ch).c0, (lE ch).c1, (lE ch).c2])) = x → reg s7.data r = x :=
    fun hr h1 h2 hx ↦ (K7.regs _ hr).trans (r5 h1 h2 hx)
  have r12₇ : reg s7.data .r12 = wt.1 := r7 (v := .reg .r12) rfl (by simp [toSlP, OpenFn.same]) (by simp [toSlL, OpenFn.same]) (sv4 rfl (by simp [toSlM, OpenFn.same]) r12₂)
  have g1 := H7.got he (f := "free") (by decide)
  refine H7.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 3048)).toBitVec (known := []) (walkOk.ex okslQ) ⟨rfl, trivial⟩ ⟨g1.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g1.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩
    (zeroR_ne (by rw [r7 (r := .rbp) (v := .reg .rbp) rfl (by simp [toSlP, OpenFn.same]) (by simp [toSlL, OpenFn.same]) (sv4 rfl (by simp [toSlM, OpenFn.same]) rbp₂)]; exact cap_ne H.run (by simp))) ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s8 W8 _ ↦ ?_, trivial⟩
  have H8 := W8.call he H7 (ours0 rfl) (l := "free") (j := 3048) rfl rfl
  have Y8 := W8.stay he H7.run
  refine H8.freeMid (l1 := [(p2, 24 * C2), (p1, 24 * C1)]) (b := vecBlock wt) (l2 := keep) L he (.refl _) (W8.reg (v := .reg .r12) (by simp [toSlQ]) r12₇) fun s9 σ9 H9 K9 B9 ↦ ?_
  have Y9 : Stay c ((p2, 24 * C2) :: (p1, 24 * C1) :: keep) [(0, 16)] s8.data.dmem s9.data.dmem := ⟨fun j hj ho ↦ K9.lst.frame j hj ho, B9⟩
  have Y89 : Stay c ((p2, 24 * C2) :: (p1, 24 * C1) :: keep) [(0, 16)] s7.data.dmem s9.data.dmem := (Y8.mono (fun _ h ↦ by simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢; tauto) (fun _ h ↦ h)).trans Y9
  have Y69 : Stay c ((p1, 24 * C1) :: keep) [(0, 16), (512, 536)] s6.data.dmem s9.data.dmem := (Y7.mono (fun _ h ↦ by simp only [List.mem_cons] at h ⊢; tauto) (fun _ h ↦ h)).trans ((Y89.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h)).cover)
  have Y49 : Stay c ((p1, 24 * C1) :: keep) slDv s4.data.dmem s9.data.dmem := ((Y56.mono (fun _ h ↦ by simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h ⊢; tauto) (fun _ h ↦ h)).cover).trans Y69.cover
  have w128 : FWs c s5.data.dmem [(128, BitVec.ofNat 64 C1)] := f5.pick [0] rfl
  rw [hab] at h7 e7 f7
  refine .done _ (.inl ⟨(p1, C1), (p2, C2), σ9, H9, ((Y14.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h)).cover).trans (Y49.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h)), (Y69.fws (Y6.fws w128)).append (Y89.fws f7), ⟨h2, h7⟩, ?_, ?_, al2, ?_, ?_⟩)
  · exact ((e2.same Y34.bl (m := 24 * C1) (by simp) (Nat.mul_le_mul_left _ h2)).same Y49.bl (m := 24 * C1) (by simp) (Nat.mul_le_mul_left _ h2))
  · exact e7.same Y89.bl (m := 24 * C2) (by simp) (Nat.mul_le_mul_left _ h7)
  · exact (K9.regs .r13 rfl).trans (W8.sam (r7 (v := .var 2) rfl (by simp [toSlP]) (by simp [toSlL, OpenFn.same]) rfl) (by simp [toSlQ, OpenFn.same]))
  · exact (K9.regs .r14 rfl).trans (W8.sam (r7 (v := .var 1) rfl (by simp [toSlP]) (by simp [toSlL, OpenFn.same]) rfl) (by simp [toSlQ, OpenFn.same]))

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot_folds
