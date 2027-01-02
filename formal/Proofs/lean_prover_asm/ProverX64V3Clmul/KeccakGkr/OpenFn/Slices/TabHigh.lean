module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.TabFold
import ProverAsm.Heavy

/-!
# `open`, the slices: the table of the point's other coordinates (x86-64)

`FoldAt.highEq`, `HighAt.move`: directives `1949` to `1968`. The `BitFold` and the new table's `Vec` are moved, and the low table is freed. `StepsCut.tables`: the whole stretch from `StepsCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.BitFold (newLabel newStack)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **After the second `eq_table`** (directive 1955): the high table is at `hiP`, its `Vec` in the frame. -/
structure HighAt (c : OCall) (inP ptP : BitVec 64) (x : StepState) (loP nbP tbP hiP : BitVec 64) (m : MachineData) : Prop where
  fold : FoldAt c inP ptP x loP nbP tbP m
  vec : FW c m 440 (2 ^ (c.nv - 8)) ∧ FW c m 448 hiP.toNat ∧ FW c m 456 (2 ^ (c.nv - 8))
  tab : EsF m.dmem hiP (2 ^ (c.nv - 8)) (ProverAsm.Mle.eqWeight (x.rs.drop 8))

end

public section

section
variable [Host] {k S Sq Sf i : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {inP ptP : BitVec 64} {x : StepState}

/-- **The table of the other coordinates**. -/
theorem FoldAt.highEq (L : SliceLib c S Sq Sf) (hp : Placed openCode k) (he : OEntry c) (hrl : x.rs.length = c.nv) {loP nbP tbP : BitVec 64} (A9 : AtL k c lines ((nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP) sp pf pv σ 1949 st)
    (H : FoldAt c inP ptP x loP nbP tbP st.data) (h0 : Reaches s st)
    (cont : ∀ st' σ' lines' hiP, AtL k c lines' ((hiP, 24 * 2 ^ (c.nv - 8)) :: (nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP) sp pf pv σ' 1955 st' → HighAt c inP ptP x loP nbP tbP hiP st'.data →
      Stay c (c.baseB inP ptP) taR st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hP := he.facts.steps
  have hnv : c.nv = c.P + 4 := rfl
  have hnv59 := point_lt he
  have K9' := H.low.kept
  have mpt9 : (ptP, 24 * c.nv) ∈ (nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP := by simp [OCall.baseB]
  have hnwP : NoWrap ptP (24 * c.nv) := (A9.run.block_reg he mpt9).2.2.1
  refine A9.go hp he [] [] (vals [BitVec.ofNat 64 c.nv, ptP]) (Host.addrOf (k + 1955)).toBitVec (known := []) (dead := []) (walkOk.ex oktaG) trivial trivial ap_nil trivial ⟨K9'.point.len.atv (by omega), K9'.point.ptr.at, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩
    ⟨ours0 rfl, trivial⟩ ⟨fun s10 W10 _ ↦ ?_, trivial⟩
  have A10 := W10.call he A9 (ours0 rfl) (l := Field.MultilinearEqTable.entryLabel) (j := 1955) rfl rfl
  have Y10 : Stay c ((nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP) [(0, 16)] st.data.dmem s10.data.dmem := (stay_of he A9.run W10.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩)
  have hd : (x.rs.drop 8).length = c.nv - 8 := by rw [List.length_drop, hrl]
  have pt10 : EsF s10.data.dmem ptP c.nv fun i ↦ x.rs.getD i 0 := (hrl ▸ esF_of K9'.point.vals : EsF st.data.dmem ptP c.nv fun i ↦ x.rs.getD i 0).same Y10.bl mpt9 (Nat.le_refl _)
  have hsi10 : reg s10.data .rsi = ptP + BitVec.ofNat 64 192 := W10.regs (.rsi, .bin .add .W64 (.var 1) (.lit 192)) (by simp [toTaG])
  have inp : ∀ q, InRange (ptP + BitVec.ofNat 64 192) (24 * (c.nv - 8)) q → InRange ptP (24 * c.nv) q := fun q hq ↦ inRange_sub hq (by omega)
  refine A10.eqTable L.eq L.eqS he (h0.trans W10.reach) call1954 (xs := x.rs.drop 8) (by omega) (by rw [hd]; exact L.eqF) (o := 456) (W10.regs (.rdi, .ptr 0 456) (by simp [toTaG]) |>.trans (ev_ptrV 456)) (by decide) (by decide) hsi10
    ((W10.regs (.rdx, .bin .add .W64 (.var 0) (.lit 18446744073709551608)) (by simp [toTaG])).trans ((sub8_eval rfl (by omega) (by omega)).trans (by rw [hd])))
    (by
      have h := A10.run.block_area he A10.rsp A10.df (S := frameSize + stackFor (x.rs.drop 8).length Sq) (by rw [hd]; exact L.eqF) mpt9 (Nat.le_refl _)
      have hj : ∀ {i : Nat}, i < 24 * (x.rs.drop 8).length → 192 + i < 24 * c.nv := fun h ↦ by rw [hd] at h; omega
      refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, fun l hl i hi hin ↦ h.2.2.2.1 l hl i hi (inp _ (hd ▸ hin)), fun i hi ↦ ?_⟩
      · rw [Prove.add_add_ofNat]; exact h.1 _ (hj hi)
      · unfold NoWrap at hnwP ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega), hd]; omega
      · rw [Prove.add_add_ofNat]; exact h.2.2.1 _ (hj hi)
      · rw [Prove.add_add_ofNat]; exact h.2.2.2.2 _ (hj hi))
    (.inl (A10.run.frame_block he mpt9 (by decide) (by omega) (by decide) fun q hq ↦ inp q (hd ▸ hq)))
    (fun i hi ↦ by
      rw [hd] at hi
      have := pt10 (8 + i) (by omega)
      rw [Prove.add_add_ofNat, List.getElem_drop, show 192 + 24 * i = 24 * (8 + i) by omega]
      dsimp only at this; rwa [point_el (show 8 + i < x.rs.length by omega)] at this) fun s11 σ11 lines11 hiP A11 K11 w4 w5 w6 t11 al11 B11 r11 ↦ ?_
  rw [hd] at A11 w4 w6 t11
  have Y11 : Stay c ((nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP) [(0, 16), (456, 480)] st.data.dmem s11.data.dmem := (Y10.fit (fun _ h ↦ h) (by decide)).trans (K11.stay B11)
  have F11 : FWs c s11.data.dmem [(272, 32), (280, tbP), (288, 32), (296, 768), (304, nbP), (312, 768), (320, 32)] := K11.fw (W10.fwKeep H.obj)
  have hsb : ∀ b ∈ c.baseB inP ptP, b ∈ (nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have sm : ∀ r ∈ [Reg64.r13, .rbx, .r15], reg s11.data r = reg st.data r := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (K11.regs .r13 rfl).trans (W10.regs (.r13, .reg .r13) (by simp [toTaG, same]))
    · exact (K11.regs .rbx rfl).trans (W10.regs (.rbx, .reg .rbx) (by simp [toTaG, same]))
    · exact (K11.regs .r15 rfl).trans (W10.regs (.r15, .reg .r15) (by simp [toTaG, same]))
  have M := H.low.low_keep hrl (Y11.fit (dr' := [(0, 16), (456, 480)]) (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (by decide)) (by decide)
  refine cont s11 σ11 lines11 hiP A11 ⟨⟨⟨M.1, (sm .r13 (by simp)).trans H.low.r13, M.2.1, M.2.2.1, M.2.2.2.1, M.2.2.2.2⟩, (sm .rbx (by simp)).trans H.rbx, (sm .r15 (by simp)).trans H.r15, F11, fun e he' h hh i hi ↦ ?_⟩, ⟨fw_of w4, fw_of w5, fw_of w6⟩, t11⟩
    (Y11.fit hsb (by decide)) r11
  exact (Y11.bl (nbP, 49152) (by simp) _ (inRange_of_lt _ (show 64 * e + 32 * h + i < 49152 by omega))).trans (H.nibs e he' h hh i hi)

/-- **The `BitFold` and the high table's `Vec` move**, and the low table is freed. -/
theorem HighAt.move (L : SliceLib c S Sq Sf) (hp : Placed openCode k) (he : OEntry c) (hrl : x.rs.length = c.nv) {loP nbP tbP hiP : BitVec 64}
    (A11 : AtL k c lines ((hiP, 24 * 2 ^ (c.nv - 8)) :: (nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP) sp pf pv σ 1955 st) (H : HighAt c inP ptP x loP nbP tbP hiP st.data) (h0 : Reaches s st)
    (cont : ∀ st' σ', AtL k c lines (tabsBl c inP ptP ⟨hiP, nbP, tbP⟩) sp pf pv σ' 1968 st' → reg st'.data .r13 = 6#64 → reg st'.data .r15 = c.l + BitVec.ofNat 64 272 → StepsKept c inP ptP x st'.data → TabsKept c ⟨hiP, nbP, tbP⟩ x.rs st'.data →
      Stay c (c.baseB inP ptP) taR st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hP := he.facts.steps
  have hnv : c.nv = c.P + 4 := rfl
  have hnv59 := point_lt he
  have hN : 2 ^ (c.nv - 8) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have g := A11.got he (f := "free") (by decide)
  have F11 := H.fold.obj
  -- The `BitFold` and the high table's `Vec` move; the low table is freed.
  refine A11.goB hp he [(gotAddr "free", 8)] [1] (vals [BitVec.ofNat 64 256, 32, tbP, 32, 768, nbP, 768, 32, BitVec.ofNat 64 (2 ^ (c.nv - 8)), hiP, BitVec.ofNat 64 (2 ^ (c.nv - 8))]) (Host.addrOf (k + 1968)).toBitVec (walkOk.ex oktaH) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩
    (ap_ro (by simp)) trivial ⟨g.2, H.fold.low.vec.1.atv (by decide), F11.get 0 rfl, F11.get 1 rfl, F11.get 2 rfl, F11.get 3 rfl, F11.get 4 rfl, F11.get 5 rfl, F11.get 6 rfl, H.vec.1.atv hN, H.vec.2.1.at, H.vec.2.2.atv hN, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ ⟨frAl_ok he, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩
    ⟨ours0 rfl, trivial⟩ ⟨fun s12 W12 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_var, env_var, ev_lit]
    show CmpOp.apply .eq .W64 (BitVec.ofNat 64 256) (BitVec.ofNat 64 0) ≠ true
    decide
  have A12 := W12.call he A11 (ours0 rfl) (l := "free") (j := 1968) rfl rfl
  have Y12 : Stay c ((hiP, 24 * 2 ^ (c.nv - 8)) :: (nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP) [(0, 16), (192, 248), (416, 440)] st.data.dmem s12.data.dmem := stay_of he A11.run W12.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have f12 : ∀ {o : Nat} (v : Sym) {y : BitVec 64}, (0, o + 16, v) ∈ toTaH.words → v.eval _ = y → FW c s12.data o y.toNat := fun _ _ hm hy ↦ fw_of (W12.fw hm hy)
  have n12 : ∀ {o : Nat} (v : Sym) {y : Nat}, (0, o + 16, v) ∈ toTaH.words → v.eval _ = BitVec.ofNat 64 y → y < 2 ^ 64 → FW c s12.data o y := fun v _ hm hy hlt ↦ by have := f12 v hm hy; rwa [nat_to hlt] at this
  refine AtCall.freeAt (l1 := TabPtrs.blocks ⟨hiP, nbP, tbP⟩ c) (b := (loP, 6144)) (l2 := c.baseB inP ptP) L.lib he (h0.trans W12.reach) A12 ((W12.regs (.rdi, .reg .rbx) (by simp [toTaH])).trans H.fold.rbx) fun s13 σ13 A13 K13 Z13 r13 ↦ ?_
  have hQ : ∀ b ∈ TabPtrs.blocks ⟨hiP, nbP, tbP⟩ c ++ c.baseB inP ptP, b ∈ (hiP, 24 * 2 ^ (c.nv - 8)) :: (nbP, 49152) :: (tbP, 198912) :: (loP, 6144) :: c.baseB inP ptP := fun b hb ↦ by
    simp only [TabPtrs.blocks, List.cons_append, List.nil_append, List.mem_cons] at hb ⊢
    tauto
  have Y23 : Stay c (TabPtrs.blocks ⟨hiP, nbP, tbP⟩ c ++ c.baseB inP ptP) [(0, 16), (192, 248), (416, 440)] st.data.dmem s13.data.dmem := (Y12.fit hQ (by decide)).trans ((Z13).fit (fun _ h ↦ h) (by decide))
  have hb1 : ∀ b ∈ c.baseB inP ptP, b ∈ TabPtrs.blocks ⟨hiP, nbP, tbP⟩ c ++ c.baseB inP ptP := fun b hb ↦ List.mem_append_right _ hb
  have hz : ∀ {o v : Nat}, okF [(0, 16)] o 8 = true → FW c s12.data o v → FW c s13.data o v := fun h1 h2 ↦ Z13.fw h1 h2
  refine cont s13 σ13 A13 ((K13 .r13 rfl).trans ((W12.regs (.r13, .reg .r13) (by simp [toTaH, same])).trans H.fold.low.r13)) ((K13 .r15 rfl).trans ((W12.regs (.r15, .reg .r15) (by simp [toTaH, same])).trans H.fold.r15))
    (H.fold.low.kept.keep hrl Y23 hb1 (by decide)) ⟨Y23.fw (by decide) H.fold.low.n, Y23.fw (by decide) H.fold.low.slots, ⟨hz rfl (f12 (.var 1) (by simp [toTaH]) rfl), hz rfl (f12 (.var 2) (by simp [toTaH]) rfl), hz rfl (f12 (.var 3) (by simp [toTaH]) rfl),
      hz rfl (f12 (.var 4) (by simp [toTaH]) rfl), hz rfl (f12 (.var 5) (by simp [toTaH]) rfl), hz rfl (f12 (.var 6) (by simp [toTaH]) rfl), hz rfl (f12 (.var 7) (by simp [toTaH]) rfl)⟩,
      ⟨hz rfl (n12 (.var 8) (by simp [toTaH]) rfl hN), hz rfl (f12 (.var 9) (by simp [toTaH]) rfl), hz rfl (n12 (.var 10) (by simp [toTaH]) rfl hN)⟩, fun e he' h hh i hi ↦ ?_, ?_⟩ (Y23.fit hb1 (by decide)) r13
  · exact (Y23.bl (nbP, 49152) (by simp [TabPtrs.blocks]) _ (inRange_of_lt _ (show 64 * e + 32 * h + i < 49152 by omega))).trans (H.fold.nibs e he' h hh i hi)
  · exact (H.tab.same Y23.bl (by simp [TabPtrs.blocks]) (Nat.le_refl _)).congr fun i hi ↦ (ProverAsm.Mle.eqTable_getD _ (by rw [List.length_drop, hrl]; exact hi)).symm

/-- **From `StepsCut` to the two tables** (directives 1883 to 1968). -/
theorem StepsCut.tables (L : SliceLib c S Sq Sf) (hp : Placed openCode k) (he : OEntry c) (H : StepsCut c lines inP ptP x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 1883)) (h0 : Reaches s st)
    (cont : ∀ st' σ' lines' Q, AtL k c lines' (tabsBl c inP ptP Q) sp pf pv σ' 1968 st' → reg st'.data .r13 = 6#64 → reg st'.data .r15 = c.l + BitVec.ofNat 64 272 → StepsKept c inP ptP x st'.data → TabsKept c Q x.rs st'.data →
      Stay c (c.baseB inP ptP) taR st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hrl : x.rs.length = c.nv := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  refine H.lowTab L hp he hpc h0 fun s1 σ1 l1 loP A1 H1 Y1 r1 ↦ ?_
  refine H1.fold L hp he hrl A1 r1 fun s2 σ2 nbP tbP A2 H2 Y2 r2 ↦ ?_
  refine H2.highEq L hp he hrl A2 r2 fun s3 σ3 l3 hiP A3 H3 Y3 r3 ↦ ?_
  exact H3.move L hp he hrl A3 r3 fun s4 σ4 A4 h13 h15 K4 T4 Y4 r4 ↦ cont s4 σ4 l3 _ A4 h13 h15 K4 T4 (Y1.trans (Y2.trans (Y3.trans Y4))) r4

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.StepsCut.tables
