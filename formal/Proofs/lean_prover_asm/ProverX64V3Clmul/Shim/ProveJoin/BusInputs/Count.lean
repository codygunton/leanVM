import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Names
import ProverAsm.Heavy

/-!
# A table of the loop: the count side

`Loop.count`: from 4033 the code counts the names that begin with `cnt` and writes as many sources to the third list, which grows where it is full; at 4200 the table is to be dropped.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

theorem lim_count : ∀ t < 6, BusTables.limOk (16 * (aC t + nC t)) (eCount t) = true ∧ ((eCount t).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- The count side's pairs, where the list has room. -/
theorem Loop.countA (hpl : Placed peCode k) (ht : t < 6) {nP nQ : Nat} (h : Lp 2936 σ' own vP vQ vC nP nQ (aC t) tp tc ss t ws st) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) (hr : aC t + nC t ≤ vC.cap.toNat) (hpc : st.pc = Host.addrOf (k + 4080))
    (a0 : reg st.data .r13 = vP.ptr) (a1 : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))) (a2 : reg st.data .r15 = BitVec.ofNat 64 (nS t)) (a3 : reg st.data .r14 = (Kraken.label! "free").toBitVec) (a4 : reg st.data .rsi = BitVec.ofNat 64 (aC t)) (a5 : reg st.data .rbx = BitVec.ofNat 64 (nC t))
    (b0 : WordAt st.data.dmem (fr m0 120) 8 (t + 2))
    (cont : ∀ st', Lp 2936 σ' own vP vQ vC nP nQ (aC (t + 1)) tp tc ss t ws st' → (st'.pc = Host.addrOf (k + 4200) ∧ reg st'.data .r14 = (Kraken.label! "free").toBitVec ∧ reg st'.data .r13 = vP.ptr ∧ reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) ∧ reg st'.data .r15 = BitVec.ofNat 64 (nS t) ∧ reg st'.data .rsi = BitVec.ofNat 64 (aC (t + 1))) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  obtain ⟨e1, hn, hs⟩ := srcC_at t ht
  have hm : (vC.ptr, 16 * vC.cap.toNat) ∈ own := N.mem _ (by simp [loopXs, block_cap (v := vC) (n := aC t + nC t) (by omega) hr])
  obtain ⟨sn, si⟩ := part_seen H N.kept (n := 16 * (aC t + nC t)) hm (by omega) (by omega)
  refine go H hpl N.kept (okCount t ht) [0, 0, vP.ptr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, vC.ptr] (16 * (aC t + nC t)) (lim_count t ht).1 rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, Nat.le_refl _, si⟩) N.reach
    ⟨a0, a1, a2, a3, a4, a5, trivial⟩ ⟨word_ofNat b0, (congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem _ 8 v.toNat) ((ptr_eval _ 1 0 rfl).trans (BitVec.add_zero _))).mpr h.hC.2, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ (lim_count t ht).2 ⟨fun st1 G hk ↦ ?_, trivial⟩
  have h1 := h.fillC H G hk rfl rfl hn hr hs (by omega) (fun w hw ↦ hw) (by rw [← e1]; rfl) hb
  rw [← e1] at h1
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := G.regs
  exact cont st1 h1 ⟨G.pc, g4, g3, g1, g5, g2⟩

/-- The count side's pairs, after the growth. -/
theorem Loop.countB (hpl : Placed peCode k) (ht : t < 6) {nP nQ : Nat} (h : Lp 2936 σ' own vP vQ vC nP nQ (aC t) tp tc ss t ws st) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) (hr : aC t + nC t ≤ vC.cap.toNat) (hpc : st.pc = Host.addrOf (k + 4121))
    (a0 : reg st.data .r12 = vP.ptr) (a1 : reg st.data .r13 = BitVec.ofNat 64 (aB (t + 1))) (a2 : reg st.data .r15 = BitVec.ofNat 64 (nS t)) (a5 : reg st.data .rbx = BitVec.ofNat 64 (nC t))
    (b0 : WordAt st.data.dmem (fr m0 120) 8 (t + 2)) (b1 : WordAt st.data.dmem (fr m0 336) 8 (aC t))
    (cont : ∀ st', Lp 2936 σ' own vP vQ vC nP nQ (aC (t + 1)) tp tc ss t ws st' → (st'.pc = Host.addrOf (k + 4200) ∧ reg st'.data .r14 = (Kraken.label! "free").toBitVec ∧ reg st'.data .r13 = vP.ptr ∧ reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) ∧ reg st'.data .r15 = BitVec.ofNat 64 (nS t) ∧ reg st'.data .rsi = BitVec.ofNat 64 (aC (t + 1))) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  obtain ⟨e1, hn, hs⟩ := srcC_at t ht
  have hm : (vC.ptr, 16 * vC.cap.toNat) ∈ own := N.mem _ (by simp [loopXs, block_cap (v := vC) (n := aC t + nC t) (by omega) hr])
  obtain ⟨sn, si⟩ := part_seen H N.kept (n := 16 * (aC t + nC t)) hm (by omega) (by omega)
  have sg := got_seen H N.kept (l := "free") sym_free
  refine go H hpl N.kept (okCountG t ht) [0, 0, vP.ptr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, vC.ptr, gotAddr "free"] (16 * (aC t + nC t)) (lim_count t ht).1 rfl hpc (fun r hr ↦ ?_) ?_ (.inr ⟨_, rfl, Nat.le_refl _, si⟩) N.reach
    ⟨a0, a1, a2, a5, trivial⟩ ⟨word_ofNat b0, (congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem _ 8 v.toNat) ((ptr_eval _ 1 0 rfl).trans (BitVec.add_zero _))).mpr h.hC.2, word_ofNat b1, got_word H N.kept sym_free, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial⟩ (lim_count t ht).2 ⟨fun st1 G hk ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact sn
    · rw [List.mem_singleton.mp hr]; exact sg
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr]
    exact got_off H N.kept hm sym_free sn sg fun q hq ↦ Nat.lt_of_lt_of_le hq (by simp only; omega)
  have h1 := h.fillC H G hk rfl rfl hn hr hs (by omega) (fun w hw ↦ hw) (by rw [← e1]; rfl) hb
  rw [← e1] at h1
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := G.regs
  exact cont st1 h1 ⟨G.pc, g4, g3, g1, g5, g2⟩

set_option maxHeartbeats 1600000 in
/-- **The count side of table `t`**: from 4033 to 4200. -/
theorem Loop.count (hpl : Placed peCode k) (hgrow : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec rt Sr 16) (hcmp : Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre Sr m ∧ CallRule m) fun m m' ↦ BcmpPost Sr m m' ∧ m'.df = false) (hSr : Sr + 2888 + 112 ≤ S)
    (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf cntL, 3)]) (hc : BytesAt m0.dmem (addrOf cntL) [99, 110, 116]) (E : Ends s0 k R) (ht : t < 6) (ht' : t < ss.length) (h : Lp 2936 σ' own vP vQ vC (aB (t + 1)) (aB (t + 1)) (aC t) tp tc ss t (pullWs tp tc t ss[t]) st)
    (hpc : st.pc = Host.addrOf (k + 4033)) (r1 : reg st.data .r10 = BitVec.ofNat 64 (t + 2)) (r2 : reg st.data .r13 = vP.ptr) (r3 : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))) (r4 : reg st.data .r14 = BitVec.ofNat 64 (aB (t + 1))) (w2 : rowV t ss[t] 2 = nS t)
    (w1 : BitVec.ofNat 64 (rowV t ss[t] 1) = ss[t].columns.ptr)
    (cont : ∀ st' σ'' own'' (vC' : VecHdr), Lp 2936 σ'' own'' vP vQ vC' (aB (t + 1)) (aB (t + 1)) (aC (t + 1)) tp tc ss t (midWs tp tc t ss[t]) st' → (st'.pc = Host.addrOf (k + 4200) ∧ reg st'.data .r14 = (Kraken.label! "free").toBitVec ∧ reg st'.data .r13 = vP.ptr ∧ reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) ∧ reg st'.data .r15 = BitVec.ofNat 64 (nS t) ∧ reg st'.data .rsi = BitVec.ofNat 64 (aC (t + 1))) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hs := a_small (t + 1) (by omega)
  have he := srcC_at t ht
  have N := h.now
  obtain ⟨c1, c2, c3, c4⟩ := cnt_all t ht
  have x1 := h.ws (488, rowV t ss[t] 1) (by simp)
  have x2 := h.ws (496, rowV t ss[t] 2) (by simp)
  rw [w2] at x2
  refine go H hpl N.kept (okNames t ht) [0, 0, vP.ptr, 0, 0, 0, BitVec.ofNat 64 (rowV t ss[t] 1)] 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N.reach ⟨r1, r2, r3, r4, trivial⟩ ⟨word_ofNat x1, word_ofNat x2, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl
    ⟨fun st1 G hk ↦ ?_, trivial⟩
  obtain ⟨N1, o1⟩ := N.walk H G hk rfl rfl
  have f1 : FrSame m0 [(120, 128), (144, 152), (192, 200), (1728, 1736)] st.data.dmem st1.data.dmem := G.frame.mono rfl
  obtain ⟨y1, y2, y3, y4, -⟩ := G.words
  have tl : t + 2 < 2 ^ 64 ∧ aB (t + 1) < 2 ^ 64 := by omega
  have h1 := (h.keep (ws' := rowW t ss[t] ++ [(112, (tp + BitVec.ofNat 64 (104 * (t + 1))).toNat), (160, rowV t ss[t] 0), (1280, aB (t + 1))] ++ [(336, aC t)] ++ loopW tp tc) N1 f1 o1 (fun _ hp ↦ by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto) rfl).add
    (ws' := [(120, t + 2), (144, aB (t + 1)), (192, rowV t ss[t] 1), (1728, aB (t + 1))]) fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (ofNat_lt tl.1) ▸ (show WordAt st1.data.dmem (fr m0 120) 8 (BitVec.ofNat 64 (t + 2)).toNat from y1)
      · exact (ofNat_lt tl.2) ▸ (show WordAt st1.data.dmem (fr m0 144) 8 (BitVec.ofNat 64 (aB (t + 1))).toNat from y2)
      · exact (ofNat_lt (word_lt x1)) ▸ (show WordAt st1.data.dmem (fr m0 192) 8 (BitVec.ofNat 64 (rowV t ss[t] 1)).toNat from y3)
      · exact (ofNat_lt tl.2) ▸ (show WordAt st1.data.dmem (fr m0 1728) 8 (BitVec.ofNat 64 (aB (t + 1))).toNat from y4)
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := G.regs
  refine names_from H hpl hcmp hSr Ro hc ht ht' rfl (fun st2 A2 p2 ↦ ?_) (nS t - 1) 0 st1 (by omega) ⟨h1, g1, (g2.trans (bv_add64 _ _)).trans (by rw [show (Sym.var 24).eval _ = BitVec.ofNat 64 (rowV t ss[t] 1) from rfl, w1, Nat.mul_zero, BitVec.add_zero]; rfl), g3, g4, g5, g6⟩ G.pc
  have h2 := A2.lp
  have N2 := h2.now
  refine go H hpl N2.kept (okCnt t ht) [0, 0, vP.ptr, vC.cap, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "free"] 0 rfl rfl p2 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N2.kept sym_free) (List.pairwise_singleton _ _) (.inl rfl) N2.reach
    ⟨A2.r12, A2.r13, A2.r15, A2.rbx.trans (by rw [c4]; rfl), trivial⟩ ⟨h2.hC.1, word_ofNat (h2.ws (336, aC t) (by simp)), got_word H N2.kept sym_free, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial, trivial⟩ rfl ⟨fun st3 G3 hk3 ↦ ?_, fun st3 G3 hk3 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨N3, o3⟩ := N2.walk H G3 hk3 rfl rfl
    have f3 : FrSame m0 [] st2.data.dmem st3.data.dmem := G3.frame.mono rfl
    have h3 := h2.keep (ws' := midWs tp tc t ss[t]) N3 f3 o3 (fun _ hp ↦ hp) rfl
    have hi := (full_iff G3.conds.1 (c := vC.cap) rfl h2.C.room (by omega)).symm
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := G3.regs
    refine h3.now.grow H hgrow hSr E G3.pc.1 (o := 320) (len := aC t) (add := nC t) (v := vC) perm_C (by omega) h3.hC.1 h3.hC.2 h3.C.room (by have := hi.mpr rfl; omega) (by omega) (a5.trans (fp_eval H rfl 320)) (by rw [a4]; exact ofNat_lt (by omega)) (by rw [a2]; exact ofNat_lt (by omega)) (by rw [a1]; rfl) rfl
      fun st4 σ4 own4 v' N4 A w2 w3 hl ht2 hb hx ↦ ?_
    have h4 := h3.growC (ws' := midWs tp tc t ss[t]) N4 A.frame w2 w3 (by omega) ht2 hb hx (fun _ h ↦ h) rfl
    exact h4.countB H hpl ht rfl hl (A.pc.trans G3.pc.2) ((A.regs .r12 rfl).trans a6) ((A.regs .r13 rfl).trans a7) ((A.regs .r15 rfl).trans a8) ((A.regs .rbx rfl).trans a3) (h4.ws (120, t + 2) (by simp)) (h4.ws (336, aC t) (by simp)) (cont · σ4 own4 v')
  · obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := G3.regs
    exact h3.countA H hpl ht rfl (Nat.not_lt.mp fun hx ↦ Bool.false_ne_true (hi.mp hx)) G3.pc a4 a2 a6 a5 a3 a1 (h3.ws (120, t + 2) (by simp)) (cont · _ own vC)

end

#guard_axioms Loop.count

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
