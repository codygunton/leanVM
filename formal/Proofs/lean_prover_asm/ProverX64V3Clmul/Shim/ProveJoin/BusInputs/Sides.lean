import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Fill
import ProverAsm.Heavy

/-!
# A table of the loop: the push and the pull side

`Loop.push`: from the loop's head (3801) the table is copied to 480 and its push side's sources go to the first list, which grows where it is full. `Loop.pull`: its pull side's sources go to the second list.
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

theorem lim_side : ∀ t < 6, BusTables.limOk (16 * (aB t + nB t)) (ePush t) = true ∧ BusTables.limOk (16 * (aB t + nB t)) (ePull t) = true := by decide +kernel
theorem off_side : ∀ t < 6, ((ePush t).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true ∧ ((ePull t).all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 Xs Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc t : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- The push side's pairs, where the list has room. -/
theorem Loop.pushA {own : List (BitVec 64 × Nat)} {σ' : RtState} {st : MachineState} {vP vQ vC : VecHdr} {nQ nZ : Nat} (hpl : Placed peCode k) (ht : t < 6) (h : Lp 2936 σ' own vP vQ vC (aB t) nQ nZ tp tc ss t ws st) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) (hr : aB t + nB t ≤ vP.cap.toNat) (hpc : st.pc = Host.addrOf (k + 3823))
    (a0 : reg st.data .rbx = BitVec.ofNat 64 (nB t))
    (a1 : reg st.data .r10 = BitVec.ofNat 64 (t + 2))
    (a2 : reg st.data .r13 = vP.ptr)
    (a3 : reg st.data .rbp = BitVec.ofNat 64 (aB t)) (b0 : WordAt st.data.dmem (fr m0 1728) 8 (aB t))
    (cont : ∀ st', Lp 2936 σ' own vP vQ vC (aB (t + 1)) nQ nZ tp tc ss t ws st' → (st'.pc = Host.addrOf (k + 3924) ∧ reg st'.data .r10 = BitVec.ofNat 64 (t + 2) ∧ reg st'.data .r13 = vP.ptr ∧ reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) ∧ reg st'.data .r14 = BitVec.ofNat 64 (aB t)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  obtain ⟨e1, hn, hs⟩ := srcB_at t ht
  have hm : (vP.ptr, 16 * vP.cap.toNat) ∈ own := N.mem _ (by simp [loopXs, block_cap (v := vP) (n := aB t + nB t) (by omega) hr])
  obtain ⟨sn, si⟩ := part_seen H N.kept (n := 16 * (aB t + nB t)) hm (by omega) (by omega)
  refine go H hpl N.kept (okPush t ht) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, vP.ptr] (16 * (aB t + nB t)) (lim_side t ht).1 rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, Nat.le_refl _, si⟩) N.reach
    ⟨a0, a1, a2.trans (by exact ((ptr_eval (p := vP.ptr) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), a3, trivial⟩ ⟨word_ofNat b0, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ (off_side t ht).1 ⟨fun st1 G hk ↦ ?_, trivial⟩
  have h1 := h.fillP H G hk rfl rfl hn hr hs (by omega) (fun w hw ↦ hw) (by rw [← e1]; rfl) hb
  rw [← e1] at h1
  exact cont st1 h1 ⟨G.pc, G.regs.2.1, (G.regs.2.2.1.trans ((ptr_eval _ 1 0 rfl).trans (BitVec.add_zero _))), G.regs.1, G.regs.2.2.2.1⟩

/-- The push side's pairs, after the growth. -/
theorem Loop.pushB {own : List (BitVec 64 × Nat)} {σ' : RtState} {st : MachineState} {vP vQ vC : VecHdr} {nQ nZ : Nat} (hpl : Placed peCode k) (ht : t < 6) (h : Lp 2936 σ' own vP vQ vC (aB t) nQ nZ tp tc ss t ws st) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) (hr : aB t + nB t ≤ vP.cap.toNat) (hpc : st.pc = Host.addrOf (k + 3839))
    (a0 : reg st.data .rbx = BitVec.ofNat 64 (nB t))
    (a1 : reg st.data .r14 = BitVec.ofNat 64 (t + 2)) (b0 : WordAt st.data.dmem (fr m0 1272) 8 vP.ptr.toNat) (b1 : WordAt st.data.dmem (fr m0 1280) 8 (aB t)) (b2 : WordAt st.data.dmem (fr m0 1728) 8 (aB t))
    (cont : ∀ st', Lp 2936 σ' own vP vQ vC (aB (t + 1)) nQ nZ tp tc ss t ws st' → (st'.pc = Host.addrOf (k + 3924) ∧ reg st'.data .r10 = BitVec.ofNat 64 (t + 2) ∧ reg st'.data .r13 = vP.ptr ∧ reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) ∧ reg st'.data .r14 = BitVec.ofNat 64 (aB t)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  obtain ⟨e1, hn, hs⟩ := srcB_at t ht
  have hm : (vP.ptr, 16 * vP.cap.toNat) ∈ own := N.mem _ (by simp [loopXs, block_cap (v := vP) (n := aB t + nB t) (by omega) hr])
  obtain ⟨sn, si⟩ := part_seen H N.kept (n := 16 * (aB t + nB t)) hm (by omega) (by omega)
  refine go H hpl N.kept (okPushG t ht) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, vP.ptr] (16 * (aB t + nB t)) (lim_side t ht).1 rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, Nat.le_refl _, si⟩) N.reach
    ⟨a0, a1, trivial⟩ ⟨(congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem _ 8 v.toNat) ((ptr_eval _ 1 0 rfl).trans (BitVec.add_zero _))).mpr b0, word_ofNat b1, word_ofNat b2, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ (off_side t ht).1 ⟨fun st1 G hk ↦ ?_, trivial⟩
  have h1 := h.fillP H G hk rfl rfl hn hr hs (by omega) (fun w hw ↦ hw) (by rw [← e1]; rfl) hb
  rw [← e1] at h1
  exact cont st1 h1 ⟨G.pc, G.regs.2.1, (G.regs.2.2.1.trans ((ptr_eval _ 1 0 rfl).trans (BitVec.add_zero _))), G.regs.1, G.regs.2.2.2.1⟩

/-- The pull side's pairs, where the list has room. -/
theorem Loop.pullA {own : List (BitVec 64 × Nat)} {σ' : RtState} {st : MachineState} {vP vQ vC : VecHdr} {nP nZ : Nat} (hpl : Placed peCode k) (ht : t < 6) (h : Lp 2936 σ' own vP vQ vC nP (aB t) nZ tp tc ss t ws st) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) (hr : aB t + nB t ≤ vQ.cap.toNat) (hpc : st.pc = Host.addrOf (k + 3931))
    (a0 : reg st.data .rbx = BitVec.ofNat 64 (nB t))
    (a1 : reg st.data .r10 = BitVec.ofNat 64 (t + 2))
    (a2 : reg st.data .r13 = vP.ptr)
    (a3 : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1)))
    (a4 : reg st.data .r14 = BitVec.ofNat 64 (aB t)) (b0 : WordAt st.data.dmem (fr m0 1720) 8 vQ.ptr.toNat)
    (cont : ∀ st', Lp 2936 σ' own vP vQ vC nP (aB (t + 1)) nZ tp tc ss t ws st' → (st'.pc = Host.addrOf (k + 4033) ∧ reg st'.data .r10 = BitVec.ofNat 64 (t + 2) ∧ reg st'.data .r13 = vP.ptr ∧ reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) ∧ reg st'.data .r14 = BitVec.ofNat 64 (aB (t + 1))) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  obtain ⟨e1, hn, hs⟩ := srcB_at t ht
  have hm : (vQ.ptr, 16 * vQ.cap.toNat) ∈ own := N.mem _ (by simp [loopXs, block_cap (v := vQ) (n := aB t + nB t) (by omega) hr])
  obtain ⟨sn, si⟩ := part_seen H N.kept (n := 16 * (aB t + nB t)) hm (by omega) (by omega)
  refine go H hpl N.kept (okPull t ht) [0, 0, vP.ptr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, vQ.ptr] (16 * (aB t + nB t)) (lim_side t ht).2 rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, Nat.le_refl _, si⟩) N.reach
    ⟨a0, a1, a2, a3, a4, trivial⟩ ⟨(congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem _ 8 v.toNat) ((ptr_eval _ 1 0 rfl).trans (BitVec.add_zero _))).mpr b0, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ (off_side t ht).2 ⟨fun st1 G hk ↦ ?_, trivial⟩
  have h1 := h.fillQ H G hk rfl rfl hn hr hs (by omega) (fun w hw ↦ hw) (by rw [← e1]; rfl) hb
  rw [← e1] at h1
  exact cont st1 h1 ⟨G.pc, G.regs.2.1, G.regs.2.2.1, G.regs.1, G.regs.2.2.2.1⟩

/-- The pull side's pairs, after the growth. -/
theorem Loop.pullB {own : List (BitVec 64 × Nat)} {σ' : RtState} {st : MachineState} {vP vQ vC : VecHdr} {nP nZ : Nat} (hpl : Placed peCode k) (ht : t < 6) (h : Lp 2936 σ' own vP vQ vC nP (aB t) nZ tp tc ss t ws st) (hb : ((ws.map (·.1)).all fun o ↦ Nat.ble (o + 8) 2888) = true) (hr : aB t + nB t ≤ vQ.cap.toNat) (hpc : st.pc = Host.addrOf (k + 3948))
    (a0 : reg st.data .rbx = BitVec.ofNat 64 (nB t))
    (a1 : reg st.data .r15 = BitVec.ofNat 64 (t + 2))
    (a2 : reg st.data .r13 = vP.ptr)
    (a3 : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1))) (b0 : WordAt st.data.dmem (fr m0 1720) 8 vQ.ptr.toNat) (b1 : WordAt st.data.dmem (fr m0 1728) 8 (aB t))
    (cont : ∀ st', Lp 2936 σ' own vP vQ vC nP (aB (t + 1)) nZ tp tc ss t ws st' → (st'.pc = Host.addrOf (k + 4033) ∧ reg st'.data .r10 = BitVec.ofNat 64 (t + 2) ∧ reg st'.data .r13 = vP.ptr ∧ reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) ∧ reg st'.data .r14 = BitVec.ofNat 64 (aB (t + 1))) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  obtain ⟨e1, hn, hs⟩ := srcB_at t ht
  have hm : (vQ.ptr, 16 * vQ.cap.toNat) ∈ own := N.mem _ (by simp [loopXs, block_cap (v := vQ) (n := aB t + nB t) (by omega) hr])
  obtain ⟨sn, si⟩ := part_seen H N.kept (n := 16 * (aB t + nB t)) hm (by omega) (by omega)
  refine go H hpl N.kept (okPullG t ht) [0, 0, vP.ptr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, vQ.ptr] (16 * (aB t + nB t)) (lim_side t ht).2 rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact sn) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, Nat.le_refl _, si⟩) N.reach
    ⟨a0, a1, a2, a3, trivial⟩ ⟨(congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem _ 8 v.toNat) ((ptr_eval _ 1 0 rfl).trans (BitVec.add_zero _))).mpr b0, word_ofNat b1, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ (off_side t ht).2 ⟨fun st1 G hk ↦ ?_, trivial⟩
  have h1 := h.fillQ H G hk rfl rfl hn hr hs (by omega) (fun w hw ↦ hw) (by rw [← e1]; rfl) hb
  rw [← e1] at h1
  exact cont st1 h1 ⟨G.pc, G.regs.2.1, G.regs.2.2.1, G.regs.1, G.regs.2.2.2.1⟩


/-- **The push side of table `t`**: from the loop's head to 3924. -/
theorem Loop.push {own : List (BitVec 64 × Nat)} {σ' : RtState} {st : MachineState} {vP vQ vC : VecHdr} (hpl : Placed peCode k) (hgrow : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec rt Sr 16) (hSr : Sr + 2888 + 112 ≤ S) (E : Ends s0 k R) (ht : t < 6)
    (h : Lp 2936 σ' own vP vQ vC (aB t) (aB t) (aC t) tp tc ss t (headWs tp tc t) st) (ht' : t < ss.length) (hpc : st.pc = Host.addrOf (k + 3801)) (r1 : reg st.data .rax = tp + BitVec.ofNat 64 (104 * t)) (r2 : reg st.data .r13 = vP.ptr) (r3 : reg st.data .rbp = BitVec.ofNat 64 (aB t))
    (r4 : reg st.data .r14 = BitVec.ofNat 64 (aB t)) (r5 : reg st.data .r12 = tp)
    (cont : ∀ st' σ'' own'' (vP' : VecHdr), Lp 2936 σ'' own'' vP' vQ vC (aB (t + 1)) (aB t) (aC t) tp tc ss t (pushWs tp tc t ss[t]) st' → st'.pc = Host.addrOf (k + 3924) → reg st'.data .r10 = BitVec.ofNat 64 (t + 2) → reg st'.data .r13 = vP'.ptr →
      reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) → reg st'.data .r14 = BitVec.ofNat 64 (aB t) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hs := a_small (t + 1) (by omega)
  have he := srcB_at t ht
  refine h.head H hpl ht ht' hpc r1 r2 r3 r4 r5 (fun st1 h1 p1 q1 hc a1 a2 a3 a4 a5 a6 w1 ↦ ?_) fun st1 h1 p1 hc a1 a2 a3 a4 ↦ ?_
  · refine h1.now.grow H hgrow hSr E p1 (o := 1264) (len := aB t) (add := nB t) (v := vP) (.refl _) (by omega) h1.hP.1 h1.hP.2 h1.P.room (by omega) (by omega) a5 (by rw [a4]; exact ofNat_lt (by omega)) (by rw [a2]; exact ofNat_lt (by omega)) (by rw [a1]; rfl) rfl
      fun st2 σ2 own2 v' N2 A w2 w3 hl ht2 hb hx ↦ ?_
    have h2 := h1.growP (ws' := pushWs tp tc t ss[t]) N2 A.frame w2 w3 (by omega) ht2 hb hx (fun _ h ↦ h) rfl
    exact h2.pushB H hpl ht rfl hl (A.pc.trans q1) ((A.regs .rbx rfl).trans a3) ((A.regs .r14 rfl).trans a6) h2.hP.2 (A.frame.word rfl (by omega) w1) (h2.ws (1728, aB t) (by simp)) fun st3 h3 ⟨c1, c2, c3, c4, c5⟩ ↦ cont st3 σ2 own2 v' h3 c1 c2 c3 c4 c5
  · exact h1.pushA H hpl ht rfl hc p1 a1 a3 a4 a2 (h1.ws (1728, aB t) (by simp)) fun st3 h3 ⟨c1, c2, c3, c4, c5⟩ ↦ cont st3 σ' own vP h3 c1 c2 c3 c4 c5

/-- **The pull side of table `t`**: from 3924 to 4033. -/
theorem Loop.pull {own : List (BitVec 64 × Nat)} {σ' : RtState} {st : MachineState} {vP vQ vC : VecHdr} (hpl : Placed peCode k) (hgrow : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec rt Sr 16) (hSr : Sr + 2888 + 112 ≤ S) (E : Ends s0 k R) (ht : t < 6) (ht' : t < ss.length)
    (h : Lp 2936 σ' own vP vQ vC (aB (t + 1)) (aB t) (aC t) tp tc ss t (pushWs tp tc t ss[t]) st) (hpc : st.pc = Host.addrOf (k + 3924)) (r1 : reg st.data .r10 = BitVec.ofNat 64 (t + 2)) (r2 : reg st.data .r13 = vP.ptr) (r3 : reg st.data .rbp = BitVec.ofNat 64 (aB (t + 1)))
    (r4 : reg st.data .r14 = BitVec.ofNat 64 (aB t)) (w11 : rowV t ss[t] 11 = nB t)
    (cont : ∀ st' σ'' own'' (vQ' : VecHdr), Lp 2936 σ'' own'' vP vQ' vC (aB (t + 1)) (aB (t + 1)) (aC t) tp tc ss t (pullWs tp tc t ss[t]) st' → st'.pc = Host.addrOf (k + 4033) → reg st'.data .r10 = BitVec.ofNat 64 (t + 2) → reg st'.data .r13 = vP.ptr →
      reg st'.data .rbp = BitVec.ofNat 64 (aB (t + 1)) → reg st'.data .r14 = BitVec.ofNat 64 (aB (t + 1)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hs := a_small (t + 1) (by omega)
  have he := srcB_at t ht
  have N := h.now
  have w0 := h.ws (568, rowV t ss[t] 11) (by simp)
  rw [w11] at w0
  refine go H hpl N.kept (okMid t ht) [0, 0, vP.ptr, 0, vQ.cap] 0 rfl rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N.reach ⟨r1, r2, r3, r4, trivial⟩ ⟨word_ofNat w0, h.hQ.1, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
    ⟨fun st1 G hk ↦ ?_, fun st1 G hk ↦ ?_, trivial⟩
  all_goals
    obtain ⟨N1, o1⟩ := N.walk H G hk rfl rfl
    have f1 : FrSame m0 [(1280, 1288)] st.data.dmem st1.data.dmem := G.frame.mono rfl
    have h1 : Lp _ σ' own vP vQ vC (aB (t + 1)) (aB t) (aC t) tp tc ss t (pullWs tp tc t ss[t]) st1 := (h.keep (ws' := pushWs tp tc t ss[t]) N1 f1 o1 (fun _ hp ↦ hp) rfl).add (ws' := [(1280, aB (t + 1))]) fun p hp ↦ by
      rw [List.mem_singleton.mp hp]
      exact (ofNat_lt (by omega : aB (t + 1) < 2 ^ 64)) ▸ (show WordAt st1.data.dmem (fr m0 1280) 8 (BitVec.ofNat 64 (aB (t + 1))).toNat from G.words.1)
    have hi := (full_iff G.conds.1 (c := vQ.cap) rfl h.Q.room (by omega)).symm
    have hg := G.regs
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := hg
    have hc := hi.mpr rfl
    refine h1.now.grow H hgrow hSr E G.pc.1 (o := 1712) (len := aB t) (add := nB t) (v := vQ) perm_Q (by omega) h1.hQ.1 h1.hQ.2 h1.Q.room (by omega) (by omega) (a6.trans (fp_eval H rfl 1712)) (by rw [a5]; exact ofNat_lt (by omega)) (by rw [a2]; exact ofNat_lt (by omega)) (by rw [a1]; rfl) rfl
      fun st2 σ2 own2 v' N2 A w2 w3 hl ht2 hb hx ↦ ?_
    have h2 := h1.growQ (ws' := pullWs tp tc t ss[t]) N2 A.frame w2 w3 (by omega) ht2 hb hx (fun _ h ↦ h) rfl
    exact h2.pullB H hpl ht rfl hl (A.pc.trans G.pc.2) ((A.regs .rbx rfl).trans a3) ((A.regs .r15 rfl).trans a8) ((A.regs .r13 rfl).trans a7) ((A.regs .rbp rfl).trans a4) h2.hQ.2 (h2.ws (1728, aB t) (by simp)) fun st3 h3 ⟨c1, c2, c3, c4, c5⟩ ↦ cont st3 σ2 own2 v' h3 c1 c2 c3 c4 c5
  · obtain ⟨a1, a2, a3, a4, a5, -⟩ := hg
    exact h1.pullA H hpl ht rfl (Nat.not_lt.mp fun hx ↦ Bool.false_ne_true (hi.mp hx)) G.pc a1 a3 a4 a2 a5 h1.hQ.2 fun st3 h3 ⟨c1, c2, c3, c4, c5⟩ ↦ cont st3 σ' own vQ h3 c1 c2 c3 c4 c5


end

#guard_axioms Loop.push
#guard_axioms Loop.pull

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
