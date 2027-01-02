import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Copies
import ProverAsm.Heavy

/-!
# The three sides in one list: the lists are freed

`Cpy.freed`: from 4333 the three lists are freed. At 4352 that buffer is the one block of the stretch.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape Buf)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

theorem Ws.cons {d : DataMem} {p : Nat × Nat} {ws : List (Nat × Nat)} (h : WordAt d (fr m0 p.1) 8 p.2) (hw : Ws m0 d ws) : Ws m0 d (p :: ws) := fun q hq ↦ (List.mem_cons.mp hq).elim (fun e ↦ e ▸ h) (hw q)

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- From 4333 to 4341: a list is freed. -/
theorem freed_one (hpl : Placed peCode k) (F : Libs rt S Sr) {bp : BitVec 64} (N : Now 2936 (lb vP :: (lb vQ :: lb vC :: [(bp, 2672)])) σ' own st) (A : PList st.data.dmem (allV bp) 167 srcAll) (h0 : 49 ≤ vP.cap.toNat) (V : Ws m0 st.data.dmem [(480, 167), (488, bp.toNat), (160, vP.cap.toNat), (96, vP.ptr.toNat), (112, vQ.cap.toNat), (104, vQ.ptr.toNat), (192, vC.cap.toNat), (120, vC.ptr.toNat), (72, 59), (88, 59), (136, 49)]) (hpc : st.pc = Host.addrOf (k + 4333)) (r1 : reg st.data .rbx = 49#64) (r2 : reg st.data .r12 = 118#64)
    (cont : ∀ st' σ'' own'', Now 2936 (lb vQ :: lb vC :: [(bp, 2672)]) σ'' own'' st' → PList st'.data.dmem (allV bp) 167 srcAll → Ws m0 st'.data.dmem [(144, 167), (112, vQ.cap.toNat), (104, vQ.ptr.toNat), (192, vC.cap.toNat), (120, vC.ptr.toNat), (72, 59), (88, 59), (136, 49)] → st'.pc = Host.addrOf (k + 4341) → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 118#64 → reg st'.data .r14 = bp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  refine go H hpl N.kept okFr1 [vP.cap, vP.ptr, 0, 0, 0, 0, bp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "free"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, trivial⟩
    ⟨V (480, 167) (by simp), V (488, bp.toNat) (by simp), V (160, vP.cap.toNat) (by simp), V (96, vP.ptr.toNat) (by simp), got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun st1 G _ ↦ (no_false (x := vP.cap) G.conds.1 rfl (by omega)).elim, fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  obtain ⟨g0, g1, g2, g3, -⟩ := G.regs
  have V1 : Ws m0 st1.data.dmem [(144, 167), (112, vQ.cap.toNat), (104, vQ.ptr.toNat), (192, vC.cap.toNat), (120, vC.ptr.toNat), (72, 59), (88, 59), (136, 49)] := Ws.cons G.words.1 (Ws.keep (L := [(144, 152)]) (fun p hp ↦ V p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)) (G.frame.mono rfl) rfl)
  refine N1.free H (b := lb vP) (Xs' := lb vQ :: lb vC :: [(bp, 2672)]) F.free hSr G.pc.1 (.refl _) g0 fun st2 σ2 own2 N2 A2 O2 ↦ ?_
  refine cont st2 σ2 own2 N2 (A.keep fun b hb q hq ↦ ?_) (V1.keep (L := []) A2.frame rfl) (A2.pc.trans G.pc.2) ((A2.regs .rbx rfl).trans g1) ((A2.regs .r12 rfl).trans g2) ((A2.regs .r14 rfl).trans g3)
  rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb
  rw [List.mem_singleton.mp hb] at hq
  exact (O2 (bp, 2672) (by simp) q hq).trans (O1 (bp, 2672) (by simp) q hq)

/-- From 4341 to 4346: a list is freed. -/
theorem freed_two (hpl : Placed peCode k) (F : Libs rt S Sr) {bp : BitVec 64} (N : Now 2936 (lb vQ :: (lb vC :: [(bp, 2672)])) σ' own st) (A : PList st.data.dmem (allV bp) 167 srcAll) (h0 : 49 ≤ vQ.cap.toNat) (V : Ws m0 st.data.dmem [(144, 167), (112, vQ.cap.toNat), (104, vQ.ptr.toNat), (192, vC.cap.toNat), (120, vC.ptr.toNat), (72, 59), (88, 59), (136, 49)]) (hpc : st.pc = Host.addrOf (k + 4341)) (r1 : reg st.data .rbx = 49#64) (r2 : reg st.data .r12 = 118#64) (r3 : reg st.data .r14 = bp)
    (cont : ∀ st' σ'' own'', Now 2936 (lb vC :: [(bp, 2672)]) σ'' own'' st' → PList st'.data.dmem (allV bp) 167 srcAll → Ws m0 st'.data.dmem [(144, 167), (192, vC.cap.toNat), (120, vC.ptr.toNat), (72, 59), (88, 59), (136, 49)] → st'.pc = Host.addrOf (k + 4346) → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 118#64 → reg st'.data .r14 = bp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  refine go H hpl N.kept okFr2 [0, 0, vQ.cap, vQ.ptr, 0, 0, bp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "free"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, trivial⟩
    ⟨V (112, vQ.cap.toNat) (by simp), V (104, vQ.ptr.toNat) (by simp), got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun st1 G _ ↦ (no_false (x := vQ.cap) G.conds.1 rfl (by omega)).elim, fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  obtain ⟨g0, g1, g2, g3, -⟩ := G.regs
  have V1 : Ws m0 st1.data.dmem [(144, 167), (192, vC.cap.toNat), (120, vC.ptr.toNat), (72, 59), (88, 59), (136, 49)] := Ws.keep (L := []) (fun p hp ↦ V p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)) (G.frame.mono rfl) rfl
  refine N1.free H (b := lb vQ) (Xs' := lb vC :: [(bp, 2672)]) F.free hSr G.pc.1 (.refl _) g0 fun st2 σ2 own2 N2 A2 O2 ↦ ?_
  refine cont st2 σ2 own2 N2 (A.keep fun b hb q hq ↦ ?_) (V1.keep (L := []) A2.frame rfl) (A2.pc.trans G.pc.2) ((A2.regs .rbx rfl).trans g1) ((A2.regs .r12 rfl).trans g2) ((A2.regs .r14 rfl).trans g3)
  rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb
  rw [List.mem_singleton.mp hb] at hq
  exact (O2 (bp, 2672) (by simp) q hq).trans (O1 (bp, 2672) (by simp) q hq)

/-- From 4346 to 4352: a list is freed. -/
theorem freed_three (hpl : Placed peCode k) (F : Libs rt S Sr) {bp : BitVec 64} (N : Now 2936 (lb vC :: ([(bp, 2672)])) σ' own st) (A : PList st.data.dmem (allV bp) 167 srcAll) (h0 : 49 ≤ vC.cap.toNat) (V : Ws m0 st.data.dmem [(144, 167), (192, vC.cap.toNat), (120, vC.ptr.toNat), (72, 59), (88, 59), (136, 49)]) (hpc : st.pc = Host.addrOf (k + 4346)) (r1 : reg st.data .rbx = 49#64) (r2 : reg st.data .r12 = 118#64) (r3 : reg st.data .r14 = bp)
    (cont : ∀ st' σ'' own'', Now 2936 ([(bp, 2672)]) σ'' own'' st' → PList st'.data.dmem (allV bp) 167 srcAll → Ws m0 st'.data.dmem [(144, 167), (72, 59), (88, 59), (136, 49)] → st'.pc = Host.addrOf (k + 4352) → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 167#64 → reg st'.data .r14 = bp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  refine go H hpl N.kept okFr3 [0, 0, 0, 0, vC.cap, vC.ptr, bp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "free"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, trivial⟩
    ⟨V (192, vC.cap.toNat) (by simp), V (120, vC.ptr.toNat) (by simp), got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun st1 G _ ↦ (no_false (x := vC.cap) G.conds.1 rfl (by omega)).elim, fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  obtain ⟨g0, g1, g2, g3, -⟩ := G.regs
  have V1 : Ws m0 st1.data.dmem [(144, 167), (72, 59), (88, 59), (136, 49)] := Ws.keep (L := []) (fun p hp ↦ V p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto)) (G.frame.mono rfl) rfl
  refine N1.free H (b := lb vC) (Xs' := [(bp, 2672)]) F.free hSr G.pc.1 (.refl _) g0 fun st2 σ2 own2 N2 A2 O2 ↦ ?_
  refine cont st2 σ2 own2 N2 (A.keep fun b hb q hq ↦ ?_) (V1.keep (L := []) A2.frame rfl) (A2.pc.trans G.pc.2) ((A2.regs .rbx rfl).trans g1) ((A2.regs .r12 rfl).trans g2) ((A2.regs .r14 rfl).trans g3)
  rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb
  rw [List.mem_singleton.mp hb] at hq
  exact (O2 (bp, 2672) (by simp) q hq).trans (O1 (bp, 2672) (by simp) q hq)

/-- **From 4333 to 4352**: the three lists are freed; the buffer of all sources is the one block of the stretch. -/
theorem Cpy.freed (hpl : Placed peCode k) (F : Libs rt S Sr) {bp : BitVec 64} (Z : Cpy rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 vP vQ vC bp 167 2936 σ' own (copyWs vP vQ vC bp) st) (hpc : st.pc = Host.addrOf (k + 4333)) (r1 : reg st.data .rbx = 49#64) (r2 : reg st.data .r12 = 118#64)
    (cont : ∀ st' σ'' own'', Now 2936 [(bp, 2672)] σ'' own'' st' → PList st'.data.dmem (allV bp) 167 srcAll → Ws m0 st'.data.dmem [(144, 167), (72, 59), (88, 59), (136, 49)] → st'.pc = Host.addrOf (k + 4352) → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 167#64 → reg st'.data .r14 = bp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  have hP := Z.src.P.room
  have hQ := Z.src.Q.room
  freed_one H hpl F (Z.src.now.perm (List.perm_append_comm (l₁ := [lb vP, lb vQ, lb vC]) (l₂ := [(bp, 2672)]))) Z.all (by omega) (Z.src.ws.sub fun p hp ↦ by simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto) hpc r1 r2 fun _ _ _ N1 A1 V1 p1 a1 a2 a3 ↦
    freed_two H hpl F N1 A1 (by omega) V1 p1 a1 a2 a3 fun _ _ _ N2 A2 V2 p2 b1 b2 b3 ↦ freed_three H hpl F N2 A2 Z.src.C.room V2 p2 b1 b2 b3 cont

end

#guard_axioms Cpy.freed

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
