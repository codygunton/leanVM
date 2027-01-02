import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Table
import ProverAsm.Heavy

/-!
# The first two lists, and the tables

`Nw.first`: from 3748 the code takes the two lists' first buffers, writes the framework's three sources to each, calls `tables`, and comes to the head of the loop with the table 0.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape FlushesAt Buf TablesShape TablesAt)
open ProverAsm.Contract.Prove.EntryImage (TablesImagePre)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k f : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtH" => AtHead (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0)

/-- A leaf's facts, in a run from an earlier state. -/
theorem got_from {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} {d : DataMem} {s1 : MachineState} (h : Got S m0 rs E k e d s1 st') (hs : Reaches s0 s1) : Got S m0 rs E k e d s0 st' := { h with reach := hs.trans h.reach }

/-- A word at the start of a region. -/
theorem word_zero {d : DataMem} {a : BitVec 64} {v : Nat} : WordAt d (a + BitVec.ofNat 64 0) 8 v ↔ WordAt d a 8 v := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The first bytes of a fresh block are a region of a template beside a GOT slot. -/
theorem srcB_three : ∀ j < 3, srcB.getD j 0 = [0, 1, 0].getD j 0 := by decide

/-- **The state after the code that writes the words of `tables`' buffers at the frame**: the code that the null leaf reaches is an end. -/
theorem Ends.refused (E : Ends s0 k R) {c : Label × Nat} (hc : c ∈ [("malloc", 3756), ("malloc", 3769), ("malloc", 4271), (allocL, 4371), (allocL, 4439), (allocL, 4503), ("malloc", 4570), ("malloc", 4599)]) {st1 st2 st3 : MachineState} {L : List (Nat × Nat)} {kp : List (BitVec 64 × Nat)} {V : BitVec 64 → Prop}
    (A : After m0 rw s0 st1 c.1 L kp st2 V) (hr : retOf st1.data = Host.addrOf (k + c.2)) (hz : reg st2.data .rax = 0) (h : Reaches st2 st3) (hx : RefusedExit st3) : Eventually (step1 Host.exe) R st3 :=
  .done _ (E.null c hc st3 hx (hr ▸ A.answered (· = 0) hz st3 h))

theorem word_lit {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 64) (h : WordAt d a 8 (BitVec.ofNat 64 v).toNat) : WordAt d a 8 v := ofNat_lt hv ▸ h

/-- The framework's three sources at `p`. -/
def Three (d : DataMem) (p : BitVec 64) : Prop := ∀ j < 3, WordAt d (p + BitVec.ofNat 64 (16 * j)) 8 (srcB.getD j 0)

theorem Three.keep {d d' : DataMem} {p : BitVec 64} (h : Three d p) (hs : ∀ q, InRange p 48 q → d'.get? q = d.get? q) : Three d' p := fun j hj ↦ word_block (b := (p, 48)) hs (by simp only; omega) (h j hj)

theorem three_of {d : DataMem} {p : BitVec 64} (h0 : WordAt d (p + BitVec.ofNat 64 0) 8 0) (h1 : WordAt d (p + BitVec.ofNat 64 16) 8 1) (h2 : WordAt d (p + BitVec.ofNat 64 32) 8 0) : Three d p := fun j hj ↦ by
  rcases j with _ | _ | _ | j
  · exact h0
  · exact h1
  · exact h2
  · omega

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

set_option maxHeartbeats 1000000 in
/-- From 3748: the first buffer. -/
theorem first_a (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (N : Now 2936 [] σ' own st) (hpc : st.pc = Host.addrOf (k + 3748)) (w1 : WordAt st.data.dmem (fr m0 1912) 8 59) (w2 : WordAt st.data.dmem (fr m0 1936) 8 59) (w3 : WordAt st.data.dmem (fr m0 1960) 8 49)
    (cont : ∀ st' σ'' own'' p1, Now 2936 [(p1, 48)] σ'' own'' st' → st'.pc = Host.addrOf (k + 3758) → reg st'.data .rax = p1 → reg st'.data .rbx = 59#64 → Ws m0 st'.data.dmem [(88, 59), (136, 49)] → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  refine go H hpl N.kept okAl1 [reg st.data .rbp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "malloc"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨rfl, trivial⟩
    ⟨word_ofNat w1, word_ofNat w2, word_ofNat w3, got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G1 k1 ↦ ?_, trivial⟩
  obtain ⟨N1, -⟩ := N.walk H G1 k1 rfl rfl
  obtain ⟨a1, a2, a3, -⟩ := G1.regs
  obtain ⟨x1, x2, -⟩ := G1.words
  refine N1.malloc H (n := 48) F.malloc hSr G1.pc.1 (congrArg BitVec.toNat a3) (by omega) (fun st2 hz why A2 σ2 K2 ↦ ?_) fun st2 σ2 own2 hz hal N2 A2 _ ↦ ?_
  · refine go H hpl K2 okNul1 [reg st2.data .rbp, reg st2.data .rax] 0 rfl rfl (A2.pc.trans G1.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st2) (.refl _) ⟨rfl, (A2.regs .rbx rfl).trans a1, rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
      ⟨fun st3 G3 _ ↦ E.refused (c := ("malloc", 3756)) (by simp) A2 G1.pc.2 hz G3.reach (.inr ⟨G3.pc.1, why⟩), fun st3 G3 _ ↦ ?_, trivial⟩
    exact absurd ((isZ_iff G3.conds.1).mpr hz) (by decide)
  refine go H hpl N2.kept okNul1 [reg st2.data .rbp, reg st2.data .rax] 0 rfl rfl (A2.pc.trans G1.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N2.reach ⟨rfl, (A2.regs .rbx rfl).trans a1, rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
    ⟨fun st3 G3 _ ↦ absurd ((isZ_iff G3.conds.1).mp rfl) hz, fun st3 G3 k3 ↦ ?_, trivial⟩
  obtain ⟨N3, -⟩ := N2.walk H G3 k3 rfl rfl
  obtain ⟨b1, b2, b3, -⟩ := G3.regs
  have f3 : FrSame m0 [] st1.data.dmem st3.data.dmem := (A2.frame.trans G3.frame).mono rfl
  exact cont st3 σ2 own2 _ N3 G3.pc b1 b2 (Ws.keep (L := []) (fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact x1
    · exact x2) f3 rfl)

set_option maxHeartbeats 1000000 in
/-- The first list, and the second buffer. -/
theorem first_b (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) {own2 : List (BitVec 64 × Nat)} {σ2 : RtState} {st3 : MachineState} {p1 : BitVec 64} (N3 : Now 2936 [(p1, 48)] σ2 own2 st3) (hpc : st3.pc = Host.addrOf (k + 3758)) (b1 : reg st3.data .rax = p1) (b2 : reg st3.data .rbx = 59#64)
    (V : Ws m0 st3.data.dmem [(88, 59), (136, 49)])
    (cont : ∀ st' σ'' own'' p2, Now 2936 [(p2, 48), (p1, 48)] σ'' own'' st' → st'.pc = Host.addrOf (k + 3771) → reg st'.data .rax = p2 → reg st'.data .rbx = 59#64 → reg st'.data .r13 = p1 → Three st'.data.dmem p1 →
      Ws m0 st'.data.dmem [(1264, 3), (1272, p1.toNat), (1280, 3), (88, 59), (136, 49)] → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st3 := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have m1 : (p1, 48) ∈ own2 := N3.mem _ (by simp)
  have s1 := own_seen H N3.kept m1
  have sg := got_seen H N3.kept (l := "malloc") (by decide)
  refine go H hpl N3.kept okAl2 [reg st3.data .rbp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, p1, gotAddr "malloc"] 48 rfl rfl hpc (fun r hr ↦ ?_) ?_ (.inr ⟨_, rfl, Nat.le_refl _, fun q hq ↦ ⟨_, m1, hq⟩⟩) N3.reach ⟨rfl, b2, b1.trans (by exact ((ptr_eval (p := p1) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), trivial⟩
    ⟨got_word H N3.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st4 G4 k4 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact s1
    · rw [List.mem_singleton.mp hr]; exact sg
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr]
    exact got_off H N3.kept m1 (by decide) s1 sg fun q hq ↦ hq
  obtain ⟨N4, -, -⟩ := N3.write H (b := (p1, 48)) (a := p1) (z := 48) (lo := 0) (hi := 48) (u := 0) G4 k4 (by simp) rfl (BitVec.add_zero _).symm (by simp) rfl rfl
  have f4 : FrSame m0 [(1264, 1288)] st3.data.dmem st4.data.dmem := G4.frame.mono rfl
  obtain ⟨c1, c2, c3, -⟩ := G4.regs
  obtain ⟨y1, y2, y3, y4, -, y5, -, y6, -⟩ := G4.words
  refine N4.malloc H (n := 48) F.malloc hSr G4.pc.1 (congrArg BitVec.toNat c2) (by omega) (fun st5 hz5 why A5 σ5 K5 ↦ ?_) fun st5 σ5 own5 hz5 hal5 N5 A5 O5 ↦ ?_
  · refine go H hpl K5 okNul2 [0, reg st5.data .rax, reg st5.data .r13] 0 rfl rfl (A5.pc.trans G4.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st5) (.refl _) ⟨rfl, (A5.regs .rbx rfl).trans c1, rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
      ⟨fun st6 G6 _ ↦ E.refused (c := ("malloc", 3769)) (by simp) A5 G4.pc.2 hz5 G6.reach (.inl ⟨G6.pc.1, by rw [G6.regs.1]; exact (by decide : (8#64 : BitVec 64) ≠ 0), why⟩), fun st6 G6 _ ↦ ?_, trivial⟩
    exact absurd ((isZ_iff G6.conds.1).mpr hz5) (by decide)
  have c3' : reg st5.data .r13 = p1 := (A5.regs .r13 rfl).trans (c3.trans (by exact ((ptr_eval (p := p1) _ 1 0 rfl).trans (BitVec.add_zero _))))
  refine go H hpl N5.kept okNul2 [0, reg st5.data .rax, p1] 0 rfl rfl (A5.pc.trans G4.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N5.reach ⟨c3', (A5.regs .rbx rfl).trans c1, rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
    ⟨fun st6 G6 _ ↦ absurd ((isZ_iff G6.conds.1).mp rfl) hz5, fun st6 G6 k6 ↦ ?_, trivial⟩
  obtain ⟨N6, O6⟩ := N5.walk H G6 k6 rfl rfl
  have f6 : FrSame m0 [] st4.data.dmem st6.data.dmem := (A5.frame.trans G6.frame).mono rfl
  obtain ⟨d1, d2, d3, -⟩ := G6.regs
  have V4 : Ws m0 st4.data.dmem [(1264, 3), (1272, p1.toNat), (1280, 3), (88, 59), (136, 49)] := fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact y1
    · exact (congrArg (fun v : BitVec 64 ↦ WordAt st4.data.dmem (fr m0 1272) 8 v.toNat) ((ptr_eval (p := p1) _ 1 0 rfl).trans (BitVec.add_zero _))).mp y2
    · exact y3
    · exact f4.word rfl (by omega) (V (88, 59) (by simp))
    · exact f4.word rfl (by omega) (V (136, 49) (by simp))
  have t4 : Three st4.data.dmem p1 := three_of y4 y5 y6
  exact cont st6 σ5 own5 _ N6 G6.pc d1 d2 d3 ((t4.keep (O5 (p1, 48) (by simp))).keep (O6 (p1, 48) (by simp))) (V4.keep f6 rfl)

set_option maxHeartbeats 1000000 in
/-- The second list, and the call of `tables`. -/
theorem first_c (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) {own5 : List (BitVec 64 × Nat)} {σ5 : RtState} {st6 : MachineState} {p1 p2 : BitVec 64} (N6 : Now 2936 [(p2, 48), (p1, 48)] σ5 own5 st6) (hpc : st6.pc = Host.addrOf (k + 3771)) (d1 : reg st6.data .rax = p2) (d2 : reg st6.data .rbx = 59#64)
    (d3 : reg st6.data .r13 = p1) (T1 : Three st6.data.dmem p1) (V : Ws m0 st6.data.dmem [(1264, 3), (1272, p1.toNat), (1280, 3), (88, 59), (136, 49)])
    (hpre : ∀ σ' own Xs st, Now 2944 Xs σ' own st → reg st.data .rdi = fr m0 480 → RtPre rt Sr σ' st.data → CallRule st.data → TablesImagePre rt Sr σ' st.data)
    (cont : ∀ st' σ'' own'' (s : TablesShape), Now 2936 (s.blocks ++ [(p2, 48), (p1, 48)]) σ'' own'' st' → TablesAt st'.data.dmem (fr m0 480) tablesRs s → st'.pc = Host.addrOf (k + 3784) → reg st'.data .rbx = 59#64 → reg st'.data .r13 = p1 →
      Three st'.data.dmem p1 → Three st'.data.dmem p2 → Ws m0 st'.data.dmem ([(320, 0), (328, 8), (336, 0), (1712, 3), (1720, p2.toNat), (1728, 3)] ++ [(1264, 3), (1272, p1.toNat), (1280, 3), (88, 59), (136, 49)]) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st6 := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have m2 : (p2, 48) ∈ own5 := N6.mem _ (by simp)
  have m1' : (p1, 48) ∈ own5 := N6.mem _ (by simp)
  have hne : (p1, 48) ≠ (p2, 48) := fun e ↦ (List.nodup_cons.mp N6.nd).1 (by rw [← e]; simp)
  have v0 := T1 0 (by omega)
  have v2 := T1 1 (by omega)
  have v4 := T1 2 (by omega)
  have s2 := own_seen H N6.kept m2
  have s1' := own_seen H N6.kept m1'
  have any : ∀ o, o + 8 ≤ 48 → WordAt st6.data.dmem (p1 + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 (wordOf st6.data.dmem (p1 + BitVec.ofNat 64 o) 8)).toNat := fun o ho ↦ by
    have hm := s1'.map
    have : WordAt st6.data.dmem (p1 + BitVec.ofNat 64 o) 8 (wordOf st6.data.dmem (p1 + BitVec.ofNat 64 o) 8) := ⟨fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (o + i) (by simp only; omega), rfl⟩
    exact word_ofNat this
  refine go H hpl N6.kept okTabs [0, 0, 0, BitVec.ofNat 64 (wordOf st6.data.dmem (p1 + BitVec.ofNat 64 8) 8), 1, BitVec.ofNat 64 (wordOf st6.data.dmem (p1 + BitVec.ofNat 64 24) 8), 0, BitVec.ofNat 64 (wordOf st6.data.dmem (p1 + BitVec.ofNat 64 40) 8), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, p2, p1] 48 rfl rfl hpc (fun r hr ↦ ?_) ?_
    (.inr ⟨_, rfl, Nat.le_refl _, fun q hq ↦ ⟨_, m2, hq⟩⟩) N6.reach ⟨d3.trans (by exact ((ptr_eval (p := p1) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), d2, d1.trans (by exact ((ptr_eval (p := p2) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), trivial⟩
    ⟨v0, any 8 (by omega), v2, any 24 (by omega), v4, any 40 (by omega), trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st7 G7 k7 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact s2
    · rw [List.mem_singleton.mp hr]; exact s1'
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hr]
    exact own_apart N6.kept m2 m1' (Ne.symm hne)
  obtain ⟨N7, O7, -⟩ := N6.write H (b := (p2, 48)) (a := p2) (z := 48) (lo := 0) (hi := 48) (u := 0) G7 k7 (by simp) rfl (BitVec.add_zero _).symm (by simp) rfl rfl
  have f7 : FrSame m0 [(320, 344), (1712, 1736)] st6.data.dmem st7.data.dmem := G7.frame.mono rfl
  obtain ⟨e1, e2, e3, -⟩ := G7.regs
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, -, z8, -, z9, -⟩ := G7.words
  refine N7.tables H F.tables hSr E G7.pc.1 (e2.trans (fp_eval H rfl 480)) (hpre _ _ _ _ N7 (e2.trans (fp_eval H rfl 480))) fun st8 σ8 own8 s N8 A8 O8 T8 ↦ ?_
  have V7 : Ws m0 st7.data.dmem ([(320, 0), (328, 8), (336, 0), (1712, 3), (1720, p2.toNat), (1728, 3)] ++ [(1264, 3), (1272, p1.toNat), (1280, 3), (88, 59), (136, 49)]) := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact z1
      · exact z2
      · exact z3
      · exact z4
      · exact (congrArg (fun v : BitVec 64 ↦ WordAt st7.data.dmem (fr m0 1720) 8 v.toNat) ((ptr_eval (p := p2) _ 1 0 rfl).trans (BitVec.add_zero _))).mp z5
      · exact z6
    · exact V.keep f7 rfl p hp
  exact cont st8 σ8 own8 s N8 T8 (A8.pc.trans G7.pc.2) ((A8.regs .rbx rfl).trans e1) ((A8.regs .r13 rfl).trans (e3.trans ((ptr_eval (p := p1) _ 2 0 rfl).trans (BitVec.add_zero _))))
    ((T1.keep (O7 (p1, 48) (by simp) hne)).keep (O8 (p1, 48) (by simp))) ((three_of z7 z8 z9).keep (O8 (p2, 48) (by simp))) (V7.keep A8.frame rfl)

set_option maxHeartbeats 1000000 in
/-- The result of `tables`, and the head of the loop. -/
theorem first_d (hpl : Placed peCode k) {own8 : List (BitVec 64 × Nat)} {σ8 : RtState} {st8 : MachineState} {p1 p2 : BitVec 64} {s : TablesShape} (N8 : Now 2936 (s.blocks ++ [(p2, 48), (p1, 48)]) σ8 own8 st8) (T8 : TablesAt st8.data.dmem (fr m0 480) tablesRs s) (hpc : st8.pc = Host.addrOf (k + 3784))
    (e1 : reg st8.data .rbx = 59#64) (e5 : reg st8.data .r13 = p1) (T1 : Three st8.data.dmem p1) (T2 : Three st8.data.dmem p2) (V : Ws m0 st8.data.dmem ([(320, 0), (328, 8), (336, 0), (1712, 3), (1720, p2.toNat), (1728, 3)] ++ [(1264, 3), (1272, p1.toNat), (1280, 3), (88, 59), (136, 49)]))
    (cont : ∀ st' σ'' own'' vP vQ vC tp tc ss, AtH k vP vQ vC tp tc ss σ'' own'' 0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st8 := by
  obtain ⟨⟨t1, t2, t3, t4, t5, -, -⟩, tl, tt⟩ := T8
  rw [tables_six] at t3 t4 tl
  have bt : s.buf.block 104 = [(s.buf.ptr, 104 * s.buf.cap)] := by unfold Buf.block; rw [ite_eq_right (by omega)]
  have mt : (s.buf.ptr, 104 * s.buf.cap) ∈ own8 := N8.mem _ (by unfold TablesShape.blocks; rw [bt]; simp)
  obtain ⟨st0, -⟩ := part_seen H N8.kept (n := 624) mt (by omega) (by omega)
  have e : ∀ i, off (fr m0 480) i = fr m0 (480 + i) := fun i ↦ (fr_add m0 480 i).symm
  rw [e] at t2 t3
  refine go H hpl N8.kept okIter [0, 0, p1, BitVec.ofNat 64 s.buf.cap, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, s.buf.ptr] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact st0) (List.pairwise_singleton _ _) (.inl rfl) N8.reach ⟨e5, e1, trivial⟩
    ⟨word_ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt t1), (congrArg (fun v : BitVec 64 ↦ WordAt st8.data.dmem (fr m0 488) 8 v.toNat) ((ptr_eval (p := s.buf.ptr) _ 1 0 rfl).trans (BitVec.add_zero _))).mpr (ProverAsm.Bus.X64.wordAt_of_usizeAt t2), word_ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt t3), trivial⟩
    rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun st9 G9 k9 ↦ ?_, trivial⟩
  obtain ⟨N9, O9⟩ := N8.walk H G9 k9 rfl rfl
  have f9 : FrSame m0 [(72, 88), (96, 112), (1344, 1352), (1360, 1376)] st8.data.dmem st9.data.dmem := G9.frame.mono rfl
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := G9.regs
  obtain ⟨q1, q2, q3, q4, -⟩ := G9.words
  have hp : (loopXs ⟨3, p1⟩ ⟨3, p2⟩ ⟨0, 8⟩ s.buf.ptr s.buf.cap s.tables 0).Perm (s.blocks ++ [(p2, 48), (p1, 48)]) := by
    rw [List.perm_iff_count]
    intro b
    simp only [loopXs, rest, List.drop_zero, TablesShape.blocks, bt, show VecHdr.block ⟨3, p1⟩ 16 = [(p1, 48)] from rfl, show VecHdr.block ⟨3, p2⟩ 16 = [(p2, 48)] from rfl, show VecHdr.block ⟨0, 8⟩ 16 = [] from rfl, List.count_append, List.count_cons, List.count_nil]
    omega
  have V9 := V.keep (ws := [(320, 0), (328, 8), (336, 0), (1712, 3), (1720, p2.toNat), (1728, 3)] ++ [(1264, 3), (1272, p1.toNat), (1280, 3), (88, 59), (136, 49)]) f9 rfl
  have PL : ∀ p, (p, 48) ∈ [(p2, 48), (p1, 48)] → Three st8.data.dmem p → PList st9.data.dmem ⟨3, p⟩ 3 srcB := fun p hm h ↦ ⟨Nat.le_refl 3, (by decide : 3 < 2 ^ 60), h.keep (O9 (p, 48) (List.mem_append_left _ (List.mem_append_right _ hm)))⟩
  refine cont st9 σ8 own8 ⟨3, p1⟩ ⟨3, p2⟩ ⟨0, 8⟩ s.buf.ptr s.buf.cap s.tables
    ⟨⟨N9.perm hp, ⟨tl, t4⟩, PL p1 (by simp) T1, PL p2 (by simp) T2, ⟨Nat.zero_le _, by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩, ⟨V9 (1264, 3) (by simp), V9 (1272, p1.toNat) (by simp)⟩, ⟨V9 (1712, 3) (by simp), V9 (1720, p2.toNat) (by simp)⟩, ⟨V9 (320, 0) (by simp), V9 (328, 8) (by simp)⟩,
      fun p hp ↦ ?_, fun i hi hi' _ ↦ (tt i hi hi').move ?_ ?_⟩, G9.pc, g1, g4, g2, g5, g3.trans ((ptr_eval (p := s.buf.ptr) _ 1 0 rfl).trans (BitVec.add_zero _))⟩
  · simp only [headWs, loopW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact V9 (1280, 3) (by simp)
    · exact V9 (1728, 3) (by simp)
    · exact V9 (336, 0) (by simp)
    · exact q1
    · exact ofNat_lt (word_lt (ProverAsm.Bus.X64.wordAt_of_usizeAt t1)) ▸ (show WordAt st9.data.dmem (fr m0 80) 8 (BitVec.ofNat 64 s.buf.cap).toNat from q2)
    · exact V9 (88, 59) (by simp)
    · exact V9 (136, 49) (by simp)
    · exact (congrArg (fun v : BitVec 64 ↦ WordAt st9.data.dmem (fr m0 96) 8 v.toNat) ((ptr_eval (p := s.buf.ptr) _ 1 0 rfl).trans (BitVec.add_zero _))).mp q3
    · exact (congrArg (fun v : BitVec 64 ↦ WordAt st9.data.dmem (fr m0 104) 8 v.toNat) (ptr_eval (p := s.buf.ptr) _ 1 624 rfl)).mp q4
  · intro j hj
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [tables_six] at hi
    exact O9 (s.buf.ptr, 104 * s.buf.cap) (List.mem_append_left _ (List.mem_append_left _ (by unfold TablesShape.blocks; rw [bt]; simp))) _ (inRange_lt' (by simp only; omega))
  · rintro q ⟨b, hb, hq⟩
    exact O9 b (List.mem_append_left _ (List.mem_append_left _ (by unfold TablesShape.blocks; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hb⟩)))) q hq

/-- **From 3748 to the head of the loop.** -/
theorem Nw.first (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (N : Now 2936 [] σ' own st) (hpc : st.pc = Host.addrOf (k + 3748)) (w1 : WordAt st.data.dmem (fr m0 1912) 8 59) (w2 : WordAt st.data.dmem (fr m0 1936) 8 59) (w3 : WordAt st.data.dmem (fr m0 1960) 8 49)
    (hpre : ∀ σ' own Xs st, Now 2944 Xs σ' own st → reg st.data .rdi = fr m0 480 → RtPre rt Sr σ' st.data → CallRule st.data → TablesImagePre rt Sr σ' st.data)
    (cont : ∀ st' σ'' own'' vP vQ vC tp tc ss, AtH k vP vQ vC tp tc ss σ'' own'' 0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  first_a H hpl F E N hpc w1 w2 w3 fun _ _ _ _ N1 p1 a1 a2 V1 ↦ first_b H hpl F E N1 p1 a1 a2 V1 fun _ _ _ _ N2 p2 b1 b2 b3 T1 V2 ↦
    first_c H hpl F E N2 p2 b1 b2 b3 T1 V2 hpre fun _ _ _ _ N3 t3 p3 c1 c2 T1 T2 V3 ↦ first_d H hpl N3 t3 p3 c1 c2 T1 T2 V3 cont

end

#guard_axioms Nw.first

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
