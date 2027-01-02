import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.OwnTurn
import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Empty
import ProverAsm.Heavy

/-!
# The owners of the three sides

`owners`: from 4352 the code takes a buffer for each side and writes the owners of its blocks there; the sources are freed, and at 4566 the three `Vec`s are at 1344 of the frame.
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

/-- **The sources and the owners that are written**: each of `os` is a buffer, its first source and its number of owners. -/
structure Hold [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)
    (bp : BitVec 64) (Xs : List (BitVec 64 × Nat)) (os : List (BitVec 64 × Nat × Nat)) (ws : List (Nat × Nat)) (f : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  now : Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 f ((bp, 2672) :: Xs) σ' own st
  all : PList st.data.dmem (allV bp) 167 srcAll
  mine : ∀ t ∈ os, (t.1, 24 * t.2.2) ∈ Xs ∧ OwnL st.data.dmem t.1 t.2.1 t.2.2
  ws : Ws m0 st.data.dmem ws

/-- The owners are kept with their blocks. -/
theorem owns_keep {Xs Xs' : List (BitVec 64 × Nat)} {os : List (BitVec 64 × Nat × Nat)} {d d' : DataMem} (h : ∀ t ∈ os, (t.1, 24 * t.2.2) ∈ Xs ∧ OwnL d t.1 t.2.1 t.2.2) (hx : ∀ b ∈ Xs, b ∈ Xs') (hs : OwnSame Xs d d') : ∀ t ∈ os, (t.1, 24 * t.2.2) ∈ Xs' ∧ OwnL d' t.1 t.2.1 t.2.2 := fun t ht ↦
  ⟨hx _ (h t ht).1, (h t ht).2.keep (Nat.le_refl _) (hs _ (h t ht).1)⟩

section
variable [Host] {dx : DataMem} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Ow" => Ows rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtP" => AtPush (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0)
local notation "AtS" => AtSide (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0)
local notation "Hd" => Hold rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

theorem Hold.keep {bp : BitVec 64} {os : List (BitVec 64 × Nat × Nat)} (L : List (Nat × Nat)) (h : Hd bp Xs os ws f σ' own st) (N : Now f' ((bp, 2672) :: Xs) σ'' own'' st') (o : OwnSame (((bp, 2672) :: Xs) ++ own0) st.data.dmem st'.data.dmem) (hf : FrSame m0 L st.data.dmem st'.data.dmem)
    (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((ws'.map (·.1)).all fun o ↦ clear L o 8 && Nat.ble (o + 8) 2888) = true) : Hd bp Xs os ws' f' σ'' own'' st' :=
  ⟨N, h.all.keep fun b hb ↦ by rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb; rw [List.mem_singleton.mp hb]; exact o _ (by simp),
    owns_keep h.mine (fun _ h ↦ h) fun b hb ↦ o b (List.mem_append_left _ (List.mem_cons_of_mem _ hb)), (h.ws.sub hw).keep hf hc⟩

/-- **The buffer of a side's owners**: a refused allocation, or the buffer. -/
theorem Hold.buf (F : Libs rt S Sr) {bp : BitVec 64} {os : List (BitVec 64 × Nat × Nat)} {n : Nat} (h : Hd bp Xs os ws 2944 σ' own st) (hpc : st.pc = Kraken.label! allocL) (hdi : reg st.data .rdi = BitVec.ofNat 64 n) (hsi : reg st.data .rsi = 8#64) (h0 : 0 < n) (hn : n < 2 ^ 64)
    (hc : ((ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true)
    (cont : ∀ st' σ'' own'', After m0 rw s0 st allocL [] own st' → (reg st'.data .rax = 0 ∧ Host.refuses ∧ KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own'' st'.data ∧ Ws m0 st'.data.dmem ws ∨ reg st'.data .rax ≠ 0 ∧ (reg st'.data .rax).toNat % 8 = 0 ∧
      Now 2936 ((reg st'.data .rax, n) :: (bp, 2672) :: Xs) σ'' own'' st' ∧ PList st'.data.dmem (allV bp) 167 srcAll ∧ (∀ t ∈ os, (t.1, 24 * t.2.2) ∈ Xs ∧ OwnL st'.data.dmem t.1 t.2.1 t.2.2) ∧ Ws m0 st'.data.dmem ws) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  refine h.now.alloc H F.alloc F.hole hSr hpc (by rw [hdi]; exact ofNat_lt hn) (by rw [hsi]; rfl) h0 (fun st' hz why A σ2 K ↦ cont st' σ2 own A (.inl ⟨hz, why, K, h.ws.keep A.frame hc⟩)) fun st' σ2 own2 hz hal N A o ↦ cont st' σ2 own2 A (.inr ⟨hz, hal, N, ?_, ?_, h.ws.keep A.frame hc⟩)
  · exact h.all.keep fun b hb ↦ by rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb; rw [List.mem_singleton.mp hb]; exact o _ (by simp)
  · exact owns_keep h.mine (fun _ h ↦ h) fun b hb ↦ o b (List.mem_append_left _ (List.mem_cons_of_mem _ hb))

/-- The owners of a side are complete. -/
theorem Ows.done {bp q : BitVec 64} {os : List (BitVec 64 × Nat × Nat)} {o n : Nat} (h : Ow dx Xs bp q o (24 * n) n f σ' own ws st) (hm : ∀ t ∈ os, (t.1, 24 * t.2.2) ∈ Xs ∧ OwnL dx t.1 t.2.1 t.2.2) : Hd bp ((q, 24 * n) :: Xs) ((q, o, n) :: os) ws f σ' own st :=
  ⟨h.now.perm (List.Perm.swap _ _ _), h.all, fun t ht ↦ by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨List.mem_cons_self, h.mine⟩
    · exact owns_keep hm (fun _ h ↦ List.mem_cons_of_mem _ h) h.same t ht, h.ws⟩

/-- **The push side's owners**: from 4352 to 4417. -/
theorem Hold.one (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) {bp : BitVec 64} (h : Hd bp [] [] [(144, 167), (72, 59), (88, 59), (136, 49)] 2936 σ' own st) (hpc : st.pc = Host.addrOf (k + 4352)) (r1 : reg st.data .r12 = 167#64) (r2 : reg st.data .r14 = bp)
    (cont : ∀ st' σ'' own'' q0, q0.toNat % 8 = 0 → Hd bp [(q0, 1416)] [(q0, 0, 59)] [(80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] 2936 σ'' own'' st' → st'.pc = Host.addrOf (k + 4417) → reg st'.data .rax = q0 → reg st'.data .r9 = 59#64 → reg st'.data .r10 = 8#64 → reg st'.data .r13 = bp + BitVec.ofNat 64 2672 → reg st'.data .r14 = bp + BitVec.ofNat 64 944 → reg st'.data .r15 = 59#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  have mb : (bp, 2672) ∈ own := N.mem _ (by simp)
  have b0 : ∀ E : Env, E.regions[1]? = some (bp, 2672) → (Sym.ptr 1 0).eval E = bp := fun E h ↦ (ptr_eval (p := bp) _ 1 0 (Env.base_eq h)).trans (BitVec.add_zero _)
  refine go H hpl N.kept okOwn1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, bp] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H N.kept mb) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2.trans (b0 _ rfl).symm, trivial⟩ ⟨word_ofNat (h.ws (72, 59) (by simp)), trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have h1 := h.keep H [(80, 88)] (ws' := [(144, 167), (72, 59), (88, 59), (136, 49)]) N1 O1 (G.frame.mono rfl) (fun _ h ↦ h) rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := G.regs
  replace h1 : Hd bp [] [] [(80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] _ σ' own st1 := { h1 with ws := Ws.cons ((congrArg (fun v : BitVec 64 ↦ WordAt st1.data.dmem (fr m0 80) 8 v.toNat) (b0 _ rfl)).mp G.words.1) h1.ws }
  have a6' := a6.trans (ptr_eval (p := bp) _ 1 2672 rfl)
  have a7' := a7.trans (b0 _ rfl)
  refine h1.buf H F G.pc.1 (n := 1416) a4 a3 (by omega) (by omega) rfl fun st2 σ2 own2 A2 hh ↦ ?_
  have s1 := (A2.regs .rbx rfl).trans a1
  have s2 := (A2.regs .rbp rfl).trans a2
  have s3 := (A2.regs .r12 rfl).trans a5
  have s4 := (A2.regs .r13 rfl).trans a6'
  have s5 := (A2.regs .r14 rfl).trans a7'
  have s6 := (A2.regs .r15 rfl).trans a8
  rcases hh with ⟨hz, why, K, V⟩ | ⟨hz, hal, N2, PA, OM, V⟩
  · refine go H hpl K okOwn1' [reg st2.data .rax, bp, bp + BitVec.ofNat 64 2672] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st2) (.refl _) ⟨rfl, s1, s6, s3, s5, s2, s4, trivial⟩ ⟨word_ofNat (V (72, 59) (by simp)), trivial⟩ rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
      ⟨fun st3 G3 _ ↦ absurd hz ((nz_iff G3.conds.1).mp rfl), fun st3 G3 _ ↦ E.refused (c := (allocL, 4371)) (by simp) A2 G.pc.2 hz G3.reach (.inl ⟨G3.pc.1, by rw [G3.regs.1]; exact (by decide : (8#64 : BitVec 64) ≠ 0), why⟩), trivial⟩
  generalize hq : reg st2.data .rax = q0 at *
  refine go H hpl N2.kept okOwn1' [q0, bp, bp + BitVec.ofNat 64 2672] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N2.reach ⟨hq, s1, s6, s3, s5, s2, s4, trivial⟩ ⟨word_ofNat (V (72, 59) (by simp)), trivial⟩ rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
    ⟨fun st3 G3 k3 ↦ ?_, fun st3 G3 _ ↦ absurd ((nz_iff G3.conds.1).mpr hz) (by decide), trivial⟩
  obtain ⟨N3, O3⟩ := N2.walk H G3 k3 rfl rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, -⟩ := G3.regs
  refine push_from H hpl Ro hB (dx := st3.data.dmem) (Xs := []) (bp := bp) (q := q0) (ws := [(80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)]) rfl (fun st4 A4 p4 ↦ cont st4 σ2 own2 q0 hal (A4.ow.done H (n := 59) fun _ h ↦ absurd h List.not_mem_nil) p4 A4.rax A4.r9 A4.r10 A4.r13 A4.r14 A4.r15) 58 0 st3 rfl
    ⟨⟨N3, PA.keep fun b hb ↦ by rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb; rw [List.mem_singleton.mp hb]; exact O3 _ (by simp), fun _ h ↦ absurd h (Nat.not_lt_zero _), V.keep (L := []) (G3.frame.mono rfl) rfl, fun _ h ↦ absurd h List.not_mem_nil⟩,
      c1, c2.trans ((bv_add64 _ _).trans (by rw [show q0 + BitVec.ofNat 64 (24 * 0) = q0 from BitVec.add_zero _]; rfl)), c3, c5, c6, c7, c8, c9.trans (BitVec.add_zero _).symm, c10, c4⟩ G3.pc

/-- **The pull side's owners**: from 4417 to 4482. -/
theorem Hold.two (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) {bp q0 : BitVec 64} (h : Hd bp [(q0, 1416)] [(q0, 0, 59)] [(80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] 2936 σ' own st) (hpc : st.pc = Host.addrOf (k + 4417)) (r1 : reg st.data .rax = q0) (r2 : reg st.data .r9 = 59#64) (r3 : reg st.data .r10 = 8#64) (r4 : reg st.data .r13 = bp + BitVec.ofNat 64 2672) (r5 : reg st.data .r14 = bp + BitVec.ofNat 64 944) (r6 : reg st.data .r15 = 59#64)
    (cont : ∀ st' σ'' own'' q1, q1.toNat % 8 = 0 → Hd bp [(q1, 1416), (q0, 1416)] [(q1, 59, 59), (q0, 0, 59)] [(480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] 2936 σ'' own'' st' → st'.pc = Host.addrOf (k + 4482) → reg st'.data .rax = q1 → reg st'.data .rbp = 59#64 → reg st'.data .r12 = 49#64 → reg st'.data .r13 = bp + BitVec.ofNat 64 2672 → reg st'.data .r14 = bp + BitVec.ofNat 64 1888 → reg st'.data .r15 = 59#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  have mb : (bp, 2672) ∈ own := N.mem _ (by simp)
  refine go H hpl N.kept okOwn2 [q0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, bp] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H N.kept mb) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, r4.trans (by exact (ptr_eval (p := bp) _ 1 2672 rfl).symm), r5.trans (by exact (ptr_eval (p := bp) _ 1 944 rfl).symm), r6, trivial⟩ ⟨word_ofNat (h.ws (88, 59) (by simp)), word_ofNat (h.ws (136, 49) (by simp)), trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have h1 := h.keep H [(480, 504)] (ws' := [(80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)]) N1 O1 (G.frame.mono rfl) (fun _ h ↦ h) rfl
  replace h1 : Hd bp [(q0, 1416)] [(q0, 0, 59)] [(480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] _ σ' own st1 := { h1 with ws := Ws.cons G.words.1 (Ws.cons G.words.2.1 (Ws.cons G.words.2.2.1 h1.ws)) }
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := G.regs
  have a6' := a6.trans (ptr_eval (p := bp) _ 1 2672 rfl)
  have a7' := a7.trans (ptr_eval (p := bp) _ 1 944 rfl)
  refine h1.buf H F G.pc.1 (n := 1416) a4 a3 (by omega) (by omega) rfl fun st2 σ2 own2 A2 hh ↦ ?_
  have s1 := (A2.regs .rbx rfl).trans a1
  have s2 := (A2.regs .rbp rfl).trans a2
  have s3 := (A2.regs .r12 rfl).trans a5
  have s4 := (A2.regs .r13 rfl).trans a6'
  have s5 := (A2.regs .r14 rfl).trans a7'
  have s6 := (A2.regs .r15 rfl).trans a8
  rcases hh with ⟨hz, why, K, V⟩ | ⟨hz, hal, N2, PA, OM, V⟩
  · refine go H hpl K okOwn2' [reg st2.data .rax, bp + BitVec.ofNat 64 2672, bp + BitVec.ofNat 64 944] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st2) (.refl _) ⟨rfl, s1, s2, s3, s4, s5, s6, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
      ⟨fun st3 G3 _ ↦ absurd hz ((nz_iff G3.conds.1).mp rfl), fun st3 G3 _ ↦ E.refused (c := (allocL, 4439)) (by simp) A2 G.pc.2 hz G3.reach (.inl ⟨G3.pc.1, by rw [G3.regs.1]; exact (by decide : (8#64 : BitVec 64) ≠ 0), why⟩), trivial⟩
  generalize hq : reg st2.data .rax = q1 at *
  refine go H hpl N2.kept okOwn2' [q1, bp + BitVec.ofNat 64 2672, bp + BitVec.ofNat 64 944] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N2.reach ⟨hq, s1, s2, s3, s4, s5, s6, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
    ⟨fun st3 G3 k3 ↦ ?_, fun st3 G3 _ ↦ absurd ((nz_iff G3.conds.1).mpr hz) (by decide), trivial⟩
  obtain ⟨N3, O3⟩ := N2.walk H G3 k3 rfl rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := G3.regs
  have OM3 := owns_keep OM (fun _ h ↦ h) fun b hb ↦ O3 b (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
  refine side_from H hpl Ro hB (s := 1) (by simp) (dx := st3.data.dmem) (Xs := [(q0, 1416)]) (bp := bp) (q := q1) (ws := [(480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)]) rfl (fun st4 A4 p4 ↦ cont st4 σ2 own2 q1 hal (Ows.done H (n := 59) A4.ow OM3) p4 A4.rax A4.rbp A4.r12 A4.r13 A4.r14 A4.r15) 58 0 st3 rfl
    ⟨⟨N3, PA.keep fun b hb ↦ by rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb; rw [List.mem_singleton.mp hb]; exact O3 _ (by simp), fun _ h ↦ absurd h (Nat.not_lt_zero _), V.keep (L := []) (G3.frame.mono rfl) rfl, fun _ _ _ _ ↦ rfl⟩,
      c1, c3.trans ((bv_add64 _ _).trans (by rw [show q1 + BitVec.ofNat 64 (24 * 0) = q1 from BitVec.add_zero _]; rfl)), c2, c4, c5, c6, c7, c8⟩ G3.pc

/-- **The count side's owners**: from 4482 to 4547. -/
theorem Hold.three (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)]) (hB : BytesAt m0.dmem (addrOf basesL) basesB) {bp q0 q1 : BitVec 64} (h : Hd bp [(q1, 1416), (q0, 1416)] [(q1, 59, 59), (q0, 0, 59)] [(480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] 2936 σ' own st) (hpc : st.pc = Host.addrOf (k + 4482)) (r1 : reg st.data .rax = q1) (r2 : reg st.data .rbp = 59#64) (r3 : reg st.data .r12 = 49#64) (r4 : reg st.data .r13 = bp + BitVec.ofNat 64 2672) (r5 : reg st.data .r14 = bp + BitVec.ofNat 64 1888) (r6 : reg st.data .r15 = 59#64)
    (cont : ∀ st' σ'' own'' q2, q2.toNat % 8 = 0 → Hd bp [(q2, 1176), (q1, 1416), (q0, 1416)] [(q2, 118, 49), (q1, 59, 59), (q0, 0, 59)] [(504, 59), (512, q1.toNat), (520, 59), (480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] 2936 σ'' own'' st' → st'.pc = Host.addrOf (k + 4547) → reg st'.data .rax = q2 → reg st'.data .r12 = 49#64 → reg st'.data .r15 = 49#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := h.now
  have mb : (bp, 2672) ∈ own := N.mem _ (by simp)
  refine go H hpl N.kept okOwn3 [q1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, bp] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact own_seen H N.kept mb) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, r4.trans (by exact (ptr_eval (p := bp) _ 1 2672 rfl).symm), r5.trans (by exact (ptr_eval (p := bp) _ 1 1888 rfl).symm), r6, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have h1 := h.keep H [(504, 528)] (ws' := [(480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)]) N1 O1 (G.frame.mono rfl) (fun _ h ↦ h) rfl
  replace h1 : Hd bp [(q1, 1416), (q0, 1416)] [(q1, 59, 59), (q0, 0, 59)] [(504, 59), (512, q1.toNat), (520, 59), (480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)] _ σ' own st1 := { h1 with ws := Ws.cons G.words.1 (Ws.cons G.words.2.1 (Ws.cons G.words.2.2.1 h1.ws)) }
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := G.regs
  have a6' := a6.trans (ptr_eval (p := bp) _ 1 2672 rfl)
  have a7' := a7.trans (ptr_eval (p := bp) _ 1 1888 rfl)
  refine h1.buf H F G.pc.1 (n := 1176) a4 a3 (by omega) (by omega) rfl fun st2 σ2 own2 A2 hh ↦ ?_
  have s1 := (A2.regs .rbx rfl).trans a1
  have s2 := (A2.regs .rbp rfl).trans a2
  have s3 := (A2.regs .r12 rfl).trans a5
  have s4 := (A2.regs .r13 rfl).trans a6'
  have s5 := (A2.regs .r14 rfl).trans a7'
  have s6 := (A2.regs .r15 rfl).trans a8
  rcases hh with ⟨hz, why, K, V⟩ | ⟨hz, hal, N2, PA, OM, V⟩
  · refine go H hpl K okOwn3' [reg st2.data .rax, bp + BitVec.ofNat 64 2672, bp + BitVec.ofNat 64 1888] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st2) (.refl _) ⟨rfl, s1, s2, s3, s4, s5, s6, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
      ⟨fun st3 G3 _ ↦ absurd hz ((nz_iff G3.conds.1).mp rfl), fun st3 G3 _ ↦ E.refused (c := (allocL, 4503)) (by simp) A2 G.pc.2 hz G3.reach (.inl ⟨G3.pc.1, by rw [G3.regs.1]; exact (by decide : (8#64 : BitVec 64) ≠ 0), why⟩), trivial⟩
  generalize hq : reg st2.data .rax = q2 at *
  refine go H hpl N2.kept okOwn3' [q2, bp + BitVec.ofNat 64 2672, bp + BitVec.ofNat 64 1888] 0 rfl rfl (A2.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N2.reach ⟨hq, s1, s2, s3, s4, s5, s6, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
    ⟨fun st3 G3 k3 ↦ ?_, fun st3 G3 _ ↦ absurd ((nz_iff G3.conds.1).mpr hz) (by decide), trivial⟩
  obtain ⟨N3, O3⟩ := N2.walk H G3 k3 rfl rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := G3.regs
  have OM3 := owns_keep OM (fun _ h ↦ h) fun b hb ↦ O3 b (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
  refine side_from H hpl Ro hB (s := 2) (by simp) (dx := st3.data.dmem) (Xs := [(q1, 1416), (q0, 1416)]) (bp := bp) (q := q2) (ws := [(504, 59), (512, q1.toNat), (520, 59), (480, 59), (488, q0.toNat), (496, 59), (80, bp.toNat), (144, 167), (72, 59), (88, 59), (136, 49)]) rfl (fun st4 A4 p4 ↦ cont st4 σ2 own2 q2 hal (Ows.done H (n := 49) A4.ow OM3) p4 A4.rax A4.r12 A4.r15) 48 0 st3 rfl
    ⟨⟨N3, PA.keep fun b hb ↦ by rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb; rw [List.mem_singleton.mp hb]; exact O3 _ (by simp), fun _ h ↦ absurd h (Nat.not_lt_zero _), V.keep (L := []) (G3.frame.mono rfl) rfl, fun _ _ _ _ ↦ rfl⟩,
      c1, c3.trans ((bv_add64 _ _).trans (by rw [show q2 + BitVec.ofNat 64 (24 * 0) = q2 from BitVec.add_zero _]; rfl)), c2, c4, c5, c6, c7, c8⟩ G3.pc

end

#guard_axioms Hold.one
#guard_axioms Hold.two
#guard_axioms Hold.three

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
