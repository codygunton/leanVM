import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Sources
import ProverAsm.Heavy

/-!
# The three sides in one list: the copies

`Loop.sources`: from 4234 the code copies the three lists of sources into one buffer of 167 pairs, and frees the lists. At 4352 that buffer is the one block of the stretch.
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

theorem lb_block {v : VecHdr} {n : Nat} (h0 : 0 < n) (h : n ≤ v.cap.toNat) : v.block 16 = [lb v] := block_cap h0 h

/-- The list of all sources, and its buffer. -/
abbrev allV (bp : BitVec 64) : VecHdr := ⟨167, bp⟩

/-- Words of a list that are in `ws`. -/
theorem Ws.at {d : DataMem} {ws : List (Nat × Nat)} (h : Ws m0 d ws) {o v : Nat} (hm : (o, v) ∈ ws) : WordAt d (fr m0 o) 8 (BitVec.ofNat 64 v).toNat := word_ofNat (h (o, v) hm)

/-- A zero capacity is no capacity of a list with a pair. -/
theorem no_false {E : Env} {c : Sym} {x : BitVec 64} (h : (no c).eval E = true) (hc : c.eval E = x) (hx : 0 < x.toNat) : False := by
  have := congrArg BitVec.toNat ((isE_iff h).mp rfl)
  rw [hc] at this
  have e : ((BusInputs.L 0).eval E).toNat = 0 := rfl
  omega

/-- The words while the lists are copied. -/
abbrev copyWs (vP vQ vC : VecHdr) (bp : BitVec 64) : List (Nat × Nat) := [(480, 167), (488, bp.toNat)] ++ moveWs vP vQ vC

/-- **The three lists while they are copied**: the buffer `bp` has the first `n` of all sources. -/
structure Cpy (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)
    (vP vQ vC : VecHdr) (bp : BitVec 64) (n f : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (st : MachineState) : Prop where
  src : Srcs rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 vP vQ vC f σ' own [(bp, 2672)] ws st
  all : PList st.data.dmem (allV bp) n srcAll

local notation "Cp" => Cpy rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- After a walk that writes the frame outside the words that it keeps. -/
theorem Cpy.walk {bp : BitVec 64} {n : Nat} (L : List (Nat × Nat)) (h : Cp vP vQ vC bp n 2936 σ' own ws st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st') (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st'.data)
    (hl : (e.lim.all fun p ↦ Nat.beq p.1 0) = true) (hr : inRun (frOf e.lim) = true) (hL : FrSame m0 L st.data.dmem st'.data.dmem) (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((ws'.map (·.1)).all fun o ↦ clear L o 8 && Nat.ble (o + 8) 2888) = true) : Cp vP vQ vC bp n f σ' own ws' st' := by
  obtain ⟨N1, o1⟩ := h.src.now.walk H G hk hl hr
  have O : ∀ b ∈ (bp, 2672) :: [lb vP, lb vQ, lb vC], ∀ q, InRange b.1 b.2 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun b hb ↦ o1 b (List.mem_append_left _ hb)
  have hP := h.src.P.room
  have hQ := h.src.Q.room
  have hC := h.src.C.room
  refine ⟨⟨N1, h.src.P.keep ?_, h.src.Q.keep ?_, h.src.C.keep ?_, (h.src.ws.sub hw).keep hL hc⟩, h.all.keep fun b hb ↦ O b (by rw [show VecHdr.block (allV bp) 16 = [(bp, 2672)] from rfl] at hb; simp [List.mem_singleton.mp hb])⟩
  · rw [lb_block (by omega) hP]; exact fun b hb ↦ O b (by simp [List.mem_singleton.mp hb])
  · rw [lb_block (by omega) hQ]; exact fun b hb ↦ O b (by simp [List.mem_singleton.mp hb])
  · rw [lb_block (by omega) hC]; exact fun b hb ↦ O b (by simp [List.mem_singleton.mp hb])

theorem Cpy.add {bp : BitVec 64} {n f : Nat} (h : Cp vP vQ vC bp n f σ' own ws st) (hw : Ws m0 st.data.dmem ws') : Cp vP vQ vC bp n f σ' own (ws' ++ ws) st :=
  ⟨⟨h.src.now, h.src.P, h.src.Q, h.src.C, fun p hp ↦ (List.mem_append.mp hp).elim (hw p) (h.src.ws p)⟩, h.all⟩

/-- **The copy of one list** `v` of `n` sources behind the first `o`. -/
theorem Cpy.copy (F : Libs rt S Sr) {bp : BitVec 64} {o n : Nat} {v : VecHdr} {src : List Nat} (h : Cp vP vQ vC bp o 2944 σ' own ws st) (hv : lb v ∈ [lb vP, lb vQ, lb vC]) (hs : PList st.data.dmem v n src) (h0 : 0 < n) (ho : o + n ≤ 167) (he : ∀ j < n, srcAll.getD (o + j) 0 = src.getD j 0)
    (hpc : st.pc = Kraken.label! "memcpy") (hdi : reg st.data .rdi = bp + BitVec.ofNat 64 (16 * o)) (hsi : reg st.data .rsi = v.ptr) (hdx : reg st.data .rdx = BitVec.ofNat 64 (16 * n)) (hc : ((ws.map (·.1)).all fun o ↦ clear [] o 8 && Nat.ble (o + 8) 2888) = true)
    (cont : ∀ st', Cp vP vQ vC bp (o + n) 2936 σ' own ws st' → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have N := h.src.now
  have hr := hs.room
  have hne : (bp, 2672) ≠ lb v := fun e ↦ (List.nodup_cons.mp N.nd).1 (by rw [e]; exact List.mem_append_left _ hv)
  refine N.copy H F.copy hSr hpc (b := (bp, 2672)) (b' := lb v) (by simp) (List.mem_cons_of_mem _ hv) hne (o := 16 * o) (n := 16 * n) (by omega) (by simp only; omega) (by simp only; omega) hdi hsi (by rw [hdx]; exact ofNat_lt (by omega)) fun st' N' A hb hk hr' ↦ ?_
  have O : ∀ b ∈ [lb vP, lb vQ, lb vC], ∀ q, InRange b.1 b.2 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun b hb ↦ hk b (List.mem_append_left _ (List.mem_cons_of_mem _ hb)) fun e ↦ (List.nodup_cons.mp N.nd).1 (by rw [← e]; exact List.mem_append_left _ hb)
  have hP := h.src.P.room
  have hQ := h.src.Q.room
  have hC := h.src.C.room
  refine cont st' ⟨⟨N', h.src.P.keep ?_, h.src.Q.keep ?_, h.src.C.keep ?_, h.src.ws.keep A.frame hc⟩, h.all.fill ho (fun j hj ↦ ?_) fun i hi ↦ hr' i (by simp only; omega) (.inl hi)⟩ A.pc A.regs
  · rw [lb_block (by omega) hP]; exact fun b hb ↦ O b (by simp [List.mem_singleton.mp hb])
  · rw [lb_block (by omega) hQ]; exact fun b hb ↦ O b (by simp [List.mem_singleton.mp hb])
  · rw [lb_block (by omega) hC]; exact fun b hb ↦ O b (by simp [List.mem_singleton.mp hb])
  · rw [he j hj]
    refine word_move (hs.vals j hj) fun i hi ↦ ?_
    have := hb (16 * j + i) (by omega)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rw [show 16 * (o + j) + i = 16 * o + (16 * j + i) by omega]
    exact this

/-- **The buffer of all sources is taken**, from 4234 to 4271. -/
theorem Srcs.start (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (Z : Srcs rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 vP vQ vC 2936 σ' own [] (listWs vP vQ vC) st) (hpc : st.pc = Host.addrOf (k + 4234)) (r1 : reg st.data .rbp = 59#64) (r2 : reg st.data .r14 = 59#64)
    (wb : WordAt st.data.dmem (fr m0 920) 8 9223372036854775800)
    (cont : ∀ st' σ'' own'' bp, MallocAligned 2672 bp → Cp vP vQ vC bp 0 2936 σ'' own'' (moveWs vP vQ vC) st' → st'.pc = Host.addrOf (k + 4271) → reg st'.data .rax = bp → bp ≠ 0 → reg st'.data .rbp = 59#64 → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 2672#64 → reg st'.data .r15 = 167#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have N := Z.now
  have V := Z.ws
  refine go H hpl N.kept okAll [vP.cap, vP.ptr, vQ.cap, vQ.ptr, vC.cap, vC.ptr, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "malloc"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, trivial⟩
    ⟨V (1264, vP.cap.toNat) (by simp), V (1272, vP.ptr.toNat) (by simp), V (1712, vQ.cap.toNat) (by simp), V (1720, vQ.ptr.toNat) (by simp), V (320, vC.cap.toNat) (by simp), V (328, vC.ptr.toNat) (by simp), V (336, 49) (by simp), wb, got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial, trivial⟩ rfl
    ⟨fun st1 G k1 ↦ ?_, fun st1 G k1 ↦ absurd (fits_eval G.conds.1) (by decide), trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  have f1 : FrSame m0 [(96, 128), (144, 152), (160, 168), (192, 200)] st.data.dmem st1.data.dmem := G.frame.mono rfl
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := G.regs
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, -⟩ := G.words
  have V1 : Ws m0 st1.data.dmem (moveWs vP vQ vC) := fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact y1
    · exact y2
    · exact y3
    · exact y4
    · exact y5
    · exact y6
    · exact y7
    · exact f1.word rfl (by omega) (V (72, 59) (by simp))
    · exact f1.word rfl (by omega) (V (88, 59) (by simp))
    · exact f1.word rfl (by omega) (V (136, 49) (by simp))
  refine N1.malloc H (n := 2672) F.malloc hSr G.pc.1 (congrArg BitVec.toNat a3) (by omega) (fun st2 hz why A2 σ2 K2 ↦ ?_) fun st2 σ2 own2 hz hal N2 A2 O2 ↦ ?_
  · have V2 := V1.keep (L := []) (A2.frame.mono rfl) rfl
    refine go H hpl K2 okCpy1 [vP.cap, vP.ptr, vQ.cap, vQ.ptr, vC.cap, vC.ptr, reg st2.data .rax, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "memcpy"] 0 rfl rfl (A2.pc.trans G.pc.2) (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H K2 (by decide)) (List.pairwise_singleton _ _) (.inl rfl) (s0 := st2) (.refl _)
      ⟨(A2.regs .rbp rfl).trans a2, (A2.regs .rbx rfl).trans a1, (A2.regs .r12 rfl).trans a4, (A2.regs .r15 rfl).trans a5, rfl, trivial⟩
      ⟨V2 (160, vP.cap.toNat) (by simp), V2 (96, vP.ptr.toNat) (by simp), V2 (112, vQ.cap.toNat) (by simp), V2 (104, vQ.ptr.toNat) (by simp), V2 (192, vC.cap.toNat) (by simp), V2 (120, vC.ptr.toNat) (by simp), V2 (144, 59) (by simp), got_word H K2 (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial, trivial⟩ rfl
      ⟨fun st3 G3 _ ↦ absurd hz ((nz_iff G3.conds.1).mp rfl), fun st3 G3 k3 ↦ ?_, trivial⟩
    refine go H hpl k3 okErr [] 0 rfl rfl G3.pc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) G3.reach ⟨G3.regs.1, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl
      ⟨fun st4 G4 _ ↦ E.refused (c := ("malloc", 4271)) (by simp) A2 G.pc.2 hz G4.reach (.inl ⟨G4.pc.1, by rw [G4.regs.1]; exact (by decide : (8#64 : BitVec 64) ≠ 0), why⟩), trivial⟩
  have O : ∀ v, lb v ∈ [lb vP, lb vQ, lb vC] → OwnSame [lb v] st.data.dmem st2.data.dmem := fun v hv b hb q hq ↦ by
    rw [List.mem_singleton.mp hb] at hq
    exact (O2 _ (List.mem_append_left _ hv) q hq).trans (O1 _ (List.mem_append_left _ hv) q hq)
  refine cont st2 σ2 own2 _ hal ⟨⟨N2, Z.P.keep ?_, Z.Q.keep ?_, Z.C.keep ?_, V1.keep (L := []) (A2.frame.mono rfl) rfl⟩, ⟨Nat.zero_le _, by show 167 < 2 ^ 60; decide, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩⟩ (A2.pc.trans G.pc.2) rfl hz ((A2.regs .rbp rfl).trans a2) ((A2.regs .rbx rfl).trans a1) ((A2.regs .r12 rfl).trans a4) ((A2.regs .r15 rfl).trans a5)
  · rw [lb_block (by omega) Z.P.room]; exact O vP (by simp)
  · rw [lb_block (by omega) Z.Q.room]; exact O vQ (by simp)
  · rw [lb_block (by omega) Z.C.room]; exact O vC (by simp)

/-- From 4271 to 4299: a list is copied. -/
theorem Cpy.one (hpl : Placed peCode k) (F : Libs rt S Sr) {bp : BitVec 64} (Z : Cp vP vQ vC bp 0 2936 σ' own (moveWs vP vQ vC) st) (hpc : st.pc = Host.addrOf (k + 4271)) (hz : bp ≠ 0) (r0 : reg st.data .rax = bp) (r1 : reg st.data .rbp = 59#64) (r2 : reg st.data .rbx = 49#64) (r3 : reg st.data .r12 = 2672#64) (r4 : reg st.data .r15 = 167#64)
    (cont : ∀ st', Cp vP vQ vC bp 59 2936 σ' own (copyWs vP vQ vC bp) st' → st'.pc = Host.addrOf (k + 4299) → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 0 → reg st'.data .r14 = 59#64 → reg st'.data .r15 = 167#64 → reg st'.data .r13 = bp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := Z.src.now
  have V := Z.src.ws
  refine go H hpl N.kept okCpy1 [vP.cap, vP.ptr, vQ.cap, vQ.ptr, vC.cap, vC.ptr, bp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "memcpy"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, r4, r0, trivial⟩
    ⟨V (160, vP.cap.toNat) (by simp), V (96, vP.ptr.toNat) (by simp), V (112, vQ.cap.toNat) (by simp), V (104, vQ.ptr.toNat) (by simp), V (192, vC.cap.toNat) (by simp), V (120, vC.ptr.toNat) (by simp), V (144, 59) (by simp), got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, fun st1 G _ ↦ absurd ((nz_iff G.conds.1).mpr hz) (by decide), trivial⟩
  have Z1 := Z.walk H [(480, 504)] (ws' := moveWs vP vQ vC) G k1 rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl
  replace Z1 := Z1.add H (ws' := [(480, 167), (488, bp.toNat)]) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact G.words.1
    · exact G.words.2.1
  obtain ⟨gd, g1, gs, gt, g2, g3, g4, g5, -⟩ := G.regs
  refine Z1.copy H F (v := vP) (n := 59) (by simp) Z1.src.P (by omega) (by omega) (fun j hj ↦ by rw [Nat.zero_add]; exact (srcAll_at.2.1 j hj).1) G.pc.1 (gt.trans (by rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl)) gs gd rfl fun st2 Z2 p2 r2 ↦ ?_
  exact cont st2 Z2 (p2.trans G.pc.2) ((r2 .rbx rfl).trans g1) ((r2 .r12 rfl).trans g2) ((r2 .r14 rfl).trans g4) ((r2 .r15 rfl).trans g5) ((r2 .r13 rfl).trans g3)

/-- From 4299 to 4317: a list is copied. -/
theorem Cpy.two (hpl : Placed peCode k) (F : Libs rt S Sr) {bp : BitVec 64} (Z : Cp vP vQ vC bp 59 2936 σ' own (copyWs vP vQ vC bp) st) (hpc : st.pc = Host.addrOf (k + 4299)) (r1 : reg st.data .rbx = 49#64) (r2 : reg st.data .r12 = 0) (r3 : reg st.data .r14 = 59#64) (r4 : reg st.data .r15 = 167#64) (r5 : reg st.data .r13 = bp)
    (cont : ∀ st', Cp vP vQ vC bp 118 2936 σ' own (copyWs vP vQ vC bp) st' → st'.pc = Host.addrOf (k + 4317) → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 59#64 → reg st'.data .r14 = 59#64 → reg st'.data .r15 = 167#64 → reg st'.data .r13 = bp → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := Z.src.now
  have V := Z.src.ws
  refine go H hpl N.kept okCpy2 [vP.cap, vP.ptr, vQ.cap, vQ.ptr, vC.cap, vC.ptr, bp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "memcpy"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, r4, r5, trivial⟩
    ⟨V (160, vP.cap.toNat) (by simp), V (96, vP.ptr.toNat) (by simp), V (112, vQ.cap.toNat) (by simp), V (104, vQ.ptr.toNat) (by simp), V (192, vC.cap.toNat) (by simp), V (120, vC.ptr.toNat) (by simp), V (144, 59) (by simp), got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  have Z1 := Z.walk H [(496, 504)] (ws' := copyWs vP vQ vC bp) G k1 rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl
  obtain ⟨gd, g1, gs, gt, g2, g3, g4, g5, -⟩ := G.regs
  refine Z1.copy H F (v := vQ) (n := 59) (by simp) Z1.src.Q (by omega) (by omega) (fun j hj ↦ (srcAll_at.2.1 j hj).2) G.pc.1 (gt.trans (bv_add64 _ _)) gs gd rfl fun st2 Z2 p2 r2 ↦ ?_
  exact cont st2 Z2 (p2.trans G.pc.2) ((r2 .rbx rfl).trans g1) ((r2 .r12 rfl).trans g2) ((r2 .r14 rfl).trans g4) ((r2 .r15 rfl).trans g5) ((r2 .r13 rfl).trans g3)

/-- From 4317 to 4333: a list is copied. -/
theorem Cpy.three (hpl : Placed peCode k) (F : Libs rt S Sr) {bp : BitVec 64} (Z : Cp vP vQ vC bp 118 2936 σ' own (copyWs vP vQ vC bp) st) (hpc : st.pc = Host.addrOf (k + 4317)) (r1 : reg st.data .rbx = 49#64) (r2 : reg st.data .r12 = 59#64) (r3 : reg st.data .r14 = 59#64) (r4 : reg st.data .r15 = 167#64) (r5 : reg st.data .r13 = bp)
    (cont : ∀ st', Cp vP vQ vC bp 167 2936 σ' own (copyWs vP vQ vC bp) st' → st'.pc = Host.addrOf (k + 4333) → reg st'.data .rbx = 49#64 → reg st'.data .r12 = 118#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := Z.src.now
  have V := Z.src.ws
  refine go H hpl N.kept okCpy3 [vP.cap, vP.ptr, vQ.cap, vQ.ptr, vC.cap, vC.ptr, bp, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "memcpy"] 0 rfl rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N.reach ⟨r1, r2, r3, r4, r5, trivial⟩
    ⟨V (160, vP.cap.toNat) (by simp), V (96, vP.ptr.toNat) (by simp), V (112, vQ.cap.toNat) (by simp), V (104, vQ.ptr.toNat) (by simp), V (192, vC.cap.toNat) (by simp), V (120, vC.ptr.toNat) (by simp), V (144, 59) (by simp), got_word H N.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  have Z1 := Z.walk H [(496, 504)] (ws' := copyWs vP vQ vC bp) G k1 rfl rfl (G.frame.mono rfl) (fun _ h ↦ h) rfl
  obtain ⟨gd, g1, gs, gt, g2, g3, -⟩ := G.regs
  refine Z1.copy H F (v := vC) (n := 49) (by simp) Z1.src.C (by omega) (by omega) (fun j hj ↦ srcAll_at.2.2 j hj) G.pc.1 (gt.trans (bv_add64 _ _)) gs gd rfl fun st2 Z2 p2 r2 ↦ ?_
  exact cont st2 Z2 (p2.trans G.pc.2) ((r2 .rbx rfl).trans g1) ((r2 .r12 rfl).trans g2)


end

#guard_axioms Srcs.start
#guard_axioms Cpy.three

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
