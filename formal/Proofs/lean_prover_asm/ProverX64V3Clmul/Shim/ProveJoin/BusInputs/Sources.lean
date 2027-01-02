import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.First
import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Empty
import ProverAsm.Heavy
import Elf.X64.Sym.ReplaceLow

/-!
# The three sides in one list

`Loop.sources`: from 4221, after the last table, the code frees the tables' buffer, and copies the three lists of sources into one buffer of 167 pairs; the lists are freed. At 4352 that buffer is the one block of the stretch.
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

/-- The sources of the three sides' blocks, in one list. -/
def srcAll : List Nat := srcB ++ (srcB ++ srcC)

theorem srcAll_at : srcAll.length = 167 ∧ (∀ j < 59, srcAll.getD j 0 = srcB.getD j 0 ∧ srcAll.getD (59 + j) 0 = srcB.getD j 0) ∧ (∀ j < 49, srcAll.getD (118 + j) 0 = srcC.getD j 0) := by decide

/-- The code's test of the size's overflow holds. -/
theorem fits_eval [Kraken.Labels] {E : Env} {b : Bool} (h : fits.eval E = b) : b = true := by
  rw [← h]
  have : ∀ x : BitVec 64, CmpOp.eq.apply .W8 (BinOp.or.apply .W8 (BinOp.merge.apply .W8 x 0#64) 1152921504606846720#64) 0#64 = true := fun x ↦ by
    show (low .W8 (ext .W8 (low .W8 (x.replaceLow (low .W8 0#64)) ||| low .W8 1152921504606846720#64)) == low .W8 0#64) = true
    rw [show low .W8 (x.replaceLow (low .W8 0#64)) = 0#8 from setWidth_replaceLow x _]
    decide
  exact this _

theorem nz_iff [Kraken.Labels] {E : Env} {v : Sym} {b : Bool} (h : (nz v).eval E = b) : b = true ↔ v.eval E ≠ 0 := by
  have h' : (!(isZ v).eval E) = b := h
  have := isZ_iff (E := E) (v := v) rfl
  rw [← h', Bool.not_eq_true', ← Bool.not_eq_true, this]

theorem zero_eval [Kraken.Labels] {E : Env} : zero1.eval E = 0 := by
  show BinOp.mul.apply .W64 5675921253449092805#64 (BinOp.shr.apply .W64 (BinOp.sub.apply .W64 ((Sym.var 18).eval E) ((Sym.var 18).eval E)) 3#64) = 0
  simp only [BinOp.apply, low, ext, BitVec.sub_self]
  rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {vP vQ vC : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "AtH" => AtHead (rt := rt) (S := S) (σ := σ) (T := T) (pool := pool) (wp := wp) (tb := tb) (cell := cell) (sc := sc) (blocks := blocks) (W := W) (m0 := m0) (lines' := lines') (own0 := own0) (d0 := d0) (s0 := s0)

/-- The block of a list with a buffer. -/
abbrev lb (v : VecHdr) : BitVec 64 × Nat := (v.ptr, 16 * v.cap.toNat)

/-- The words of the three lists' headers and of the lengths. -/
abbrev listWs (vP vQ vC : VecHdr) : List (Nat × Nat) := [(1264, vP.cap.toNat), (1272, vP.ptr.toNat), (1712, vQ.cap.toNat), (1720, vQ.ptr.toNat), (320, vC.cap.toNat), (328, vC.ptr.toNat), (336, 49), (72, 59), (88, 59), (136, 49)]
/-- The same, where the code has moved them. -/
abbrev moveWs (vP vQ vC : VecHdr) : List (Nat × Nat) := [(160, vP.cap.toNat), (96, vP.ptr.toNat), (112, vQ.cap.toNat), (104, vQ.ptr.toNat), (192, vC.cap.toNat), (120, vC.ptr.toNat), (144, 59), (72, 59), (88, 59), (136, 49)]

variable (rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0) in
/-- **The three lists, after the tables are gone**: `Xs` has the other blocks of the stretch. -/
structure Srcs (vP vQ vC : VecHdr) (f : Nat) (σ' : RtState) (own Xs : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (st : MachineState) : Prop where
  now : Now f (Xs ++ [lb vP, lb vQ, lb vC]) σ' own st
  P : PList st.data.dmem vP 59 srcB
  Q : PList st.data.dmem vQ 59 srcB
  C : PList st.data.dmem vC 49 srcC
  ws : Ws m0 st.data.dmem ws

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The drop of no table**: a call that changes nothing. -/
theorem Nw.noTable {kd : Nat} (hp : Placed ProverX64V3Clmul.Verifier.LayoutTableTable3.code kd) (hS : 96 ≤ Sr) (hSr : Sr + 2888 + 112 ≤ S) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! dropL) (hsi : reg st.data .rsi = 0)
    (cont : ∀ st' σ'', Now 2936 Xs σ'' own st' → After m0 rw s0 st dropL [] own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h := N.kept
  have hlive : σ'.live.Nodup := BusTables.live_nodup h.la
  refine callee_step H (E := fun _ ↦ False) (Q := fun m' ↦ ∃ σ2 came, ProverAsm.Bus.X64.LayoutOf.Body.Eff rt Sr σ' σ2 (InRegions []) [] came st.data m' ∧ came = []) hSr h hpc (fun hrt hr ↦ ?_) N.reach (fun _ _ hx ↦ hx.elim)
    fun m' ⟨σ2, came, E, e⟩ ↦ ?_
  · have := ProverAsm.Bus.X64.LayoutOf.Tail.NoTableDrop.dropNoTable (Stp := fun _ ↦ False) hp hS σ' st.data ⟨⟨hrt, hr.2, hr.1, ⟨σ'.live, .refl _⟩, fun _ hb ↦ absurd hb List.not_mem_nil, List.Pairwise.nil, fun a ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩, hsi⟩
    rw [show Kraken.label! ProverAsm.Bus.X64.LayoutOf.Tail.dropTablesLabel = st.pc from hpc.symm] at this
    exact this
  · subst e
    obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, hsv, hdf, hh, ⟨rest, p1, p2⟩, -⟩ := E
    refine ⟨σ2, InRegions [], InRegions [], fun _ ↦ False, [], [], own, own, [], ⟨⟨hsv, f1⟩, f2, f3, f4.mono fun q hx ↦ ?_, f5, f6⟩, hh, hdf, fun b ↦ ?_, fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ ⟨hb, List.not_mem_nil⟩, fun q hq ↦ .inl hq,
      fun q hq _ ↦ hq, fun q hq ↦ hq, fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk A _ ↦ ?_⟩
    · rcases hx with hx | (hx | ⟨_, hx, -⟩) | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact absurd hx List.not_mem_nil
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr hx))
    · rw [p2.mem_iff, p1.mem_iff]
      simp
    · subst e
      exact cont st' σ2 (N.after A hk N.nd N.mem (fun b hb ↦ N.mem b (List.mem_append_right _ hb)) rfl) A

/-- **After the last table**: the tables' buffer is freed. -/
theorem AtHead.rest (hpl : Placed peCode k) (F : Libs rt S Sr) (A : AtH k vP vQ vC tp tc ss σ' own 6 st)
    (cont : ∀ st' σ'' own'', Srcs rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 vP vQ vC 2936 σ'' own'' [] (listWs vP vQ vC) st' → st'.pc = Host.addrOf (k + 4234) → reg st'.data .rbp = 59#64 → reg st'.data .r14 = 59#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSr : Sr + 2888 + 112 ≤ S := by have := F.room; omega
  have L0 := A.lp
  have six := L0.six
  have e0 : BusInputs.rest ss 6 = [] := by unfold BusInputs.rest; rw [List.drop_eq_nil_of_le (by omega)]; rfl
  have N : Now 2936 ((tp, 104 * tc) :: [lb vP, lb vQ, lb vC]) σ' own st := L0.now.perm (by
    rw [loopXs, e0, block_cap (v := vP) (n := 59) (by omega) L0.P.room, block_cap (v := vQ) (n := 59) (by omega) L0.Q.room, block_cap (v := vC) (n := 49) (by omega) L0.C.room]
    exact (List.perm_append_singleton (tp, 104 * tc) [lb vP, lb vQ, lb vC]).symm)
  have V : Ws m0 st.data.dmem ([(80, tc), (104, (tp + 624#64).toNat)] ++ listWs vP vQ vC) := fun p hp ↦ by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact L0.ws (80, tc) (by simp)
    · exact L0.ws (104, (tp + 624#64).toNat) (by simp)
    · exact L0.hP.1
    · exact L0.hP.2
    · exact L0.hQ.1
    · exact L0.hQ.2
    · exact L0.hC.1
    · exact L0.hC.2
    · exact L0.ws (336, aC 6) (by simp)
    · exact L0.ws (72, 59) (by simp)
    · exact L0.ws (88, 59) (by simp)
    · exact L0.ws (136, 49) (by simp)
  refine go H hpl N.kept okRest [tp + 624#64, 0, 0, 0, tp] 0 rfl rfl A.pc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) N.reach ⟨A.rbp, A.r14, A.r12, trivial⟩ ⟨V (104, (tp + 624#64).toNat) (List.mem_cons_of_mem _ List.mem_cons_self), trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨N1, O1⟩ := N.walk H G k1 rfl rfl
  obtain ⟨a1, a2, a3, -, a5, -⟩ := G.regs
  obtain ⟨_, hd⟩ := F.noTable
  refine N1.noTable H hd F.room96 hSr G.pc.1 (a3.trans zero_eval) fun st2 σ2 N2 A2 ↦ ?_
  have V2 := V.keep (L := []) ((G.frame.trans A2.frame).mono rfl) rfl
  have O2 : OwnSame (((tp, 104 * tc) :: [lb vP, lb vQ, lb vC]) ++ own0) st.data.dmem st2.data.dmem := fun b hb q hq ↦ (A2.blocks b (N1.mem b hb) q hq).trans (O1 b hb q hq)
  refine go H hpl N2.kept okBuf [0, 0, 0, 0, tp, BitVec.ofNat 64 tc, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, gotAddr "free"] 0 rfl rfl (A2.pc.trans G.pc.2) (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H N2.kept (by decide)) (List.pairwise_singleton _ _) (.inl rfl) N2.reach
    ⟨(A2.regs .rbp rfl).trans a1, (A2.regs .r14 rfl).trans a2, (A2.regs .r12 rfl).trans a5, trivial⟩ ⟨word_ofNat (V2 (80, tc) (by simp)), got_word H N2.kept (by decide), trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun st3 G3 _ ↦ ?_, fun st3 G3 k3 ↦ ?_, trivial⟩
  · have := congrArg BitVec.toNat ((isE_iff G3.conds.1).mp rfl)
    have e : (BitVec.ofNat 64 tc).toNat = 0 := this
    rw [ofNat_lt (word_lt (V (80, tc) (by simp)))] at e
    omega
  obtain ⟨N3, O3⟩ := N2.walk H G3 k3 rfl rfl
  obtain ⟨b1, b2, b3, -⟩ := G3.regs
  refine N3.free H (b := (tp, 104 * tc)) (Xs' := [lb vP, lb vQ, lb vC]) F.free hSr G3.pc.1 (.refl _) b3 fun st4 σ4 own4 N4 A4 O4 ↦ ?_
  have O : ∀ v, lb v ∈ [lb vP, lb vQ, lb vC] → OwnSame [lb v] st.data.dmem st4.data.dmem := fun v hv b hb q hq ↦ by
    rw [List.mem_singleton.mp hb] at hq
    have hm : lb v ∈ ((tp, 104 * tc) :: [lb vP, lb vQ, lb vC]) ++ own0 := List.mem_append_left _ (List.mem_cons_of_mem _ hv)
    exact (O4 _ (List.mem_append_left _ hv) q hq).trans ((O3 _ hm q hq).trans (O2 _ hm q hq))
  refine cont st4 σ4 own4 ⟨N4, L0.P.keep ?_, L0.Q.keep ?_, L0.C.keep ?_, fun p hp ↦ V2.keep (L := []) ((G3.frame.trans A4.frame).mono rfl) rfl p (List.mem_append_right _ hp)⟩ (A4.pc.trans G3.pc.2) ((A4.regs .rbp rfl).trans b1) ((A4.regs .r14 rfl).trans b2)
  · rw [block_cap (n := 59) (by omega) L0.P.room]; exact O vP (by simp)
  · rw [block_cap (n := 59) (by omega) L0.Q.room]; exact O vQ (by simp)
  · rw [block_cap (n := 49) (by omega) L0.C.room]; exact O vC (by simp)

end

#guard_axioms AtHead.rest

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
