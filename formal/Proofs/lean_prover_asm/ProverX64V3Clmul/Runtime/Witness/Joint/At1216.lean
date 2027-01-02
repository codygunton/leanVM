module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Cells1216
public import ProverX64V3Clmul.Runtime.Witness.Joint.CutState
import ProverX64V3Clmul.Execute.ExecOnce.Below
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges

/-!
# `execute_once` past its last allocation: a state

`at1216_built`: from an entry of `execute_once` on the witness's heap (`HeapInv`), for a program of one instruction with no hint, a state at the cut 1216, for each value `seg` of the flag in RBP. **The state is
built, not reached**: each allocation's contract allows a failure (`AllocAbort`), so no contract gives a run past the first one. All that a run would leave is there: the blocks handed out one after
the other by the C library (`granted`), their bytes and the frame's (`Cells1216.puts`), and every other byte as at the entry.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Model.Execute (Cell Compiled)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun
open LeanVM.Parameters (E)
open Cells1216

public section

/-- Regions in ascending order hold their bytes. -/
theorem putAll_asc {l : List Put} {d : DataMem} (h : ∀ e ∈ l, e.1.toNat + e.2.1 ≤ 2 ^ 64) (hp : l.Pairwise fun a b ↦ a.1.toNat + a.2.1 ≤ b.1.toNat) :
    ∀ e ∈ l, ∀ i < e.2.1, (putAll d l).get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2 i) :=
  putAll_in l d h (hp.imp_of_mem fun {a b} ha hb hab q h1 h2 ↦ by
    have h1 := (inRange_iff (h a ha)).1 h1
    have h2 := (inRange_iff (h b hb)).1 h2
    omega)

/-- `RtNow` for the same blocks in another order. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Fr.RtNow.congr_blocks [Host] {f : Fr} {σ : RtState} {bl bl' : List (BitVec 64 × Nat)} {d : MachineData}
    (h : f.RtNow σ bl d) (hb : ∀ b, b ∈ bl' ↔ b ∈ bl) : f.RtNow σ bl' d :=
  ⟨h.at', h.own, fun b ↦ by rw [h.live b, hb b], fun b hm ↦ h.handed b ((hb b).1 hm), h.hole, h.threads⟩

theorem blocks_eq : blocksAt bump0 sizes = [(idxP, 4), (cntP, 4), (ptP, 32), (strP, 32), (sl1, 256), (tg1, 16), (sl2, 256), (tg2, 16), (pgP, 2097152)] := by decide +kernel

theorem nexts_eq : nexts bump0 sizes = 0x10300BD0 := by decide +kernel

variable [Host] {k : Nat} {c : Call} {rt : Runtime} {Sh : Shared} {r : RtState} {H : BitVec 64 → Prop}

/-- **A state at the cut 1216**, built: the program has one instruction, no hint; the main frame is empty; there is no witness stream. -/
theorem at1216_built (he : Entry c) (hlb : EoLabRo c) (hro : LoopRo c) (hh : HintRo c (· = c.m0.dmem)) (hn : c.names = []) (hbase : 0x20000000 ≤ c.fr.base.toNat)
    (hw : ∀ σ d, HeapInv σ d 0x10300BD0 → rt.Inv σ d) (hrt : c.rt = sharedRt rt Sh (fun _ ↦ False) fun _ ↦ True) (hσ : c.σ = view r H fun _ ↦ False) (hs : Sh.At r c.m0.dmem H)
    (hi : HeapInv r c.m0.dmem bump0) (hla : LiveApart r c.m0.dmem) (hgs : GotSlots r c.m0.dmem) {cp : Compiled} (h1 : cp.prog.size = 1) (h2 : cp.hints = [])
    (wit : List (String × List (List E))) (v0 v1 : E) (seg : Bool) :
    ∃ (G F : DataMem → Prop) (ph : Nat → PlanJob.PartHdr) (pn : Nat → Nat → BitVec 64) (hp lp : BitVec 64) (lq : Nat → BitVec 64) (st : MachineState),
      DispSeg cp 0 lp [(gz seg c 32, 4 * cp.prog.size)] G (gz seg c) ∧
      At1216 k c (fun _ ↦ False) (gz seg c) (planPCx c cp.prog.size cp.hints wit (gz seg c) [] F ph pn hp) lp cp.hints.length lq (listLen cp.hints) (listFirst cp.prog.size cp.hints)
        [(gz seg c 32, 4 * cp.prog.size)] G 0 cp.prog.size v0 v1 seg st ∧ st.data.fsBase = ProverAsm.Runtime.LibcWitness.modelTp ∧
      ∀ q, ¬ r.own q → ¬ InRange c.fr.base 2896 q → st.data.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨r', d', G⟩ := granted sizes r c.m0.dmem bump0 hi hla hgs (by decide) (by rw [nexts_eq]; decide)
  rw [blocks_eq, nexts_eq] at G
  have hF : c.fr.F = 2896 := rfl
  have hfc := he.ok.frame_clean
  have hnw : c.fr.base.toNat + 2904 ≤ 2 ^ 64 := hfc.1
  let cells := pubCells v0 v1
  let e : MachineData := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := { rsp := ⟨c.fr.base + 8#64⟩, r13 := 1, r14 := ⟨c.vec⟩, rbp := ⟨BitVec.ofNat 64 seg.toNat⟩ }, dmem := putAll d' (puts seg c cells) }
  let st : MachineState := ⟨e, Host.addrOf (k + 1216)⟩
  -- the regions
  have asc : (puts seg c cells).Pairwise fun a b ↦ a.1.toNat + a.2.1 ≤ b.1.toNat := by
    unfold puts
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true, BitVec.toNat_ofNat]
    omega
  have bnd : ∀ e ∈ puts seg c cells, e.1.toNat + e.2.1 ≤ 2 ^ 64 := by
    unfold puts
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BitVec.toNat_ofNat]
    omega
  have hin : ∀ x ∈ puts seg c cells, ∀ i < x.2.1, e.dmem.get? (x.1 + BitVec.ofNat 64 i) = some (x.2.2 i) := putAll_asc bnd asc
  have hreg : ∀ x ∈ puts seg c cells, (x.1, x.2.1) ∈ [(idxP, 4), (cntP, 4), (ptP, 32), (strP, 32), (sl1, 256), (tg1, 16), (sl2, 256), (tg2, 16), (pgP, 2097152)] ∨ (x.1 = c.fr.base ∧ x.2.1 = 2896) := by
    unfold puts
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_or, or_true, and_self]
  have hout : ∀ p, ¬ r.own p → ¬ InRange c.fr.base 2896 p → e.dmem.get? p = d'.get? p := fun p h1 h2 ↦ putAll_out _ _ fun x hx ↦ ⟨by have := bnd x hx; omega, fun hin ↦ by
    rcases hreg x hx with h | ⟨h3, h4⟩
    · obtain ⟨i, hi, rfl⟩ := range_exists hin
      exact h1 (G.from' _ h i hi)
    · rw [h3, h4] at hin
      exact h2 hin⟩
  have hoff' : ∀ p, r'.own p → ¬ InRange c.fr.base 2896 p → e.dmem.get? p = d'.get? p := fun p h1 h2 ↦ putAll_out _ _ fun x hx ↦ ⟨by have := bnd x hx; omega, fun hin ↦ by
    rcases hreg x hx with h | ⟨h3, h4⟩
    · obtain ⟨i, hi, rfl⟩ := range_exists hin
      exact G.apart.1 _ ((G.live _).2 (.inl h)) i hi h1
    · rw [h3, h4] at hin
      exact h2 hin⟩
  have own : ∀ p, r.own p → c.fr.σ.own p := fun p h ↦ by
    show c.σ.own p
    rw [hσ]
    exact .inl h
  -- the frame
  have hfr : ∀ p, InRange c.fr.base 2896 p → ¬ c.fr.σ.own p ∧ (c.m0.dmem.get? p).isSome ∧ scratchRet c.m0 (c.S + frameSize) p := fun p hp ↦ by
    have hp' := (inRange_iff (by omega)).1 hp
    obtain ⟨i, hi, rfl⟩ := range_exists hp
    have hi' : i < c.fr.F + 8 := by rw [hF]; omega
    obtain ⟨n1, n2, n3, n4⟩ := he.ok.rsp_toNat
    have n1 : c.S + 2896 ≤ (rspOf c.m0).toNat := n1
    have n4 : c.fr.base.toNat = (rspOf c.m0).toNat - 2896 := n4
    exact ⟨fun h ↦ hfc.2.2 i hi' (.inl h), hfc.2.1 i hi', (below_iff (n := c.S + 2896) (k := 8) n1 n2).2 (by omega)⟩
  have hk : Kept c.m0.dmem e.dmem := fun p hp ↦ putAll_kept _ _ p (G.kept p hp)
  have hoff : ∀ q, ¬ c.fr.Heapish q → ¬ InRange c.fr.base frameSize q → e.dmem.get? q = c.m0.dmem.get? q := fun q h1 h2 ↦
    have h3 : ¬ r.own q := fun h ↦ h1 (.inl (own q h))
    (hout q h3 h2).trans (G.same q h3)
  have area : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → ∀ i < n, e.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := fun {a n} ha i hi ↦ by
    have hcl := he.ok.clean_of_area ha
    refine hoff _ (fun h ↦ Fr.heapish_not_clean h hcl hi rfl) fun h ↦ ProverAsm.Runtime.not_both_of_apart (he.ok.area_frame ha).symm hcl.1 hfc.1 (ProverAsm.Runtime.inRange_add hi) ?_
    unfold InRange at h ⊢
    exact Nat.lt_of_lt_of_le h (by show 2896 ≤ 2904; decide)
  -- the runtime
  have hH : ∀ p, H p → ¬ r.own p ∧ ¬ InRange c.fr.base 2896 p := fun p hp ↦ ⟨(Sh.off hs p hp).2.1, fun h ↦ (hfr p h).1 (by
    show c.σ.own p
    rw [hσ]
    exact .inr (.inl (.inl hp)))⟩
  have hnow := Granted.now (f := c.fr) (e := e) hw hrt hσ hs he.ok G (fun p hp ↦ putAll_kept _ _ p hp) (fun p hp ↦ hoff' p hp fun h ↦ (hfr p h).1 (own p (G.own p hp)))
    (fun p hp ↦ (hout p (hH p hp).1 (hH p hp).2).trans (G.same p (hH p hp).1))
    (fun l hl i hi ↦ hout _ ((hgs.1 l hl).2.2 i hi) fun h ↦ he.ok.2.2.2.2.2 l hl i hi (hfr _ h).2.2)
    (fun p hp ↦ by
      have hd := G.unm p hp
      refine (putAll_out _ _ fun x hx ↦ ⟨by have := bnd x hx; omega, fun hin ↦ ?_⟩).trans hd
      have some : (d'.get? p).isSome := by
        rcases hreg x hx with h | ⟨h3, h4⟩
        · obtain ⟨i, hi, rfl⟩ := range_exists hin
          exact (G.apart.2.2 _ ((G.live _).2 (.inl h))).1 i hi
        · rw [h3, h4] at hin
          exact G.kept p (hfr p hin).2.1
      rw [hd, Option.isNone_iff_eq_none.mp hp] at some
      cases some)
  -- the frame's bytes
  have hf : ∀ i < 2896, e.dmem.get? (c.fr.base + BitVec.ofNat 64 i) = some (wf (fw seg c) i) := hin (c.fr.base, 2896, wf (fw seg c)) (List.mem_of_getElem? (i := 9) rfl)
  have hret : ∀ i < 8, e.dmem.get? (c.fr.base + BitVec.ofNat 64 (2896 + i)) = some (Sym.byteOf (gE c 16) i) := fun i hi ↦ by
    have hcl := hfc.2.2 (2896 + i) (by rw [hF]; omega)
    have hno : ¬ r.own (c.fr.base + BitVec.ofNat 64 (2896 + i)) := fun h ↦ hcl (.inl (own _ h))
    refine (hout _ hno fun h ↦ ?_).trans ((G.same _ hno).trans ?_)
    · have h := (inRange_iff (by omega)).1 h
      rw [toNat_add_ofNat _ _ (by omega)] at h
      omega
    · have hb : c.fr.base + BitVec.ofNat 64 2896 = rspOf c.m0 := (entry_at (k := k) he (H := fun _ _ ↦ False)).fixed.base
      have := (entry_at (k := k) he (H := fun _ _ ↦ False)).m.known ⟨0, 2896, 8, .var 16⟩ (List.mem_cons_self ..) i hi
      exact this
  -- the plan
  let F : DataMem → Prop := fun _ ↦ True
  let ph : Nat → PlanJob.PartHdr := fun _ ↦ ⟨⟨0, 8⟩, ⟨0, 8⟩⟩
  let pn : Nat → Nat → BitVec 64 := fun _ _ ↦ 0
  let G0 : DataMem → Prop := fun d ↦ AtOk d idxP 1 (ProverX64V3Clmul.Execute.ExecOnce.hmFold 1 [] 0).1
  refine ⟨G0, F, ph, pn, 4, 8, fun _ ↦ 0, st, ?_, ?_, rfl, fun q h1 h2 ↦ (hout q h1 h2).trans (G.same q h1)⟩
  · rw [h1]
    exact ⟨fun _ h ↦ by rw [h1, h2]; exact h, by rw [h1]; exact List.mem_singleton_self _, rfl, by rw [h1]; rfl, rfl, by rw [h2]; rfl, by rw [h2]; rfl⟩
  rw [h1, h2]
  let x := planPCx c 1 [] wit (gz seg c) [] F ph pn 4
  have hG0 : HeldM c [(idxP, 4)] G0 := fun d1 d2 hag h pc hpc ↦ (h pc hpc).of_agree fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ (.inl ⟨_, List.mem_singleton_self _, ProverAsm.Runtime.inRange_add (by dsimp only; omega)⟩)
  have mem_of : ∀ d, SrcAt c d → G0 d → mem1026 c x hdr0 [] [] [] 8 0 (fun _ ↦ 0) (listLen []) (listFirst 1 []) G0 d := fun d a b ↦
    ⟨⟨⟨⟨a, b⟩, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, fun l hl ↦ absurd hl (Nat.not_lt_zero _), fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hM : HeldM c (hsBlk 1 cntP ++ blk1026 x hdr0 8 0 [(idxP, 4)]) (CntM (fun d ↦ mem1026 c x hdr0 [] [] [] 8 0 (fun _ ↦ 0) (listLen []) (listFirst 1 []) G0 d ∧ HintB d) cntP 1) :=
    cntM_held fun d1 d2 hag h ↦ ⟨mem_of d2 (srcAt_held he hro d1 d2 hag h.1.1.1.1.1) (hG0 d1 d2 hag h.1.1.1.1.2), hintB_held hh d1 d2 hag h.2⟩
  have hsrc : SrcAt c e.dmem := by
    have h0 : c.n = 0 := by show c.names.length = 0; rw [hn]; rfl
    exact ⟨fun i hi ↦ by omega, fun i hi ↦ by omega, area hro.pool, area hro.grp.1⟩
  have hhint : HintB e.dmem := hintB_agree (hh.bytes _ rfl) (fun l hl ↦ area (hh.look l hl).1) (area hh.frob)
  have hz : ∀ (a : BitVec 64), (∀ i < 4, e.dmem.get? (a + BitVec.ofNat 64 i) = some 0) → Zeros e.dmem a (4 * 1) := fun a h i hi ↦ by
    have hi' : i < 4 := by simpa using hi
    rw [h i hi', List.getElem_replicate]
  have hidx : G0 e.dmem := fun pc hpc ↦ by
    obtain rfl : pc = 0 := by omega
    exact wordAt_of_digits (by decide) fun i hi ↦ by
      rw [show idxP + BitVec.ofNat 64 (4 * 0) = idxP from BitVec.add_zero _]
      exact (hin (idxP, 4, fun _ ↦ 0) (List.mem_of_getElem? (i := 0) rfl) i hi).trans (by simp [ProverX64V3Clmul.Execute.ExecOnce.hmFold])
  have hcnt : Zeros e.dmem cntP (4 * 1) := hz _ (hin (cntP, 4, fun _ ↦ 0) (List.mem_of_getElem? (i := 1) rfl))
  have hgp := gpow_at hf (hin (strP, 32, _) (List.mem_of_getElem? (i := 3) rfl)) (hin (sl1, 256, _) (List.mem_of_getElem? (i := 4) rfl))
    (hin (tg1, 16, _) (List.mem_of_getElem? (i := 5) rfl)) (hin (sl2, 256, _) (List.mem_of_getElem? (i := 6) rfl)) (hin (tg2, 16, _) (List.mem_of_getElem? (i := 7) rfl))
  have hpg : PagesAt e.dmem (memA c) pth (fun _ ↦ pgP) 1 cells := pages_at hf (hin (ptP, 32, _) (List.mem_of_getElem? (i := 2) rfl))
    (hin (pgP, 2097152, _) (List.mem_of_getElem? (i := 8) rfl)) fun i ↦ by
      show (pubCells v0 v1 i).count < _
      unfold pubCells putC
      split
      · exact (by decide : (0 : Nat) < 2 ^ 32)
      split <;> exact (by decide : (0 : Nat) < 2 ^ 32)
  have hblk : memBlk pth (fun _ ↦ pgP) 1 gh 3 ++ (hsBlk 1 cntP ++ blk1026 x hdr0 8 0 [(idxP, 4)]) =
      [(ptP, 32), (pgP, 2097152), (strP, 32), (sl1, 256), (tg1, 16), (sl2, 256), (tg2, 16), (cntP, 4), (idxP, 4)] := by
    have a1 : (GPow.new 3).index.slots.size = 16 := by rw [show GPow.new 3 = tab from rfl, tab_index]; exact index_ok.1
    have a2 : (GPow.new 3).coarse.slots.size = 16 := by rw [show GPow.new 3 = tab from rfl, tab_coarse]; exact coarse_ok.1
    unfold memBlk ProverX64V3Clmul.Hints.GPowHdr.blocks ProverX64V3Clmul.Hints.IndexHdr.blocks
    rw [a1, a2]
    rfl
  refine ⟨hdr0, [], [], fun _ ↦ none, [], gz seg c, gh, pth, fun _ ↦ pgP, strOk0 hro, ?_, rfl, ?_, ?_, hM, by cases seg <;> rfl, ⟨by show cntP ≠ 0; decide, by show cntP.toNat % 4 = 0; decide⟩, ?_⟩
  · exact ⟨⟨fun h ↦ absurd rfl h, fun _ ↦ hro.grp.2.1, fun _ ↦ hro.grp.2.2⟩, fun _ h ↦ (by cases h), by show 0 < _; decide, by show 0 < _; decide, Nat.le_refl _, [], false, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  refine at_cut he hlb (B := c1216) rfl rfl rfl rfl rfl rfl rfl rfl (Fixed.of_low (entry_at (k := k) he (H := fun _ _ ↦ False)).fixed fun j hj ↦ ?_) rfl rfl (fun p hp ↦ ?_)
    (known_at rfl rfl hf hret) (fun w hw ↦ ?_) hk hoff ?_
  · exact ite_eq_left (by omega)
  · have hp : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.r13, nS), (.r14, .ptr 4 0), (.rbp, .var 175)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · show c.vec = bs c 4 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rfl
  · by_cases h : w.r = 0
    · exact .inl h
    · rcases w1216_cases w hw with h' | rfl | rfl | rfl | rfl | ⟨-, h'⟩
      · exact absurd h'.1 h
      all_goals first | exact absurd rfl h | exact .inr h'
  · refine { df := rfl, ghosts := fun _ _ ↦ rfl, rt := ⟨view r' H fun _ ↦ False, ?_⟩, mem := ⟨⟨mem_of _ hsrc hidx, hhint⟩, hcnt⟩, s := ⟨memW_at hf, hgp, hpg, ?_⟩, nd := ?_, ptCap := by decide, ptForm := by decide }
    · refine hnow.congr_blocks fun b ↦ ?_
      show b ∈ memBlk pth (fun _ ↦ pgP) 1 gh 3 ++ (hsBlk 1 cntP ++ blk1026 x hdr0 8 0 [(idxP, 4)]) ↔ _
      rw [hblk]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · exact fx_word hf (o := 2232) (v := 2) (by decide) (by decide) (by decide) rfl
    · show (memBlk pth (fun _ ↦ pgP) 1 gh 3 ++ (hsBlk 1 cntP ++ blk1026 x hdr0 8 0 [(idxP, 4)])).Nodup
      rw [hblk]
      decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.Joint
