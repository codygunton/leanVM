module

public import ProverAsm.Whir.Rec.Kit.Objects
public import ProverAsm.Whir.Rec.Kit.Run
public import ProverAsm.Whir.Rec.Kit.Callee
import ProverAsm.Heavy

/-!
# Walks that touch only the frame

Most pieces of a stretch between two calls read and write only the body's frame. For a template whose one region is the frame (`OneRegion`):

- `frame_walk`: the walk, from the values of its registers and words.
- `frame_leaf`: at a leaf, what the cut keeps: `CallKept`, the frame outside the ranges that the walk writes, and every byte off the stack.
- `leaf_reg`, `leaf_fr`: a register and a word of the frame at a leaf. `ptr_slot`: the value of a pointer into the frame.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The template has the frame, `F` bytes below the entry's RSP and `A` bytes of arguments, as its one region, and nothing but registers, words and slots that an aligned move of 16 bytes
uses. -/
structure OneRegion (A : Cut2) (F n : Nat) : Prop where
  rs : A.rs = [(17, F + 16 + n)]
  vregs : A.vregs = []
  mod : F % 16 = 8
  bounds : ∃ os : List Nat, A.bounds = os.map (fun o ↦ alignFactAt 0 (o + 8) 16) ∧ ∀ o ∈ os, o % 16 = 0 ∧ o < F
  aliases : A.aliases = []
  labels : A.labels = []
  words : ∀ w ∈ A.words, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off

/-- All ranges are in the frame, below the pushed registers. -/
def frameLim (F : Nat) (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) F

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' F n : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState}

omit [Host] in
theorem and_15 (x : BitVec 64) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
  simp only [BinOp.apply]
  simp [ext, low, Width.bits]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The value of a pointer into the frame. -/
theorem ptr_slot (hA : OneRegion A F n) (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (F + 8)) {d : MachineData} (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g d) = slot m0 F o := by
  have hb : (A.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 (F + 8) := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hA.rs]
    exact hg
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [hb, BitVec.ofInt_natCast]
  unfold slot
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F = x
  generalize BitVec.ofNat 64 o = y
  generalize rspOf m0 = z
  generalize BitVec.ofNat 64 8 = w
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_nf
  simp [← BitVec.sub_eq_add_neg]

/-- A slot at a multiple of 16 is aligned. -/
theorem slot_aligned (hA : OneRegion A F n) (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (F + 8)) {d : MachineData} (h16 : (rspOf m0).toNat % 16 = 8) (hF : F ≤ (rspOf m0).toNat) {o : Nat} (ho : o % 16 = 0) (hoF : o < F) :
    ((alignFactAt 0 (o + 8) 16).1.eval (A.envAt k g d)).toNat < 1 := by
  have hmod := hA.mod
  have hlt := (rspOf m0).isLt
  show (BinOp.apply .and .W64 ((Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g d)) (BitVec.ofNat 64 15)).toNat < 1
  rw [ptr_slot hA hg]
  have e0 : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F := by
    have e : (BitVec.ofNat 64 F).toNat = F := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [e]; exact hF), e]
  have e : (slot m0 F o).toNat = (rspOf m0).toNat - F + o := by
    unfold slot
    rw [toNat_add_ofNat _ _ (by rw [e0]; omega), e0]
  have h0 : (slot m0 F o).toNat % 16 = 0 := by omega
  rw [and_15, h0]
  decide

theorem frame_base (hA : OneRegion A F n) (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (F + 8)) : (A.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + n) := by
  rw [Cut.regions_get, hA.rs, ← hg]
  rfl

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

theorem frame_wf (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : F + 8 ≤ S) (hA : OneRegion A F n) (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (F + 8)) : (A.envAt k g st.data).WFRo := by
  have h1 := H.rsp
  have h2 := hAr.wrap
  have h3 := H.sub hS
  have hr : A.regions g = [(rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + n)] := by
    show A.rs.map _ = _
    rw [hA.rs, ← hg]
    rfl
  refine wf_of (fun r hr' ↦ ?_) (by rw [hr]; exact List.pairwise_singleton _ _)
  rw [hr, List.mem_singleton] at hr'
  subst hr'
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; simp only; rw [h3]; omega⟩
  simp only at hi ⊢
  by_cases hi' : i < F + 16
  · refine h.stk_map H (H.stkR.mpr ?_)
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3]
    omega
  · have e : rspOf m0 - BitVec.ofNat 64 (F + 8) + BitVec.ofNat 64 i = off (off (rspOf m0) 8) (i - F - 16) := by
      have e1 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, off, toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
      omega
    rw [e]
    obtain ⟨freed, hf, -, hK⟩ := h.run
    have hst := hAr.still (i - F - 16) (by omega)
    exact hK _ (fun hx ↦ hx.elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ (hf r hr), hin⟩) (hAr.map _ (by omega))

/-- **A walk that touches only the frame.** -/
theorem frame_walk (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : F + 8 ≤ S) {code : List Directive} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hA : OneRegion A F n) (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (F + 8)) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data)) (hwords : ∀ w ∈ A.words, WordAt st.data.dmem (slot m0 F (w.off - 8)) 8 (w.v.eval (A.envAt k g st.data)).toNat)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hp hw hpc (frame_wf H hAr h hS hA hg) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp ↦ ?_) hret hr cont
  · obtain ⟨h0, h1, h2⟩ := hA.words w hw
    have hx := known_word (hwords w hw) (i := i) (by omega)
    have hb : (A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i) = slot m0 F (w.off - 8) + BitVec.ofNat 64 i := by
      have := ptr_slot (k := k) (d := st.data) hA hg (w.off - 8)
      rw [← this, h0]
      show _ = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((w.off - 8 + 8 : Nat) : Int) + _
      rw [BitVec.ofInt_natCast, Nat.sub_add_cancel h2, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg _ hb).trans hx
  · rw [hA.labels] at hp
    cases hp
  · rw [hA.aliases] at hp
    cases hp
  · rw [hA.vregs] at hp
    cases hp
  · obtain ⟨os, h1, h2⟩ := hA.bounds
    rw [h1] at hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
    have := H.rsp
    exact slot_aligned hA hg H.align (by omega) (h2 o ho).1 (h2 o ho).2

/-- **What a cut keeps at a leaf of such a walk.** -/
theorem frame_leaf (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own st.data) (hF : 48 ≤ F) (hS : F + 8 ≤ S) (hA : OneRegion A F n) (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (F + 8))
    {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = F + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : frameLim F lim = true) :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines' own st'.data ∧ FrSame m0 F (F + 8 + n) (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hl' := List.all_eq_true.mp hlim
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hl'
  have hb := frame_base hA hg
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    have h1 : (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (F + 8) := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [hb]
      rfl
    have hr := H.rsp
    rw [h0, h1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  obtain ⟨h1, h2, h3⟩ := leaf_keep (A := n) H hAr h hF hS (env := A.envAt k g st.data) rfl rfl (frame_wf H hAr h hS hA hg) hb hl.1 hrsp hw fun p hp ↦ .inl (hl' p hp)
  exact ⟨h1, h2, fun q hq ↦ h3 q hq fun p hp h0 ↦ absurd (hl' p hp).1 h0⟩

end

section
variable [Host] {m0 : MachineData} {F n k : Nat} {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {lf : Leaf}

/-- A register at a leaf. -/
theorem leaf_reg (hl : lf.Holds (A.envAt k g st.data) k st') {r : Reg64} {v : Sym} (h : lf.S.reg r = some v) : reg st'.data r = v.eval (A.envAt k g st.data) := hl.1.regs r v h

/-- A word of the frame at a leaf. -/
theorem leaf_fr (hA : OneRegion A F n) (hg : g 17 = rspOf m0 - BitVec.ofNat 64 (F + 8)) (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} {v : Sym} (h : hasWord A lf.S 0 (o + 8) v = true) :
    WordAt st'.data.dmem (slot m0 F o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have h1 := leaf_word hl.1 h (frame_base hA hg)
  have e := ptr_slot (k := k) (d := st.data) hA hg o
  rw [← e]
  show WordAt _ ((A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int)) 8 _
  rw [BitVec.ofInt_natCast, show (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (F + 8) by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [frame_base hA hg]
    rfl]
  exact h1

omit [Host] in
/-- What is off the stack is the same: the held blocks, the `ProverState`. -/
theorem ownSame_off {S : Nat} {own : List (BitVec 64 × Nat)} {d d' : DataMem} (h : ∀ q, ¬ scratchRet m0 S q → d'.get? q = d.get? q) (ho : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m0 S q) :
    OwnSame own d d' := fun b hb q hq ↦ h q (ho b hb q hq)

end

end

end ProverAsm.Whir.Rec.Kit
