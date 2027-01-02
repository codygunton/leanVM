module

public import ProverAsm.Whir.Rec.Kit.FrameWalk
public import ProverAsm.Whir.Rec.Kit.Stage
public import Elf.X64.Sym.Cfg.Got
import ProverAsm.Heavy

/-!
# Walks that touch the frame and a few other regions

`FrameWalk` has the walks whose one region is the frame. Here the template has other regions too: a GOT slot that an indirect call reads, the `ProverState`, a part of a held block.

- `Extra`: what the other regions `es` are at a cut: data memory off the stack, pairwise apart.
- `wide_walk`, `wide_leaf`: as `frame_walk` and `frame_leaf`.
- `got_region`: the slot of a library function that the code calls.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The regions `es` besides the frame: data memory, none wraps around, none on the stack, pairwise apart. -/
structure Extra (S : Nat) (m0 m : MachineData) (es : List (BitVec 64 × Nat)) : Prop where
  map : ∀ r ∈ es, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ 0 < r.2
  stk : ∀ r ∈ es, ∀ q, InRange r.1 r.2 q → ¬ scratchRet m0 S q
  apart : es.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- The regions of a template whose first region is the frame. -/
def WideAt (m0 : MachineData) (F : Nat) (es : List (BitVec 64 × Nat)) (A : Cut2) (g : Nat → BitVec 64) : Prop :=
  A.regions g = (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16) :: es

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' F : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState}
  {es : List (BitVec 64 × Nat)}

omit [Host] in
/-- The address of a slot from the base of the frame's region. -/
theorem base_slot (F o : Nat) : rspOf m0 - BitVec.ofNat 64 (F + 8) + BitVec.ofNat 64 (o + 8) = slot m0 F o := by
  unfold slot
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F = x
  generalize BitVec.ofNat 64 o = y
  generalize rspOf m0 = z
  generalize BitVec.ofNat 64 8 = w
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_nf
  simp [← BitVec.sub_eq_add_neg]

theorem wide_base (hA : WideAt m0 F es A g) {d : MachineData} : (A.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 (F + 8) := by
  show (((A.regions g)[0]?).map (·.1)).getD 0 = _
  rw [show A.regions g = _ from hA]
  rfl

theorem wide_base' (hA : WideAt m0 F es A g) {d : MachineData} {i : Nat} {r : BitVec 64 × Nat} (h : es[i]? = some r) : (A.envAt k g d).base (i + 1) = r.1 := by
  show (((A.regions g)[i + 1]?).map (·.1)).getD 0 = _
  rw [show A.regions g = _ from hA, List.getElem?_cons_succ, h]
  rfl

theorem wide_ptr (hA : WideAt m0 F es A g) {d : MachineData} (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g d) = slot m0 F o := by
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [wide_base hA, BitVec.ofInt_natCast, base_slot]

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0)
include H

theorem wide_aligned (hA : WideAt m0 F es A g) (hF16 : F % 16 = 8) (hS : F ≤ S) {d : MachineData} {o : Nat} (ho : o % 16 = 0) (hoF : o < F) :
    ((alignFactAt 0 (o + 8) 16).1.eval (A.envAt k g d)).toNat < 1 := by
  have h16 := H.align
  have h1 := H.rsp
  have hlt := (rspOf m0).isLt
  show (BinOp.apply .and .W64 ((Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g d)) (BitVec.ofNat 64 15)).toNat < 1
  rw [wide_ptr hA]
  have e0 : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F := H.sub hS
  have e : (slot m0 F o).toNat = (rspOf m0).toNat - F + o := by
    unfold slot
    rw [toNat_add_ofNat _ _ (by rw [e0]; omega), e0]
  have h0 : (slot m0 F o).toNat % 16 = 0 := by omega
  rw [and_15, h0]
  decide

theorem wide_wf (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : F + 8 ≤ S) (hA : WideAt m0 F es A g) (hE : Extra S m0 st.data es) : (A.envAt k g st.data).WFRo := by
  have h1 := H.rsp
  have h3 := H.sub hS
  have hw : NoWrap (rspOf m0 - BitVec.ofNat 64 (F + 8)) (F + 16) := by unfold NoWrap; rw [h3]; omega
  have hin : ∀ q, InRange (rspOf m0 - BitVec.ofNat 64 (F + 8)) (F + 16) q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by
    rw [inRange_iff hw, h3] at hq
    omega)
  refine wf_of (fun r hr' ↦ ?_) ?_
  · rw [show A.regions g = _ from hA] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨fun i hi ↦ h.stk_map H (hin _ (inRange_lt' hi)), hw⟩
    · exact ⟨(hE.map r hr').1, (hE.map r hr').2.1⟩
  · rw [show A.regions g = _ from hA]
    exact List.pairwise_cons.mpr ⟨fun r hr ↦ Fragment.apart_of_disjoint (Nat.succ_pos _) (hE.map r hr).2.2 hw (hE.map r hr).2.1 fun q h1 h2 ↦ hE.stk r hr q h2 (hin q h1), hE.apart⟩

/-- **A walk that touches the frame and the regions `es`.** -/
theorem wide_walk (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) (hS : F + 8 ≤ S) {code : List Directive} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hA : WideAt m0 F es A g) (hE : Extra S m0 st.data es) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hp hw hpc (wide_wf H h hS hA hE) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hlab hal hv hb) hret hr cont
  obtain ⟨h0, h1⟩ := hwords w hw
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact known_word h1 (by omega)

/-- **What a cut keeps at a leaf of such a walk.** A range that the walk writes is in the frame, or in a region of `es` that is the `ProverState`'s or a held block's. -/
theorem wide_leaf (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own st.data) (hF : 48 ≤ F) (hS : F + 8 ≤ S) (hA : WideAt m0 F es A g)
    (hE : Extra S m0 st.data es) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = F + 8) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ F) ∨ (∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∀ q, InRange r.1 r.2 q → InRange ps proverStateBytes q ∨ InRegions own q)) :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines' own st'.data ∧ FrSame m0 F (F + 8 + 8) (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, ∀ i r, p.1 = i + 1 → es[i]? = some r → ¬ (r.1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < r.1.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hb : (A.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + 0) := by rw [show A.regions g = _ from hA]; rfl
  have hr := H.rsp
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    rw [h0, wide_base hA, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  have hA0 : Args σ T pool wp tb cell sc blocks ps m0 0 := ⟨by omega, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨h1, h2, h3⟩ := leaf_keep (A := 0) H hA0 h hF hS (env := A.envAt k g st.data) rfl rfl (wide_wf H h hS hA hE) hb hl.1 hrsp hw fun p hp ↦ (hlim p hp).imp_right fun ⟨i, r, e, hi, h4, h5⟩ ↦
    ⟨by omega, fun b n hx ↦ by
      have hx : (A.regions g)[p.1]? = some (b, n) := hx
      rw [show A.regions g = _ from hA, e, List.getElem?_cons_succ, hi] at hx
      cases hx
      exact ⟨h4, h5⟩⟩
  have h3' : ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, ∀ i r, p.1 = i + 1 → es[i]? = some r → ¬ (r.1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < r.1.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦
    h3 q hq fun p hp h0 b n hb' ↦ by
      obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hb' : (A.regions g)[p.1]? = some (b, n) := hb'
      rw [show A.regions g = _ from hA, e, List.getElem?_cons_succ] at hb'
      exact hx p hp i (b, n) e hb'
  refine ⟨h1, fun o ho hr' ↦ ?_, h3'⟩
  by_cases hlt : o < F + 8 + 0
  · exact h2 o hlt hr'
  · obtain ⟨hst, -, -⟩ := slot_cases H hAr (F := F) (by omega) ho
    have hn := H.slot_nat hAr.wrap (F := F) (by omega) ho
    refine h3' _ (fun hx ↦ ?_) fun p hp i r e hi hx ↦ ?_
    · have := H.stkR.mp hx
      omega
    · rcases hlim p hp with ⟨h0, -⟩ | ⟨i', r', e', hi', h4, h5⟩
      · omega
      · obtain rfl : i = i' := by omega
        rw [hi] at hi'
        cases hi'
        have hw' := (hE.map r (List.mem_of_getElem? hi)).2.1
        rcases h5 (slot m0 F o) ((inRange_iff hw').mpr (by omega)) with hx | ⟨b', hb', hx⟩
        · exact hst.2.2 ⟨_, List.mem_cons_self, hx⟩
        · exact (h.own_src hb' hx).elim hst.1 fun ⟨r, hr', hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr', hin⟩

/-- **The GOT slot of a library function** at a cut: a region that holds the function's address. -/
theorem got_region (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) {l : Label} (hl : l ∈ runtimeSyms) :
    Extra S m0 st.data [(gotAddr l, 8)] ∧ WordAt st.data.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (Kraken.label! l).toBitVec.toNat := by
  obtain ⟨freed, -, hD, -⟩ := h.run
  have hG : GotSlots σ' st.data.dmem := hD.1.2.2
  obtain ⟨h1, h2, h3⟩ := hG.1 l hl
  have hoff : ∀ q, InRange (gotAddr l) 8 q → ¬ scratchRet m0 S q := fun q hq hs ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact H.rt.2.2.2.2.2 l hl i hi hs
  exact ⟨⟨fun r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨fun i hi ↦ by simpa using h1.1 i hi, h2, Nat.succ_pos 7⟩, fun r hr ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact hoff, List.pairwise_singleton _ _⟩, by rw [show gotAddr l + BitVec.ofNat 64 0 = gotAddr l from BitVec.add_zero _]; exact h1⟩

end

section
variable [Host] {m0 : MachineData} {F k : Nat} {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {lf : Leaf} {es : List (BitVec 64 × Nat)}

/-- A word of the frame at a leaf. -/
theorem wide_fr (hA : WideAt m0 F es A g) (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} {v : Sym} (h : hasWord A lf.S 0 (o + 8) v = true) :
    WordAt st'.data.dmem (slot m0 F o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have h1 := leaf_word hl.1 h (b := rspOf m0 - BitVec.ofNat 64 (F + 8)) (n := F + 16) (by rw [show A.regions g = _ from hA]; rfl)
  rwa [base_slot] at h1

/-- A word of another region at a leaf. -/
theorem wide_word (hA : WideAt m0 F es A g) (hl : lf.Holds (A.envAt k g st.data) k st') {i o : Nat} {r : BitVec 64 × Nat} {v : Sym} (h : hasWord A lf.S (i + 1) o v = true) (hi : es[i]? = some r) :
    WordAt st'.data.dmem (r.1 + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat :=
  leaf_word hl.1 h (b := r.1) (n := r.2) (by rw [show A.regions g = _ from hA, List.getElem?_cons_succ, hi])

end

end

end ProverAsm.Whir.Rec.Kit
