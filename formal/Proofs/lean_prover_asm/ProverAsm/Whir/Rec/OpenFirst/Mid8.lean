module

public import ProverAsm.Whir.Rec.OpenFirst.Mid
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Heavy

/-!
# The openings of level 0: walks that also read the stack argument

As `mid_walk` and `mid_leaf`, for a template whose region `0` also has the 8 bytes of the call's argument on the stack (`7824(%rsp)`, the address of the `ProverState`). The other regions are parts of held
blocks.

- `Mid8At`: the regions of the template.
- `Mid.word8`: a word of the frame or the argument that the stretch does not write.
- `mid_match8`: the template holds. `mid_walk8`, `mid_leaf8`: a walk, and what stays at its leaf. `fr8`, `word8`: a word of the frame, and one of another region, at a leaf.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit

set_option linter.unusedSectionVars false

@[expose] public section

/-- The regions of a template: the frame with the stack argument, then `es`. -/
def Mid8At (m0 : MachineData) (es : List (BitVec 64 × Nat)) (A : Cut2) (g : Nat → BitVec 64) : Prop :=
  A.regions g = (rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16 + 8) :: es

/-- Each region is in a held block. -/
def InOwn (own es : List (BitVec 64 × Nat)) : Prop := ∀ r ∈ es, ∃ b ∈ own, ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q

/-- **What a state inside a loop keeps** of the loop's start `mA`, and R14. -/
structure Mid [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (mA : MachineData) (L : List (Nat × Nat)) (R : List (BitVec 64 × Nat)) (f : Nat) (m : MachineData) : Prop
    extends MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f m where
  r14 : reg m .r14 = reg mA .r14

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA m : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {f f' k : Nat} {A : Cut2} {s0 st st' : MachineState}
  {es : List (BitVec 64 × Nat)} {rs ws : List (BitVec 64)} {g : Nat → BitVec 64}

theorem Mid.start (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own mA) : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f mA :=
  ⟨MidF.start h, rfl⟩

theorem InOwn.nil : InOwn own [] := fun _ h ↦ absurd h List.not_mem_nil

theorem extra_nil : Extra S m0 m [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩

theorem base8 (hA : Mid8At m0 es A g) {d : MachineData} : (A.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by
  show (((A.regions g)[0]?).map (·.1)).getD 0 = _
  rw [show A.regions g = _ from hA]
  rfl

theorem base8' (hA : Mid8At m0 es A g) {d : MachineData} {i : Nat} {r : BitVec 64 × Nat} (h : es[i]? = some r) : (A.envAt k g d).base (i + 1) = r.1 := by
  show (((A.regions g)[i + 1]?).map (·.1)).getD 0 = _
  rw [show A.regions g = _ from hA, List.getElem?_cons_succ, h]
  rfl

theorem ptr8 (hA : Mid8At m0 es A g) {d : MachineData} (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g d) = slot m0 recFrame o := by
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [base8 hA, BitVec.ofInt_natCast, base_slot]

/-- A word of the frame at a leaf. -/
theorem fr8 (hA : Mid8At m0 es A g) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} {v : Sym} (h : hasWord A lf.S 0 (o + 8) v = true) :
    FrWord m0 o (v.eval (A.envAt k g st.data)).toNat st'.data := by
  have h1 := leaf_word hl.1 h (b := rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (n := recFrame + 16 + 8) (by rw [show A.regions g = _ from hA]; rfl)
  rwa [base_slot] at h1

/-- A word of another region at a leaf. -/
theorem word8 (hA : Mid8At m0 es A g) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {i o : Nat} {r : BitVec 64 × Nat} {v : Sym} (h : hasWord A lf.S (i + 1) o v = true) (hi : es[i]? = some r) :
    WordAt st'.data.dmem (r.1 + BitVec.ofNat 64 o) 8 (v.eval (A.envAt k g st.data)).toNat :=
  leaf_word hl.1 h (b := r.1) (n := r.2) (by rw [show A.regions g = _ from hA, List.getElem?_cons_succ, hi])

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
include H hAr

/-- The bytes of the frame and of the argument are data memory. -/
theorem slot_map (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (hS : recFrame + 8 ≤ S) {i : Nat} (hi : i < recFrame + 16 + 8) :
    (m.dmem.get? (rspOf m0 - BitVec.ofNat 64 (recFrame + 8) + BitVec.ofNat 64 i)).isSome := by
  have h1 := H.rsp
  have h2 := hAr.wrap
  have h3 := H.sub hS
  by_cases hi' : i < recFrame + 16
  · refine h.stk_map H (H.stkR.mpr ?_)
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3]
    omega
  · have e : rspOf m0 - BitVec.ofNat 64 (recFrame + 8) + BitVec.ofNat 64 i = off (off (rspOf m0) 8) (i - recFrame - 16) := by
      have e1 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, off, toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
      omega
    rw [e]
    obtain ⟨freed, hf, -, hK⟩ := h.run
    have hst := hAr.still (i - recFrame - 16) (by omega)
    exact hK _ (fun hx ↦ hx.elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ (hf r hr), hin⟩) (hAr.map _ (by omega))

theorem wf8 (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own st.data) (hS : recFrame + 8 ≤ S) (hA : Mid8At m0 es A g) (hE : Extra S m0 st.data es) (hO : InOwn own es) :
    (A.envAt k g st.data).WFRo := by
  have h1 := H.rsp
  have h2 := hAr.wrap
  have h3 := H.sub hS
  have hw : NoWrap (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16 + 8) := by unfold NoWrap; rw [h3]; omega
  refine wf_of (fun r hr' ↦ ?_) ?_
  · rw [show A.regions g = _ from hA] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨fun i hi ↦ slot_map H hAr h hS hi, hw⟩
    · exact ⟨(hE.map r hr').1, (hE.map r hr').2.1⟩
  · rw [show A.regions g = _ from hA]
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ Fragment.apart_of_disjoint (Nat.succ_pos _) (hE.map r hr).2.2 hw (hE.map r hr).2.1 fun q hq hq' ↦ ?_, hE.apart⟩
    obtain ⟨b, hb, hin⟩ := hO r hr
    have hq := (inRange_iff hw).mp hq
    rw [h3] at hq
    by_cases hx : q.toNat < (rspOf m0).toNat + 8
    · exact hE.stk r hr q hq' (H.stkR.mpr (by omega))
    · have e : q = off (off (rspOf m0) 8) (q.toNat - (rspOf m0).toNat - 8) := by
        have e1 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
        apply BitVec.eq_of_toNat_eq
        rw [off, toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
        omega
      have hst := hAr.still (q.toNat - (rspOf m0).toNat - 8) (by omega)
      rw [← e] at hst
      exact (h.own_src hb (hin q hq')).elim hst.1 fun ⟨r, hr', hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr', hin⟩

/-- A word of the frame, or the argument, that the stretch does not write. -/
theorem Mid.word8 (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f m) (hS : recFrame + 8 ≤ S) {o : Nat} (hc : clear L o = true) (ho : o + 8 ≤ recFrame + 8 + 8) :
    FrWord m0 o (fv m0 mA o) m := by
  refine ⟨fun i hi ↦ ?_, (Eqs.ofFrame h.frame hc (by omega)).word⟩
  have := slot_map H hAr h.kept hS (i := o + 8 + i) (by omega)
  rwa [show BitVec.ofNat 64 (o + 8 + i) = BitVec.ofNat 64 (o + 8) + BitVec.ofNat 64 i from BitVec.ofNat_add _ _, ← BitVec.add_assoc, base_slot] at this

/-- **The template holds**, where its registers and words do. `us` are the words that it takes from `mA`. -/
theorem mid_match8 (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R recFrame st.data) (hS : recFrame + 8 ≤ S)
    (hA : Mid8At m0 es A (mg m0 mA es rs ws)) {rgs : List (Reg64 × NativeRustcX64.Sym)} {us os : List Nat} {wds : List Write} (hrg : A.regs = (.rsp, .ptr 0 (8 : Nat)) :: rgs)
    (hwd : A.words = (us.map fun o ↦ fw o (.var (1000 + o))) ++ wds) (hus : (us.all fun o ↦ clear L o && Nat.ble (o + 8) 7832) = true) (hbd : A.bounds = os.map fun o ↦ alignFactAt 0 (o + 8) 16)
    (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < recFrame) (hlb : A.labels = []) (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (A.envAt k (mg m0 mA es rs ws) st.data)) rgs)
    (hwds : AllOf (fun w ↦ w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (mg m0 mA es rs ws) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (mg m0 mA es rs ws) st.data)).toNat) wds)
    (hal : AllOf (fun p ↦ p.1.eval (A.envAt k (mg m0 mA es rs ws) st.data) = (A.envAt k (mg m0 mA es rs ws) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : AllOf (fun p ↦ VecOk (A.envAt k (mg m0 mA es rs ws) st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs) :
    Match (A.envAt k (mg m0 mA es rs ws) st.data) A.S st.data := by
  have hfr : recFrame = 7816 := rfl
  refine Cut2.match_of (fun p hp' ↦ ?_) (fun w hw' i hi ↦ ?_) (fun p hp' ↦ absurd (hlb ▸ hp') List.not_mem_nil) (fun p hp' ↦ mem_of_allOf hal hp')
    (fun p hp' ↦ mem_of_allOf hv hp') fun p hp' ↦ ?_
  · rw [hrg] at hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · refine h.kept.rsp.trans ((ptr8 hA 0).trans ?_).symm
      simp [slot]
    · exact mem_of_allOf hregs hp'
  · have key : w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (mg m0 mA es rs ws) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (mg m0 mA es rs ws) st.data)).toNat := by
      rw [hwd] at hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw'
        have := List.all_eq_true.mp hus o ho
        simp only [Bool.and_eq_true, Nat.ble_eq] at this
        refine ⟨rfl, ?_⟩
        have hx := Mid.word8 H hAr h hS this.1 (by omega)
        rw [show (A.envAt k (mg m0 mA es rs ws) st.data).base (fw o (.var (1000 + o))).r = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) from base8 hA]
        rw [show (fw o (.var (1000 + o))).off = o + 8 from rfl, base_slot]
        have e : (NativeRustcX64.Sym.eval (A.envAt k (mg m0 mA es rs ws) st.data) (fw o (.var (1000 + o))).v).toNat = fv m0 mA o := by
          show (mg m0 mA es rs ws (1000 + o)).toNat = _
          unfold mg
          rw [ite_eq_left (Nat.le_add_right 1000 o), Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (fv_lt o)
        rw [e]
        exact hx
      · exact mem_of_allOf hwds hw'
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact known_word key.2 (by omega)
  · rw [hbd] at hp'
    obtain ⟨o, hm, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨ho, hoF⟩ := hos o hm
    have h16 := H.align
    have h1 := H.rsp
    have hlt := (rspOf m0).isLt
    show (BinOp.apply .and .W64 ((Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k (mg m0 mA es rs ws) st.data)) (BitVec.ofNat 64 15)).toNat < 1
    rw [ptr8 hA]
    have e : (slot m0 recFrame o).toNat = (rspOf m0).toNat - recFrame + o := H.slot_nat hAr.wrap (by omega) (by omega)
    have h0 : (slot m0 recFrame o).toNat % 16 = 0 := by omega
    rw [and_15, h0]
    decide

/-- **A walk.** `us` are the words that its template takes from `mA`. -/
theorem mid_walk8 (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R recFrame st.data) (hS : recFrame + 8 ≤ S) {code : List Directive}
    (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hA : Mid8At m0 es A (mg m0 mA es rs ws)) (hE : Extra S m0 st.data es)
    (hO : InOwn own es) (hpc : st.pc = Host.addrOf (k + A.i)) {rgs : List (Reg64 × NativeRustcX64.Sym)} {us os : List Nat} {wds : List Write} (hrg : A.regs = (.rsp, .ptr 0 (8 : Nat)) :: rgs)
    (hwd : A.words = (us.map fun o ↦ fw o (.var (1000 + o))) ++ wds) (hus : (us.all fun o ↦ clear L o && Nat.ble (o + 8) 7832) = true) (hbd : A.bounds = os.map fun o ↦ alignFactAt 0 (o + 8) 16)
    (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < recFrame) (hlb : A.labels = []) (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (A.envAt k (mg m0 mA es rs ws) st.data)) rgs)
    (hwds : AllOf (fun w ↦ w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k (mg m0 mA es rs ws) st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k (mg m0 mA es rs ws) st.data)).toNat) wds)
    (hal : AllOf (fun p ↦ p.1.eval (A.envAt k (mg m0 mA es rs ws) st.data) = (A.envAt k (mg m0 mA es rs ws) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : AllOf (fun p ↦ VecOk (A.envAt k (mg m0 mA es rs ws) st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (mg m0 mA es rs ws) st.data) k) lv) (hr : Reaches s0 st) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (mg m0 mA es rs ws) st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  walk_step hp hw hpc (wf8 H hAr h.kept hS hA hE hO) (mid_match8 H hAr h hS hA hrg hwd hus hbd hos hlb hregs hwds hal hv) hret hr cont

/-- **What stays at a leaf of such a walk.** A range that it writes is in the frame, in the ranges `L`, or in a part of a held block that is none of `R`. -/
theorem mid_leaf8 (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R recFrame st.data) (hS : recFrame + 8 ≤ S) (hA : Mid8At m0 es A g) (hE : Extra S m0 st.data es) (hO : InOwn own es)
    (hR : ∀ b ∈ R, b = (ps, proverStateBytes) ∨ b ∈ own) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int)))
    (ho : o + f' = recFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true) (hL : within (frOf lim) L = true)
    (hlim : AllOf (fun p ↦ (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ b ∈ own, b ∉ R ∧ ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q) lim)
    (h14 : lf.S.reg .r14 = some (.reg .r14) := by rfl) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA L R f' st'.data ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, ∀ i r, p.1 = i + 1 → es[i]? = some r → ¬ (r.1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < r.1.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hfr : recFrame = 7816 := rfl
  have hr := H.rsp
  have hb : (A.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16 + 8) := by rw [show A.regions g = _ from hA]; rfl
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    rw [h0, base8 hA, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  obtain ⟨h1, h2, h3⟩ := leaf_keep (A := 8) H hAr h.kept (by omega) hS (env := A.envAt k g st.data) rfl rfl (wf8 H hAr h.kept hS hA hE hO) hb hl.1 hrsp hw fun p hp ↦ (mem_of_allOf hlim hp).imp_right
    fun ⟨i, r, e, hi, h4, b, hb, _, h5⟩ ↦ ⟨by omega, fun b' n hx ↦ by
      have hx : (A.regions g)[p.1]? = some (b', n) := hx
      rw [show A.regions g = _ from hA, e, List.getElem?_cons_succ, hi] at hx
      cases hx
      exact ⟨h4, fun q hq ↦ .inr ⟨b, hb, h5 q hq⟩⟩⟩
  have h3' : ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, ∀ i r, p.1 = i + 1 → es[i]? = some r → ¬ (r.1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < r.1.toNat + p.2.2)) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦
    h3 q hq fun p hp h0 b n hb' ↦ by
      obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hb' : (A.regions g)[p.1]? = some (b, n) := hb'
      rw [show A.regions g = _ from hA, e, List.getElem?_cons_succ] at hb'
      exact hx p hp i (b, n) e hb'
  refine ⟨⟨⟨h1, (h.frame.trans h2).mono ?_, h.same.trans fun b hb q hq ↦ ?_⟩, (leaf_reg hl h14).trans h.r14⟩, h3'⟩
  · refine List.all_eq_true.mpr fun r hr ↦ ?_
    rcases List.mem_append.mp hr with hr | hr
    · refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, ?_⟩))
      simp
    · exact List.all_eq_true.mp hL r hr
  · have hoff : ¬ scratchRet m0 S q := (hR b hb).elim (fun e hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ h.kept.own_stk H hx hq
    refine h3' q hoff fun p hp i r e1 e2 hx ↦ ?_
    rcases mem_of_allOf hlim hp with ⟨h0, -⟩ | ⟨i', r', e1', e2', e3, b', hb', hn, hin⟩
    · omega
    · obtain rfl : i = i' := by omega
      rw [e2] at e2'
      cases e2'
      have hq' := hin q ((inRange_iff (hE.map r (List.mem_of_getElem? e2)).2.1).mpr (by omega))
      rcases hR b hb with e | hb
      · subst e
        exact h.kept.own_ps H hb' hq' hq
      · exact hn (live_eq h.kept.la (h.kept.own.live _ hb) (h.kept.own.live _ hb') hq hq' ▸ ‹b ∈ R›)

end

end

end ProverAsm.Whir.Rec.OpenFirst
