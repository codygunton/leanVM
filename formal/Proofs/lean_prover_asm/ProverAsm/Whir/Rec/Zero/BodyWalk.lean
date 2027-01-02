module

public import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# Steps of a body whose `IN_TASK` is set or not (x86-64)

`Open/Calls/Body.lean` has these for the opening. Here they are for any frame of `F` bytes, as the recursive prover has one.

- `Bd`: what the cut keeps, said of the state with `IN_TASK` cleared. `bd_of`, `Bd.out`: in and out.
- `BdStay`: what a step leaves as it was: the frame outside the ranges `L`, the blocks `bs`, the `ProverState`.
- `bd_leaf`, `bd_walk`: a walk of the body, which may write its frame, `IN_TASK` and the blocks `wr`.
- `ck_walk`: the same with `IN_TASK` clear.
- `Bd.frame`, `Bd.seen`: regions of a template.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What the cut keeps**, with `IN_TASK` set or not: `CallKept` for the cleared state, and `IN_TASK` is data memory. -/
structure Bd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (f : Nat) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own (Clr tb m)
  map : (m.dmem.get? (itAt tb)).isSome

/-- **What a step leaves as it was**: the frame of `F` bytes outside `L`, the blocks `bs`, the `ProverState`. -/
structure BdStay (m0 : MachineData) (F : Nat) (ps : BitVec 64) (L : List (Nat × Nat)) (bs : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop where
  frame : FrSame m0 F (F + 8 + 8) L d d'
  own : OwnSame bs d d'
  state : ∀ q, InRange ps proverStateBytes q → d'.get? q = d.get? q

/-- What a leaf may write: the frame below the saved registers, `IN_TASK`, and the blocks `wr`. -/
def LimBd [Kraken.Labels] (F : Nat) (A : Cut2) (g : Nat → BitVec 64) (tb : BitVec 64) (wr : List (BitVec 64 × Nat)) (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ F) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ((b = itAt tb ∧ n = 1) ∨ ∃ b' ∈ wr, ∀ q, InRange b n q → InRange b'.1 b'.2 q))

end

public section

theorem BdStay.trans {m0 : MachineData} {F : Nat} {ps : BitVec 64} {L L' : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {d d' d'' : DataMem} (h : BdStay m0 F ps L bs d d') (h' : BdStay m0 F ps L' bs d' d'') :
    BdStay m0 F ps (L ++ L') bs d d'' := ⟨h.frame.trans h'.frame, h.own.trans h'.own, fun q hq ↦ (h'.state q hq).trans (h.state q hq)⟩

theorem BdStay.refl {m0 : MachineData} {F : Nat} {ps : BitVec 64} {bs : List (BitVec 64 × Nat)} {d : DataMem} : BdStay m0 F ps [] bs d d := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem BdStay.weaken {m0 : MachineData} {F : Nat} {ps : BitVec 64} {L L' : List (Nat × Nat)} {bs bs' : List (BitVec 64 × Nat)} {d d' : DataMem} (h : BdStay m0 F ps L bs d d') (hs : ∀ b ∈ bs', b ∈ bs)
    (hl : (L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : BdStay m0 F ps L' bs' d d' := ⟨h.frame.mono hl, h.own.sub hs, h.state⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own wr : List (BitVec 64 × Nat)} {F f f' : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {rs : List (BitVec 64 × Nat)} {q : BitVec 64}

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : F + 8 ≤ S)
include H hS

theorem bd_same {m' : MachineData} (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) (hF : 48 ≤ F) (hsp : rspOf m' = rspOf m)
    (hdf : m'.df = m.df) (hq : ∀ q, m'.dmem.get? q = m.dmem.get? q) : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m' :=
  h.walk H (by omega) (hsp.trans h.rsp) hdf (fun q hm ↦ by rw [hq q]; exact hm) (W := fun _ ↦ False) (fun q _ ↦ hq q) fun _ hx ↦ hx.elim

/-- **With `IN_TASK` clear the two are one.** -/
theorem bd_of (hF : 48 ≤ F) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) : Bd rt S σ T pool wp tb cell sc blocks ps m0 f σ' lines own m := by
  have h0 := task_zero h.inTask
  refine ⟨bd_same H hS h hF rfl rfl fun q ↦ ?_, by rw [h0]; rfl⟩
  rw [clr_get]
  by_cases hq : q = itAt tb
  · rw [ite_eq_left hq, hq, h0]
  · rw [ite_eq_right hq]

theorem Bd.out (h : Bd rt S σ T pool wp tb cell sc blocks ps m0 f σ' lines own m) (hF : 48 ≤ F) (h0 : m.dmem.get? (itAt tb) = some 0) : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m := by
  refine bd_same H hS h.kept hF rfl rfl fun q ↦ ?_
  rw [clr_get]
  by_cases hq : q = itAt tb
  · rw [ite_eq_left hq, hq, h0]
  · rw [ite_eq_right hq]

variable (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
include hAr

theorem Bd.frame (h : Bd rt S σ T pool wp tb cell sc blocks ps m0 f σ' lines own m) : Mapped m.dmem (frameReg m0 F 8).1 (frameReg m0 F 8).2 := fun i hi ↦ by
  have := frameReg_map H hAr h.kept hS i hi
  by_cases hq : (frameReg m0 F 8).1 + BitVec.ofNat 64 i = itAt tb
  · rw [hq]; exact h.map
  · rwa [clr_ne hq] at this

omit hS in
/-- A part of a held block. -/
theorem Bd.seen (h : Bd rt S σ T pool wp tb cell sc blocks ps m0 f σ' lines own m) {b : BitVec 64 × Nat} (hb : b ∈ own) {o n : Nat} (hn : o + n ≤ b.2) (h0 : 0 < n) : Seen S m0 8 m.dmem (off b.1 o, n) := by
  have hs := own_seen H hAr h.kept hb (Nat.le_refl _) (show 0 < b.2 by omega)
  have hs : Seen S m0 8 m.dmem b := ⟨hs.pos, hs.noWrap, fun i hi ↦ by
    by_cases hq : b.1 + BitVec.ofNat 64 i = itAt tb
    · rw [hq]; exact h.map
    · rw [← clr_ne hq]; exact hs.map i hi, hs.stack, hs.args⟩
  exact hs.part hn h0

/-- **The cut's facts at a leaf.** -/
theorem bd_leaf {st' : MachineState} (h : Bd rt S σ T pool wp tb cell sc blocks ps m0 F σ' lines own st.data) (hF : 48 ≤ F)
    (hwf : (A.envAt k g st.data).WFRo) (h0 : (A.regions g)[0]? = some (frameReg m0 F 8)) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hwr : ∀ b ∈ wr, b ∈ own)
    {o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = F + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true) (hlim : LimBd F A g tb wr lim) :
    Bd rt S σ T pool wp tb cell sc blocks ps m0 f' σ' lines own st'.data ∧ BdStay m0 F ps (frOf lim) (own.filter (· ∉ wr)) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have h1 := H.rsp
  have h2 : (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat = (rspOf m0).toNat - (F + 8) := H.sub hS
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ ∃ p ∈ lim, ∃ b n, (A.regions g)[p.1]? = some (b, n) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2 := hl.1.sameOutside_within hwf hw
  have hk : Kept st.data.dmem st'.data.dmem := hl.1.kept_ro hwf
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h3 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    have h4 : (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (F + 8) := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [h0]
      rfl
    rw [h3, h4, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
    omega
  have inr : ∀ {p : Nat × Nat × Nat} {b n q}, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n → b.toNat + p.2.1 ≤ q.toNat → q.toNat < b.toNat + p.2.2 → InRange b n q := fun hb h6 h3 h4 ↦
    (inRange_iff (hwf.noWrap _ _ _ hb)).mpr (by omega)
  refine ⟨⟨h.kept.walk H (by omega) hrsp hl.1.df (fun q hm ↦ ?_) (W := fun q ↦ Mine S ps own m0 q) (fun q hq ↦ ?_) fun _ h ↦ h, hk _ h.map⟩, ⟨fun i hi hr ↦ hs _ fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_,
    fun b0 hb0 q hq ↦ hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_, fun q hq ↦ hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_⟩, fun q hq hr ↦ hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_⟩
  · rw [clr_get] at hm ⊢
    by_cases hq : q = itAt tb
    · rw [ite_eq_left hq]; rfl
    · rw [ite_eq_right hq] at hm ⊢
      exact hk q hm
  · rw [clr_get, clr_get]
    by_cases hx : q = itAt tb
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
      refine hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ hq ?_
      rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
      · rw [hp0, h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have h3 : (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.1 ≤ q.toNat := h3
        have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.2 := h4
        refine .inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩
        have := (H.pushes (by omega)).mp hx
        omega
      · obtain ⟨h6, h7⟩ := h5 b n hb
        have hq := inr hb h6 h3 h4
        rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
        · exact absurd (one_eq hq) hx
        · exact .inr (.inr ⟨b', hwr b' hb', h7 q hq⟩)
  · have hn := H.slot_nat hAr.wrap (F := F) (by omega) hi
    have hst := slot_cases H hAr (F := F) (by omega) hi
    rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h3 : (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.1 ≤ (slot m0 F i).toNat := h3
      have h4 : (slot m0 F i).toNat < (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.2 := h4
      have := hr (p.2.1 - 8, p.2.2 - 8) (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hp0]⟩, rfl⟩)
      simp only at this
      omega
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hq := inr hb h6 h3 h4
      rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
      · exact hst.2.1 (one_eq hq)
      · exact (h.kept.own_src (hwr b' hb') (h7 _ hq)).elim hst.1.1 fun ⟨r, hr', hin⟩ ↦ hst.1.2.2 ⟨r, List.mem_cons_of_mem _ hr', hin⟩
  · obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb0
    have hns := h.kept.own_stk H hb1 hq
    rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h3 : (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.1 ≤ q.toNat := h3
      have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.2 := h4
      exact hns (H.stkR.mpr (by omega))
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hq' := inr hb h6 h3 h4
      rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
      · exact h.kept.own_task H hb1 (by rw [one_eq hq'] at hq; exact hq)
      · exact of_decide_eq_true hb2 (own_eq h.kept hb1 (hwr b' hb') hq (h7 q hq') ▸ hb')
  · rcases hlim p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have h3 : (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.1 ≤ q.toNat := h3
      have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.2 := h4
      exact H.stk_blocks (H.stkR.mpr (by omega)) ⟨_, List.mem_cons_self, hq⟩
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hq' := inr hb h6 h3 h4
      rcases h7 with ⟨rfl, rfl⟩ | ⟨b', hb', h7⟩
      · rw [one_eq hq'] at hq
        exact H.task_blocks ⟨_, List.mem_cons_self, hq⟩
      · exact h.kept.own_ps H (hwr b' hb') (h7 q hq') hq
  · by_cases hp0 : p.1 = 0
    · rcases hlim p hp with ⟨-, h5⟩ | ⟨h5, -⟩
      · rw [hp0, h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have h3 : (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.1 ≤ q.toNat := h3
        have h4 : q.toNat < (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat + p.2.2 := h4
        exact hq (H.stkR.mpr (by omega))
      · exact h5 hp0
    · rcases hlim p hp with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact hp0 h5
      · exact hr p hp hp0 b n hb (inr hb (h5 b n hb).1 h3 h4)

/-- **A walk of the body** from a template with the frame and the regions `rs`; `wr` are the blocks that it writes. -/
theorem bd_walk {code : List Directive} (hpl : Placed code k) (h : Bd rt S σ T pool wp tb cell sc blocks ps m0 F σ' lines own st.data) (hF : 48 ≤ F) (wr : List (BitVec 64 × Nat)) (hwr : ∀ b ∈ wr, b ∈ own)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hbd : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hrs : A.regions g = frameReg m0 F 8 :: rs) (hr : ∀ r ∈ rs, Seen S m0 8 st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = F + 8 → writesWithin lf.S lim = true → LimBd F A g tb wr lim →
        Bd rt S σ T pool wp tb cell sc blocks ps m0 f' σ' lines own st'.data ∧ BdStay m0 F ps (frOf lim) (own.filter (· ∉ wr)) st.data.dmem st'.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hfm := h.frame H hS hAr
  refine walk_all (F := F) (n := 8) H hAr hS hfm hpl hw hv hbd hrs hr hp hpc hregs hwords hlab hal hret hs
    (allOf_of_forall fun lf hlf st' hl hr' ↦ mem_of_allOf cont hlf st' hl hr' fun lim hsp ho hwn hlim ↦ ?_)
  exact bd_leaf H hS hAr h hF (tmpl_wf H hAr hS hfm hrs hr hp) (by rw [hrs]; rfl) hl hwr hsp ho hwn hlim

/-- **A walk of the body with `IN_TASK` clear**: as `bd_walk`, for a walk that does not write `IN_TASK`. `K` gives a leaf's facts from the ranges that it writes. -/
theorem ck_walk {code : List Directive} (hpl : Placed code k) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines own st.data) (hF : 48 ≤ F) (wr : List (BitVec 64 × Nat)) (hwr : ∀ b ∈ wr, b ∈ own)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hbd : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hrs : A.regions g = frameReg m0 F 8 :: rs) (hr : ∀ r ∈ rs, Seen S m0 8 st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' →
      (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = F + 8 → writesWithin lf.S lim = true →
        (∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ F) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∃ b' ∈ wr, ∀ q, InRange b n q → InRange b'.1 b'.2 q)) →
        CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines own st'.data ∧ BdStay m0 F ps (frOf lim) (own.filter (· ∉ wr)) st.data.dmem st'.data.dmem ∧
          ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine bd_walk H hS hAr hpl (bd_of H hS hF h) hF wr hwr hw hv hbd hrs hr hp hpc hregs hwords hlab hal hret hs (allOf_of_forall fun lf hlf st' hl hr' K ↦ mem_of_allOf cont hlf st' hl hr' fun lim hsp ho hwn hlim ↦ ?_)
  obtain ⟨b1, b2, b3⟩ := K lim hsp ho hwn fun p hp ↦ (hlim p hp).imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, fun b n hb ↦ ⟨(h2 b n hb).1, .inr (h2 b n hb).2⟩⟩
  refine ⟨b1.out H hS hF ((b3 _ H.taskOff.1 fun p hp hp0 b n hb hq ↦ ?_).trans (task_zero h.inTask)), b2, b3⟩
  rcases hlim p hp with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hp0 h1
  · obtain ⟨-, b', hb', h3⟩ := h2 b n hb
    exact h.own_task H (hwr b' hb') (h3 _ hq)

end

#guard_axioms bd_walk
#guard_axioms ck_walk

end

end ProverAsm.Whir.Open
