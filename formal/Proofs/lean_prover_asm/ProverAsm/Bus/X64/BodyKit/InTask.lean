module

public import ProverAsm.Bus.X64.BodyKit.Site
public import ProverAsm.Bus.X64.BodyKit.Stage
import ProverAsm.Heavy

/-!
# The body while `IN_TASK` is set

A dispatch sets the thread's byte `IN_TASK` and clears it at its end. `BodyKept` has it clear, so between the two stores the steps speak of the state with the byte cleared (`clr`): it has what a cut keeps.

- `BodyKept.set`, `BodyKept.unset`: into such a stretch and out of it.
- `task_walk`: a walk there, whose leaves write the frame and `IN_TASK` alone.
- `task_call`: a call there that writes a part of the frame and keeps the live blocks. `task_call_new`: one that writes held blocks and keeps new ones.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut

set_option linter.unusedSectionVars false

@[expose] public section

/-- The state `m` with the byte at `a` cleared. -/
def clr (a : BitVec 64) (m : MachineData) : MachineData := { m with dmem := m.dmem.insert a 0 }

/-- **The leaf writes the ranges `lim` of the frame, a callee's return address, the one byte of region `j` and the first `w.2` bytes of region `w.1` alone**, and has RSP at offset `o` of region `0`. -/
def TaskLeaf [LocalArea] (S : SState) (j : Nat) (w : Nat × Nat) (o : Nat) (lim : List (Nat × Nat)) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 (o : Nat))) && (writesWithin S ((w.1, 0, w.2) :: (j, 0, 1) :: (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) && lim.all fun r ↦ Nat.ble (r.2 + 8) frameSize)

end

public section

section
variable {a q : BitVec 64} {m s : MachineData}

theorem clr_self : (clr a m).dmem.get? a = some 0 := by
  show (m.dmem.insert a 0).get? a = _
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert_self]

theorem clr_off (h : q ≠ a) : (clr a m).dmem.get? q = m.dmem.get? q := by
  show (m.dmem.insert a 0).get? q = _
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?]
  simp [Ne.symm h]

theorem clr_some (h : (m.dmem.get? a).isSome) : ((clr a m).dmem.get? q).isSome = (m.dmem.get? q).isSome := by
  by_cases e : q = a
  · rw [e, clr_self, h]; rfl
  · rw [clr_off e]

/-- From the cleared state to the state. -/
theorem taskStep_clr (h : (m.dmem.get? a).isSome) : TaskStep a (clr a m) m := ⟨fun _ hq ↦ (clr_off hq).symm, fun q hq ↦ by rwa [clr_some h] at hq⟩

/-- A word off the byte. -/
theorem clr_word {p : BitVec 64} {n v : Nat} (h : ∀ i < n, p + BitVec.ofNat 64 i ≠ a) : ProverAsm.Runtime.WordAt (clr a m).dmem p n v ↔ ProverAsm.Runtime.WordAt m.dmem p n v :=
  ⟨fun hw ↦ hw.of_agree fun i hi ↦ (clr_off (h i hi)).symm, fun hw ↦ hw.of_agree fun i hi ↦ clr_off (h i hi)⟩

end

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)}
  {rw W : List (BitVec 64 × Nat)} {m0 m s : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' : Nat}

local notation "it" => tb + addrOf inTaskDtpoffLabel
local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc

/-- **The same memory.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.congr (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hS : 48 ≤ S)
    (hsp : rspOf s = rspOf m0 - BitVec.ofNat 64 f') (hdf : s.df = m.df) (hm : ∀ q, s.dmem.get? q = m.dmem.get? q) : Kept' f' blocks W m0 σ' lines' own s :=
  h.walk H hS hsp hdf (fun q hq ↦ by rwa [hm]) (X := fun _ ↦ False) (fun q _ ↦ hm q) fun _ hx ↦ hx.elim

theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.task_some (h : Kept' f blocks W m0 σ' lines' own m) : m.dmem.get? it = some 0 := by
  have := h.inTask.byte (i := 0) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- **`IN_TASK` is set.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.set (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) (hS : 48 ≤ S)
    (hsp : rspOf s = rspOf m) (hdf : s.df = m.df) (hm : TaskStep it m s) : Kept' f blocks W m0 σ' lines' own (clr it s) :=
  h.congr H hS (hsp.trans h.rsp) hdf fun q ↦ by
    by_cases e : q = it
    · rw [e, clr_self, h.task_some]
    · rw [clr_off e, hm.same q e]

/-- **`IN_TASK` is clear again.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.unset (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own (clr it s)) (hS : 48 ≤ S)
    (h0 : s.dmem.get? it = some 0) : Kept' f blocks W m0 σ' lines' own s :=
  h.congr H hS h.rsp rfl fun q ↦ by
    by_cases e : q = it
    · rw [e, clr_self, h0]
    · rw [clr_off e]

/-- `IN_TASK` is off the runtime's memory now. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.task_rt (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own m) : ¬ RtMem σ' T lines' m.dmem it := fun hx ↦
  (h.back hx).elim H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_append_right _ hr, hin⟩

/-- **The entry of a call while `IN_TASK` is set.** -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.task_pre (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : Kept' f blocks W m0 σ' lines' own (clr it s)) (hi : (s.dmem.get? it).isSome)
    (hg : GotApart it 1) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) : RtPre rt Sr σ' s := by
  obtain ⟨⟨a1, a2, a3⟩, -, -, a4, -, a5⟩ := h.rtPre H hf hSr
  have t := taskStep_clr hi
  have ho : ¬ σ'.own it := fun hx ↦ h.task_rt H (.inl hx)
  obtain ⟨b1, b2, b3⟩ := ProverX64V3Clmul.Runtime.RtAt.of_same h.run.1 t.kept t.same (fun q hq ↦ hq ▸ ho) fun l hl i hi e ↦ hg l hl i hi (by rw [e]; exact inRange_self Nat.one_pos)
  exact ⟨⟨a1, a2, fun i hi' ↦ by have := a3 i hi'; rwa [clr_some hi] at this⟩, b1, b2, a4, b3, a5⟩

end

section
variable [LocalArea] [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}

local notation "it" => tb + addrOf inTaskDtpoffLabel

/-- **A walk while `IN_TASK` may be set.** `j` is its region in the template; if the template has none, any number of no region. `w`: a region and the number of its first bytes that the leaves may write, `V`, in the held blocks. -/
theorem task_walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own (clr it st.data)) (hi : (st.data.dmem.get? it).isSome)
    {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : SepRo A.ro 1 rs) {j : Nat} (hj : ∀ r, (A.regions g)[j]? = some r → r = (it, 1)) {w : Nat × Nat} {V : BitVec 64 → Prop}
    (hw2 : ∀ r, (A.regions g)[w.1]? = some r → w.2 ≤ r.2 ∧ ∀ q, InRange r.1 w.2 q → V q) (hV : ∀ q, V q → InRegions own q) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', TaskLeaf lf.S j w o lim = true ∧ o + f' = depth m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Reaches s0 st1 →
      KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own (clr it st1.data) → (st1.data.dmem.get? it).isSome → FrSame m0 lim (clr it st.data).dmem (clr it st1.data).dmem →
      (∀ q, ¬ scratchRet m0 S q → ¬ V q → (clr it st1.data).dmem.get? q = (clr it st.data).dmem.get? q) → Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  have hb0 : (A.regions g)[0]? = some (frameReg m0) := by rw [hrs]; rfl
  have h1 := H.rsp
  have h2 := H.base_nat
  have h3 := H.room
  have h4 := H.depth
  have hsome := fun q ↦ clr_some (q := q) hi
  have wf0 : (A.envAt k g (clr it st.data)).WFRo := tmpl_wf (st := ⟨clr it st.data, st.pc⟩) H h hrs (fun r hm ↦ ⟨(hr r hm).pos, (hr r hm).noWrap, fun i hx ↦ by
    have := (hr r hm).map i hx
    rwa [← hsome] at this, (hr r hm).stack⟩) hp
  have hwf : (A.envAt k g st.data).WFRo := ⟨wf0.noWrap, fun r b n hx i hl ↦ by
    have := wf0.mapped r b n hx i hl
    exact (hsome _).symm.trans this, wf0.disjointOf⟩
  refine walk_step hpl hw hpc hwf (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hlab hal hv hb) hret hs (allOf_imp (fun lf hc st' hl hr' ↦ ?_) lv cont)
  · have := hwords w hw i hi
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  obtain ⟨o, lim, f', hok, hof, hc⟩ := hc
  simp only [TaskLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨ok1, ok2, ok3⟩ := hok
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have e0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ ok1
    have e1 : (A.envAt k g st.data).base 0 = frameBase m0 := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [hb0]
      rfl
    rw [e0, e1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h2]; omega), h2, H.sub (by omega)]
    omega
  have hk : Kept st.data.dmem st'.data.dmem := hl.1.kept_ro hwf
  have hsame := hl.1.sameOutside_within hwf ok2
  have hi' : (st'.data.dmem.get? it).isSome := hk _ hi
  have hsome' := fun q ↦ clr_some (q := q) hi'
  let X : BitVec 64 → Prop := fun q ↦ (frameBase m0).toNat ≤ q.toNat ∧ q.toNat < (frameBase m0).toNat + 8 ∨ ∃ r ∈ lim, r.2 + 8 ≤ frameSize ∧ (frameBase m0).toNat + (r.1 + 8) ≤ q.toNat ∧ q.toNat < (frameBase m0).toNat + (r.2 + 8)
  have hX : SameOutside (clr it st.data).dmem (clr it st'.data).dmem fun q ↦ X q ∨ V q := fun q hq ↦ by
    by_cases e : q = it
    · rw [e, clr_self, clr_self]
    rw [clr_off e, clr_off e]
    refine hsame q fun ⟨p, hp, b, n, hb, h5, h6⟩ ↦ ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨h7, h8⟩ := hw2 _ hb
      have hn := hwf.noWrap _ b n hb
      simp only at h5 h6 h7 h8
      exact hq (.inr (h8 q ((inRange_iff (by omega)).mpr (by omega))))
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hj _ hb)
      exact e (BitVec.eq_of_toNat_eq (by simp only at h5 h6; omega))
    have hbf : p.1 = 0 → b = frameBase m0 := fun hp0 ↦ by
      rw [hp0] at hb
      exact (Prod.mk.inj (Option.some.inj (hb.symm.trans hb0))).1
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain rfl := hbf rfl
      exact hq (.inl (.inl ⟨by simpa using h5, h6⟩))
    obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hp
    obtain rfl := hbf rfl
    exact hq (.inl (.inr ⟨r, hm, Nat.le_of_ble_eq_true (List.all_eq_true.mp ok3 r hm), h5, h6⟩))
  have hXm : ∀ q, X q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48 := fun q hq ↦ by
    rcases hq with hq | ⟨r, -, h7, hq⟩ <;> unfold frameSize at * <;> omega
  refine hc st' hl hr' (h.walk H (by omega) hrsp (hl.1.df.trans rfl) (fun q hq ↦ ?_) hX fun q hq ↦ ?_) hi' (fun i hl hr ↦ hX _ fun hq ↦ ?_) fun q hq hv ↦ hX q fun hx ↦ hx.elim (fun hx ↦ hq (H.stkR.mpr (by have := hXm q hx; omega))) hv
  · rw [hsome] at hq
    rw [hsome']
    exact hk q hq
  · rcases hq with hq | hq
    swap
    · exact .inr (.inr (hV q hq))
    have := hXm q hq
    exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  · have hn := H.gf_nat (o := i) (by omega)
    rcases hq with hq | hq
    · rcases hq with hq | ⟨r, hm, -, hq⟩
      · omega
      · have := hr r hm
        omega
    · obtain ⟨b, hb, hin⟩ := hV _ hq
      exact h.own_stk H hb hin (H.slot_stk (by omega))

/-- **A call while `IN_TASK` is set** that writes the `n` bytes at `o` of the frame, is given nothing and keeps the live blocks. -/
theorem task_call (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own (clr it st.data)) (hi : (st.data.dmem.get? it).isSome)
    (hg : GotApart it 1) (hSr : Sr + LocalArea.bytes + 112 ≤ S) {o n : Nat} (ho : o + n ≤ LocalArea.bytes) {σ'' : RtState} {m' : MachineData}
    (hp : RtPost rt Sr σ' σ'' (InRange (gf m0 o) n) st.data m') (hgift : NoGift σ' σ'' st.data) (hlive : σ''.live = σ'.live) (hdf : m'.df = false) (hh : HoleKept st.data m') (hsp : rspOf m' = rspOf st.data + 8#64) :
    KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own (clr it m') ∧ (m'.dmem.get? it).isSome ∧ (∀ r, calleeSaved r = true → reg m' r = reg st.data r) ∧
      FrSame m0 [(o, o + n)] (clr it st.data).dmem (clr it m').dmem ∧ OwnSame own (clr it st.data).dmem (clr it m').dmem ∧
      ∀ q, InRegions rw q → (clr it m').dmem.get? q = (clr it st.data).dmem.get? q := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  have hrt := h.task_rt H
  have ho' : ¬ σ'.own it := fun hx ↦ hrt (.inl hx)
  have t := taskStep_clr hi
  have ho2 : ¬ σ''.own it := fun hx ↦ (hgift _ hx).elim ho' (not_none_of_some hi)
  obtain ⟨⟨p1, p2⟩, p3, p4, p5, p6, p7, p8⟩ := hp
  have hi' : (m'.dmem.get? it).isSome := p2 _ (fun hx ↦ hx.elim ho' id) hi
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ gotAddr l + BitVec.ofNat 64 i = it := fun l hl i hi e ↦ hg l hl i hi (by rw [e]; exact inRange_self Nat.one_pos)
  have back : SameOutside m'.dmem (clr it m').dmem (· = it) := fun q hq ↦ clr_off hq
  obtain ⟨q3, q4, q7⟩ := ProverX64V3Clmul.Runtime.RtAt.of_same ⟨p3, p4, p7⟩ (fun q hq ↦ by rwa [clr_some hi']) back (fun q hq ↦ hq ▸ ho2) got
  have isn : ∀ q, ((clr it st.data).dmem.get? q).isNone = (st.data.dmem.get? q).isNone := fun q ↦ by
    have := clr_some (q := q) hi
    rw [← Option.not_isSome, this, Option.not_isSome]
  have isn' : ∀ q, ((clr it m').dmem.get? q).isNone = (m'.dmem.get? q).isNone := fun q ↦ by
    have := clr_some (q := q) hi'
    rw [← Option.not_isSome, this, Option.not_isSome]
  have hG : RtPostRel rt Sr σ' σ'' (InRange (gf m0 o) n) (fun _ ↦ False) (clr it st.data) (clr it m') := by
    refine ⟨⟨p1, fun q hq hm ↦ ?_⟩, q3, q4, fun q hq ↦ ?_, fun q hq ↦ ?_, q7, p8⟩
    · rw [clr_some hi] at hm
      rw [clr_some hi']
      exact p2 q hq hm
    · by_cases e : q = it
      · rw [e, clr_self, clr_self]
      · rw [clr_off e, clr_off e]
        refine p5 q fun hx ↦ hq ?_
        exact hx.imp_right (.imp_right (.imp_right fun hx ↦ by rwa [isn]))
    · rw [isn]
      exact p6 q hq
  have frm : ∀ q, InRange (gf m0 o) n q → ∃ i < n, q = gf m0 (o + i) := fun q hq ↦ ⟨_, hq, by rw [gf_add]; exact eq_add_off.symm⟩
  have hst : ∀ i < n, scratchRet m0 S (gf m0 (o + i)) := fun i hi ↦ H.slot_stk (by omega)
  have hsp' : rspOf (clr it m') = rspOf m0 - BitVec.ofNat 64 (depth m0) := by
    show rspOf m' = _
    have : rspOf st.data = _ := h.rsp
    rw [hsp, this, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  refine ⟨h.rtCall H (by omega) (by omega) hG hsp' hdf (fun q hq hn ↦ ?_) (old := []) (new := []) (own' := own) (fun b ↦ by rw [hlive]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun q hq ↦ ?_)
    (fun q hq hx ↦ ?_) (fun _ hx ↦ hx.elim) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup h), hi', p1,
    frSame_rt H h hSr hG fun i hi hq ↦ ?_, ownSame_rt H h (by omega) (by omega) hG (fun _ hb ↦ hb) fun b hb q hq hx ↦ ?_, fun q hq ↦ hG.2.2.2.1 q fun hx ↦ ?_⟩
  · rw [isn] at hn
    rw [isn']
    exact hh q hq hn
  · obtain ⟨i, hi, rfl⟩ := frm q hq
    have h4 := H.gf_nat (o := o + i) (by omega)
    exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  · obtain ⟨i, hi, rfl⟩ := frm q hq
    refine absurd ((hgift _ hx).imp_right fun hx ↦ .inl ?_) (h.stk_rt H (hst i hi))
    rwa [isn]
  · obtain ⟨j, hj, e⟩ := frm _ hq
    have h4 := H.gf_nat (o := i) (by omega)
    have h5 := H.gf_nat (o := o + j) (by omega)
    rw [e] at h4
    exact ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩
  · obtain ⟨i, hi, rfl⟩ := frm q hx
    exact h.own_stk H hb hq (hst i hi)
  · rcases hx with hx | hx | hx | hx
    · exact (h.back (.inl hx)).elim (H.rw_rt hq).2 (H.rw_blocks hq)
    · have h4 := (h.callee_stk H (by omega)).mp hx
      exact H.stk_blocks (H.stkR.mpr (by omega)) (inl_reg hq)
    · obtain ⟨i, hi, rfl⟩ := frm q hx
      exact H.stk_blocks (hst i hi) (inl_reg hq)
    · exact (h.back (.inr (.inl hx))).elim (H.rw_rt hq).2 (H.rw_blocks hq)

/-- **A call while `IN_TASK` is set that writes held blocks and keeps new ones**: it writes `G` in the blocks `own` and its return address, and the runtime hands out `new`. The body holds `own'` then. The blocks `bs` are not written. -/
theorem task_call_new (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own (clr it st.data)) (hi : (st.data.dmem.get? it).isSome)
    (hg : GotApart it 1) (hSr : Sr + LocalArea.bytes + 112 ≤ S) {σ'' : RtState} {m' : MachineData} {G : BitVec 64 → Prop} {new own' bs : List (BitVec 64 × Nat)}
    (hp : RtPost rt Sr σ' σ'' G st.data m') (hgift : NoGift σ' σ'' st.data) (hlive : ∀ b, b ∈ σ''.live ↔ b ∈ σ'.live ∨ b ∈ new) (hdf : m'.df = false) (hh : HoleKept st.data m') (hsp : rspOf m' = rspOf st.data + 8#64)
    (hW : ∀ q, G q → InRegions own q ∨ InRange (rspOf st.data) 8 q) (hnew : ∀ b ∈ new, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone) (how : ∀ b ∈ own', b ∈ own ∨ b ∈ new) (hn : own'.Nodup)
    (hbs : ∀ b ∈ bs, b ∈ own ∧ ∀ q, InRange b.1 b.2 q → ¬ G q) :
    KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own' (clr it m') ∧ (m'.dmem.get? it).isSome ∧ (∀ r, calleeSaved r = true → reg m' r = reg st.data r) ∧
      FrSame m0 [] (clr it st.data).dmem (clr it m').dmem ∧ OwnSame bs (clr it st.data).dmem (clr it m').dmem ∧
      ∀ q, InRegions rw q → (clr it m').dmem.get? q = (clr it st.data).dmem.get? q := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  have hrt := h.task_rt H
  have ho' : ¬ σ'.own it := fun hx ↦ hrt (.inl hx)
  have ho2 : ¬ σ''.own it := fun hx ↦ (hgift _ hx).elim ho' (not_none_of_some hi)
  obtain ⟨⟨p1, p2⟩, p3, p4, p5, p6, p7, p8⟩ := hp
  have hi' : (m'.dmem.get? it).isSome := p2 _ (fun hx ↦ hx.elim ho' id) hi
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ gotAddr l + BitVec.ofNat 64 i = it := fun l hl i hi e ↦ hg l hl i hi (by rw [e]; exact inRange_self Nat.one_pos)
  have back : SameOutside m'.dmem (clr it m').dmem (· = it) := fun q hq ↦ clr_off hq
  obtain ⟨q3, q4, q7⟩ := ProverX64V3Clmul.Runtime.RtAt.of_same ⟨p3, p4, p7⟩ (fun q hq ↦ by rwa [clr_some hi']) back (fun q hq ↦ hq ▸ ho2) got
  have isn : ∀ q, ((clr it st.data).dmem.get? q).isNone = (st.data.dmem.get? q).isNone := fun q ↦ by
    have := clr_some (q := q) hi
    rw [← Option.not_isSome, this, Option.not_isSome]
  have isn' : ∀ q, ((clr it m').dmem.get? q).isNone = (m'.dmem.get? q).isNone := fun q ↦ by
    have := clr_some (q := q) hi'
    rw [← Option.not_isSome, this, Option.not_isSome]
  have hG : RtPostRel rt Sr σ' σ'' G (fun _ ↦ False) (clr it st.data) (clr it m') := by
    refine ⟨⟨p1, fun q hq hm ↦ ?_⟩, q3, q4, fun q hq ↦ ?_, fun q hq ↦ ?_, q7, p8⟩
    · rw [clr_some hi] at hm
      rw [clr_some hi']
      exact p2 q hq hm
    · by_cases e : q = it
      · rw [e, clr_self, clr_self]
      · rw [clr_off e, clr_off e]
        refine p5 q fun hx ↦ hq ?_
        exact hx.imp_right (.imp_right (.imp_right fun hx ↦ by rwa [isn]))
    · rw [isn]
      exact p6 q hq
  have hsp' : rspOf (clr it m') = rspOf m0 - BitVec.ofNat 64 (depth m0) := by
    show rspOf m' = _
    have : rspOf st.data = _ := h.rsp
    rw [hsp, this, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have ret : ∀ q, InRange (rspOf st.data) 8 q → (rspOf m0).toNat - depth m0 - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - depth m0 := fun q hq ↦ by
    have e : (rspOf st.data).toNat = (rspOf m0).toNat - (depth m0 + 8) := (congrArg BitVec.toNat h.rsp).trans (H.sub (by omega))
    rw [inRange_iff (by omega), e] at hq
    omega
  have rstk : ∀ q, InRange (rspOf st.data) 8 q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := ret q hq; omega)
  refine ⟨h.rtCall H (by omega) (by omega) hG hsp' hdf (fun q hq hn ↦ ?_) (old := []) (new := new) (own' := own') (fun b ↦ by rw [hlive]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun q hq ↦ (hW q hq).elim (fun hq ↦ .inr (.inr hq)) fun hq ↦ .inl ⟨H.stk.mpr (by have := ret q hq; omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; have := ret q hq; omega⟩)
    (fun q hq hx ↦ ?_) (fun _ hx ↦ hx.elim) (fun b hb ↦ .inr fun q hq ↦ ?_) (fun b hb ↦ (how b hb).imp_left fun hb ↦ ⟨hb, List.not_mem_nil⟩) hn, hi', p1,
    frSame_rt H h hSr hG fun i hi hq ↦ ?_, ownSame_rt H h (by omega) (by omega) hG (fun b hb ↦ (hbs b hb).1) fun b hb q hq hx ↦ (hbs b hb).2 q hq hx, fun q hq ↦ hG.2.2.2.1 q fun hx ↦ ?_⟩
  · rw [isn] at hn
    rw [isn']
    exact hh q hq hn
  · refine absurd ((hgift _ hx).imp_right fun hx ↦ .inl ?_) ((hW q hq).elim (fun ⟨b, hb, hin⟩ ↦ h.own_rt hb hin) fun hq ↦ h.stk_rt H (rstk q hq))
    rwa [isn]
  · rw [isn]
    exact (hnew b hb q hq).imp_right .inl
  · rcases hW _ hq with ⟨b, hb, hin⟩ | hq
    · exact absurd (H.slot_stk (by omega)) (h.own_stk H hb hin)
    · have := ret _ hq
      have h4 := H.gf_nat (o := i) (by omega)
      omega
  · rcases hx with hx | hx | hx | hx
    · exact (h.back (.inl hx)).elim (H.rw_rt hq).2 (H.rw_blocks hq)
    · have h4 := (h.callee_stk H (by omega)).mp hx
      exact H.stk_blocks (H.stkR.mpr (by omega)) (inl_reg hq)
    · rcases hW q hx with ⟨b, hb, hin⟩ | hx
      · exact h.own_rw H hb hin hq
      · exact H.stk_blocks (rstk q hx) (inl_reg hq)
    · exact (h.back (.inr (.inl hx))).elim (H.rw_rt hq).2 (H.rw_blocks hq)

end

#guard_axioms task_walk
#guard_axioms task_call
#guard_axioms task_call_new

end

end ProverAsm.Bus.X64.BodyKit
