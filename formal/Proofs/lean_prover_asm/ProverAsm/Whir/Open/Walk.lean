module

public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Whir.Rec.Kit.Run
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# Walks that read and write more than the frame

`frame_walk` of the kit is for a template whose one region is the frame. Here the template has other regions too: the caller's objects, held blocks, GOT slots.

- `ghosts`: a template's ghosts, `17` the frame's start and the others a list from `18` on. `frameReg`: the frame's region.
- `Seen`: what a template asks of each other region. `tmpl_wf`: the environment is well formed.
- `tmpl_walk`: the walk, from the values of the registers and words. `tmpl_leaf`: what the cut keeps at a leaf. `tmpl_reg`, `tmpl_word`: a register and a word there.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit

@[expose] public section

/-- **A template's ghosts**: `17` is the frame's start, 8 bytes below the body's RSP, and `18 + i` is entry `i` of `vs`. -/
def ghosts (m0 : MachineData) (F : Nat) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then rspOf m0 - BitVec.ofNat 64 (F + 8) else vs.getD (j - 18) 0

/-- The frame's region: from 8 bytes below the body's RSP to the end of `n` bytes of stack arguments. -/
def frameReg (m0 : MachineData) (F n : Nat) : BitVec 64 × Nat := (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + n)

/-- **What a template asks of a region that is not the frame**: data memory, off the stack and the `n` bytes of stack arguments. -/
structure Seen (S : Nat) (m0 : MachineData) (n : Nat) (d : DataMem) (r : BitVec 64 × Nat) : Prop where
  pos : 0 < r.2
  noWrap : NoWrap r.1 r.2
  map : Mapped d r.1 r.2
  stack : ∀ q, InRange r.1 r.2 q → ¬ scratchRet m0 S q
  args : ∀ i < n, ¬ InRange r.1 r.2 (off (off (rspOf m0) 8) i)

/-- The template uses no vector register, no bound and no alias. -/
structure Plain (A : Cut2) : Prop where
  vregs : A.vregs = []
  bounds : A.bounds = []
  aliases : A.aliases = []

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f F n : Nat} {q : BitVec 64} {r : BitVec 64 × Nat} {d d' : DataMem}

omit [Kraken.Labels] in
theorem Seen.keep (h : Seen S m0 n d r) (hd : ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q) : Seen S m0 n d' r :=
  ⟨h.pos, h.noWrap, fun i hi ↦ by rw [hd _ (inRange_lt' hi)]; exact h.map i hi, h.stack, h.args⟩

omit [Kraken.Labels] in
/-- A part of such a region. -/
theorem Seen.part (h : Seen S m0 n d r) {o k : Nat} (ho : o + k ≤ r.2) (hk : 0 < k) : Seen S m0 n d (off r.1 o, k) := by
  have hw := h.noWrap
  unfold NoWrap at hw
  have hb : (off r.1 o).toNat = r.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hw' : NoWrap (off r.1 o) k := by unfold NoWrap; omega
  have hsub : ∀ q, InRange (off r.1 o) k q → InRange r.1 r.2 q := fun q hq ↦ by
    have := (inRange_iff hw').mp hq
    exact (inRange_iff h.noWrap).mpr (by omega)
  refine ⟨hk, hw', fun i hi ↦ ?_, fun q hq ↦ h.stack q (hsub q hq), fun i hi hq ↦ h.args i hi (hsub _ hq)⟩
  have := h.map (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

omit [Kraken.Labels] in
/-- The body's RSP, 8 bytes into the frame's region. -/
theorem body_rsp (F : Nat) : rspOf m0 - BitVec.ofNat 64 F = rspOf m0 - BitVec.ofNat 64 (F + 8) + BitVec.ofNat 64 8 := by
  rw [BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- The code offset `o` in the frame's region. -/
theorem frame_slot (o : Nat) : (frameReg m0 F n).1 + BitVec.ofNat 64 (o + 8) = slot m0 F o := by
  unfold slot frameReg
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 F = x
  generalize BitVec.ofNat 64 o = y
  generalize rspOf m0 = z
  generalize BitVec.ofNat 64 8 = w
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_nf
  simp [← BitVec.sub_eq_add_neg]

omit [Kraken.Labels] in
/-- A word of the frame, as a template asks it. -/
theorem fr_word {o v : Nat} (h : WordAt d (slot m0 F o) 8 v) : WordAt d ((frameReg m0 F n).1 + BitVec.ofNat 64 (o + 8)) 8 v := by
  rw [frame_slot]
  exact h

omit [Kraken.Labels] in
/-- The same for a word with the value `v`, where the template has `x`. -/
theorem word_in {o v : Nat} {x : BitVec 64} (h : WordAt d (slot m0 F o) 8 v) (hx : x.toNat = v) : WordAt d ((frameReg m0 F n).1 + BitVec.ofNat 64 (o + 8)) 8 x.toNat := by
  rw [hx]
  exact fr_word h

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

theorem frameReg_wrap (hS : F + 8 ≤ S) : NoWrap (frameReg m0 F n).1 (frameReg m0 F n).2 := by
  have h1 := H.rsp
  have h2 := hAr.wrap
  unfold NoWrap frameReg
  rw [H.sub hS]
  omega

/-- A byte of the frame's region is on the call's stack, or it is one of the stack arguments'. -/
theorem frameReg_byte (hS : F + 8 ≤ S) (hq : InRange (frameReg m0 F n).1 (frameReg m0 F n).2 q) : scratchRet m0 S q ∨ ∃ i < n, q = off (off (rspOf m0) 8) i := by
  have h1 := H.rsp
  have h2 := hAr.wrap
  rw [inRange_iff (frameReg_wrap H hAr hS)] at hq
  unfold frameReg at hq
  rw [H.sub hS] at hq
  by_cases h : q.toNat < (rspOf m0).toNat + 8
  · exact .inl (H.stkR.mpr (by omega))
  · refine .inr ⟨q.toNat - (rspOf m0).toNat - 8, by omega, BitVec.eq_of_toNat_eq ?_⟩
    have h3 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
    rw [off, toNat_add_ofNat _ _ (by rw [h3]; omega), h3]
    omega

theorem frameReg_apart (hS : F + 8 ≤ S) (hr : Seen S m0 n d r) : Apart (frameReg m0 F n).1 (frameReg m0 F n).2 r.1 r.2 :=
  Fragment.apart_of_disjoint (by unfold frameReg; simp only; omega) hr.pos (frameReg_wrap H hAr hS) hr.noWrap fun q hq hq' ↦
    (frameReg_byte H hAr hS hq).elim (hr.stack q hq') fun ⟨i, hi, e⟩ ↦ hr.args i hi (e ▸ hq')

/-- The frame's region is data memory at the entry. -/
theorem frameReg_map0 (hS : F + 8 ≤ S) : Mapped m0.dmem (frameReg m0 F n).1 (frameReg m0 F n).2 := fun _ hi ↦
  (frameReg_byte H hAr hS (inRange_lt' hi)).elim (fun h ↦ (H.stk_rt h).1) fun ⟨_, hj, e⟩ ↦ e ▸ hAr.map _ hj

/-- It is data memory at each cut. -/
theorem frameReg_map (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) (hS : F + 8 ≤ S) : Mapped m.dmem (frameReg m0 F n).1 (frameReg m0 F n).2 := fun _ hi ↦ by
  rcases frameReg_byte H hAr hS (inRange_lt' hi) with h' | ⟨j, hj, e⟩
  · exact h.stk_map H h'
  · obtain ⟨freed, hf, -, hK⟩ := h.run
    have hst := hAr.still j hj
    rw [e]
    exact hK _ (fun hx ↦ hx.elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ (hf r hr), hin⟩) (hAr.map _ hj)

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' F n : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState}
  {rs : List (BitVec 64 × Nat)}

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

/-- **The environment of a template is well formed**: its regions are the frame and `rs`. -/
theorem tmpl_wf (hS : F + 8 ≤ S) (hfm : Mapped st.data.dmem (frameReg m0 F n).1 (frameReg m0 F n).2) (hrs : A.regions g = frameReg m0 F n :: rs) (hr : ∀ r ∈ rs, Seen S m0 n st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : (A.envAt k g st.data).WFRo := by
  refine wf_of (fun r hr' ↦ ?_) ?_
  · rw [hrs] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨hfm, frameReg_wrap H hAr hS⟩
    · exact ⟨(hr r hr').map, (hr r hr').noWrap⟩
  · rw [hrs]
    exact List.pairwise_cons.mpr ⟨fun r hr' ↦ frameReg_apart H hAr hS (hr r hr'), hp⟩

/-- **A walk from a template with the frame and the regions `rs`.** -/
theorem tmpl_walk (hS : F + 8 ≤ S) (hfm : Mapped st.data.dmem (frameReg m0 F n).1 (frameReg m0 F n).2) {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hA : Plain A) (hrs : A.regions g = frameReg m0 F n :: rs) (hr : ∀ r ∈ rs, Seen S m0 n st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat)
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hpl hw hpc (tmpl_wf H hAr hS hfm hrs hr hp) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hlab (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp ↦ ?_) hret hs cont
  · obtain ⟨h1, h2⟩ := hwords w hw
    have := known_word h2 (i := i) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · rw [hA.aliases] at hp
    cases hp
  · rw [hA.vregs] at hp
    cases hp
  · rw [hA.bounds] at hp
    cases hp

/-- **What a cut keeps at a leaf of such a walk** that writes the ranges `lim`: in the frame below the pushed registers, and in regions that lie in the `ProverState` or in held blocks. -/
theorem tmpl_leaf (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own st.data) (hF : 48 ≤ F) (hS : F + 8 ≤ S) (hrs : A.regions g = frameReg m0 F n :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 n st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat}
    (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = F + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ F) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRange ps proverStateBytes q ∨ InRegions own q)) :
    CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines' own st'.data ∧ FrSame m0 F (F + 8 + n) (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) →
        st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hb : (A.regions g)[0]? = some (frameReg m0 F n) := by rw [hrs]; rfl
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
  exact leaf_keep (A := n) H hAr h hF hS (env := A.envAt k g st.data) rfl rfl (tmpl_wf H hAr hS (frameReg_map H hAr h hS) hrs hr hp) hb hl.1 hrsp hw hlim

end

/-- A register at a leaf. -/
theorem tmpl_reg {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {r : Reg64} {v : Sym} (h : lf.S.reg r = some v) : reg st'.data r = v.eval (A.envAt k g st.data) := hl.1.regs r v h

/-- A word of the frame at a leaf. -/
theorem tmpl_word (hrs : A.regions g = frameReg m0 F n :: rs) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} {v : Sym} (h : hasWord A lf.S 0 (o + 8) v = true) :
    WordAt st'.data.dmem (slot m0 F o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have h1 := leaf_word hl.1 h (show (A.regions g)[0]? = some (frameReg m0 F n) by rw [hrs]; rfl)
  rw [← frame_slot (n := n)]
  exact h1

end

end

end ProverAsm.Whir.Open
