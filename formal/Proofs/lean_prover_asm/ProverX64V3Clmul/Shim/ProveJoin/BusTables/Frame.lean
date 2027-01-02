module

public import ProverAsm.Bus.X64.BodyKit.Heap
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# From the bus to the table sumcheck: the frame, walks and calls

`prove_execution` has a frame of fixed size: six pushes and 2888 bytes, so the body's RSP is 2936 below the entry's (`fr`, which is the rows' `xf`). `BodyKit` has a body that puts its local area at a multiple of 64; what does not
speak of the frame's place is used from there, and the rest is here for the fixed frame. Region `0` of a template is the frame: it starts 8 bytes below the body's RSP, where a call writes its return address, and ends below the
pushed registers (`frameSize`). A code offset `o(%rsp)` is `o + 8` in it.

- `FrSame L`: the frame's bytes that are in no range of `L` are the same.
- `tmpl_walk`: a walk from a template with the frame and other regions. `tmpl_leaf`: what the cut keeps at a leaf. `tmpl_word`: a word of the frame there.
- `callee_step`: a call from the body, for a callee that does not dispatch. `rt_step`, `pure_step`, `malloc_step`, `free_step`: its cases. `After`: what they give.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false

@[expose] public section

/-- The kit's entry (`Home`) asks for room for the frame. -/
scoped instance area : LocalArea := ⟨2944, rfl⟩

/-- Word `o` of the frame, for the call entered at `m0`. -/
def fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - 2936#64 + BitVec.ofNat 64 o

/-- The size of the frame's region: the 8 bytes of a callee's return address and the 2888 bytes of the local area. -/
abbrev frameSize : Nat := 2896

/-- The start of the frame's region. -/
def frameBase (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 2944

/-- **The bytes of the frame that are in no range of `L` are the same.** -/
def FrSame (m0 : MachineData) (L : List (Nat × Nat)) (d d' : DataMem) : Prop :=
  ∀ i < 2888, (∀ r ∈ L, i < r.1 ∨ r.2 ≤ i) → d'.get? (fr m0 i) = d.get? (fr m0 i)

/-- **A template's ghosts**: `17` is the frame's start, and `18 + i` is entry `i` of `vs`. -/
def ghosts (m0 : MachineData) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then frameBase m0 else vs.getD (j - 18) 0

/-- The frame's region. -/
abbrev frameReg (m0 : MachineData) : BitVec 64 × Nat := (frameBase m0, frameSize)

/-- **After a call `l` from the body** at `st`: the return, the run, the registers that a callee saves, the frame outside the ranges `L`, the bytes of the held blocks `own`, and those of the regions `rw`
but `V`. -/
structure After [Host] (m0 : MachineData) (rw : List (BitVec 64 × Nat)) (s0 st : MachineState) (l : Label) (L : List (Nat × Nat)) (own : List (BitVec 64 × Nat)) (st' : MachineState)
    (V : BitVec 64 → Prop := fun _ ↦ False) : Prop where
  pc : st'.pc = retOf st.data
  reach : Reaches s0 st'
  regs : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r
  frame : FrSame m0 L st.data.dmem st'.data.dmem
  blocks : OwnSame own st.data.dmem st'.data.dmem
  written : ∀ q, InRegions rw q → ¬ V q → st'.data.dmem.get? q = st.data.dmem.get? q
  answered : ∀ C : BitVec 64 → Prop, C (reg st'.data .rax) → ∀ st'', Reaches st' st'' → AnsweredVia s0 l (retOf st.data) C (fun _ _ ↦ True) st''

end

public section

section
variable {m0 : MachineData} {L L' : List (Nat × Nat)} {d d' d'' : DataMem}

/-- `fr` by the offset from the frame's first word. -/
theorem fr_add (m0 : MachineData) (o i : Nat) : fr m0 (o + i) = fr m0 o + BitVec.ofNat 64 i := by
  unfold fr
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

theorem FrSame.trans (h : FrSame m0 L d d') (h' : FrSame m0 L' d' d'') : FrSame m0 (L ++ L') d d'' := fun i hi hr ↦
  (h' i hi fun r hr' ↦ hr r (List.mem_append_right _ hr')).trans (h i hi fun r hr' ↦ hr r (List.mem_append_left _ hr'))

/-- The ranges `L` lie in those of `L'`. -/
theorem FrSame.mono (h : FrSame m0 L d d') (hl : (L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : FrSame m0 L' d d' := fun i hi hr ↦
  h i hi fun r hr' ↦ by
    have h1 := List.all_eq_true.mp hl r hr'
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with h1 | ⟨r', hm, h1, h2⟩
    · omega
    · have := hr r' hm
      omega

theorem FrSame.byte (h : FrSame m0 L d d') {o n i : Nat} (hc : clear L o n = true) (ho : o + n ≤ 2888) (hi : i < n) :
    d'.get? (fr m0 o + BitVec.ofNat 64 i) = d.get? (fr m0 o + BitVec.ofNat 64 i) := by
  rw [← fr_add]
  refine h _ (by omega) fun r hr ↦ ?_
  have := List.all_eq_true.mp hc r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this
  omega

/-- **A word of the frame** that no range of `L` meets. -/
theorem FrSame.word (h : FrSame m0 L d d') {o n v : Nat} (hc : clear L o n = true) (ho : o + n ≤ 2888) (hw : WordAt d (fr m0 o) n v) : WordAt d' (fr m0 o) n v :=
  hw.of_agree fun _ hi ↦ h.byte hc ho hi

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' : Nat} {q : BitVec 64} {G Gr X : BitVec 64 → Prop} {L : List (Nat × Nat)}

local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- The stack is large enough for the frame and a call. -/
theorem _root_.ProverAsm.Bus.X64.BodyKit.Home.wide (H : Home') : 3056 ≤ S := H.room

/-- The body's RSP. -/
theorem _root_.ProverAsm.Bus.X64.BodyKit.Home.xgf0 (_H : Home') : fr m0 0 = rspOf m0 - BitVec.ofNat 64 (2936) := BitVec.add_zero _

theorem _root_.ProverAsm.Bus.X64.BodyKit.Home.xgf_nat (H : Home') {o : Nat} (ho : o < 2888 + 48) : (fr m0 o).toNat = (rspOf m0).toNat - 2936 + o := by
  have h1 := H.rsp
  have h2 := H.wide
  have h4 : fr m0 o = fr m0 0 + BitVec.ofNat 64 o := by rw [← fr_add, Nat.zero_add]
  rw [h4, H.xgf0, toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]

theorem _root_.ProverAsm.Bus.X64.BodyKit.Home.xbase_nat (H : Home') : (frameBase m0).toNat = (rspOf m0).toNat - (2936 + 8) := by
  have h2 := H.wide
  exact H.sub (by omega)

theorem frameBase_add (o : Nat) : frameBase m0 + BitVec.ofNat 64 (o + 8) = rspOf m0 - BitVec.ofNat 64 2936 + BitVec.ofNat 64 o := by
  rw [show frameBase m0 = rspOf m0 - BitVec.ofNat 64 (2936 + 8) from rfl, BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 2936 = x
  generalize BitVec.ofNat 64 o = y
  generalize rspOf m0 = z
  generalize BitVec.ofNat 64 8 = w
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_nf
  simp [← BitVec.sub_eq_add_neg]

/-- The code offset `o` in the frame's region. -/
theorem _root_.ProverAsm.Bus.X64.BodyKit.Home.xslot (H : Home') (o : Nat) : frameBase m0 + BitVec.ofNat 64 (o + 8) = fr m0 o := by
  rw [frameBase_add, ← H.xgf0, ← fr_add, Nat.zero_add]

/-- **An aligned place of the frame**, for an aligned move of a vector. -/
theorem frame_bound (H : Home') {env : Env} {n : Nat} (h0 : env.regions[0]? = some (frameBase m0, n)) {o k : Nat} (hk : k = 16) (ho : o % k = 0) (hof : o < 2888) :
    ((alignFactAt 0 (o + 8) k).1.eval env).toNat < (alignFactAt 0 (o + 8) k).2 := by
  have h1 := H.rsp
  have h2 := H.wide
  have hb : (env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int)).toNat = (rspOf m0).toNat - 2936 + o := by
    rw [Env.base_eq h0, BitVec.ofInt_natCast, H.xslot, H.xgf_nat (by omega)]
  have h3 := H.align
  have key : ∀ x : BitVec 64, ∀ j : Nat, j < 64 → (x &&& BitVec.ofNat 64 (2 ^ j - 1)).toNat = x.toNat % 2 ^ j := fun x j hj ↦ by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hj)), Nat.and_two_pow_sub_one_eq_mod]
  show ((env.base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int)) &&& BitVec.ofNat 64 (k - 1)).toNat < 1
  subst hk
  rw [show (16 : Nat) - 1 = 2 ^ 4 - 1 from rfl, key _ 4 (by decide), hb]; omega

/-- The frame is on the call's stack. -/
theorem _root_.ProverAsm.Bus.X64.BodyKit.Home.xslot_stk (H : Home') {o : Nat} (ho : o < 2888 + 48) : scratchRet m0 S (fr m0 o) := by
  have h1 := H.rsp
  have h2 := H.wide
  have h4 := H.xgf_nat ho
  exact H.stkR.mpr (by omega)

/-- A word of the frame is above a callee's stack. -/
theorem slot_scratch (H : Home') (h : Kept' (2936 + 8) blocks W m0 σ' lines' own m) (hSr : Sr + 2888 + 112 ≤ S) {o : Nat} (ho : o < 2888 + 48) : ¬ scratch m Sr (fr m0 o) := fun hx ↦ by
  have h1 := H.rsp
  have h2 := H.xgf_nat ho
  have := (h.callee_stk H (by omega)).mp hx
  omega

/-- **The frame across a call into the runtime**, which was given only the ranges `L` of it. -/
theorem frSame_rt (H : Home') (h : Kept' (2936 + 8) blocks W m0 σ' lines' own m) (hSr : Sr + 2888 + 112 ≤ S) (hp : RtPostRel rt Sr σ' σ'' G Gr m m')
    (hG : ∀ o < 2888, G (fr m0 o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) : FrSame m0 L m.dmem m'.dmem := fun o ho hr ↦
  h.still_keep_rt hp (H.still (H.xslot_stk (by omega))) (slot_scratch H h hSr (by omega)) fun hg ↦ by
    obtain ⟨r, hm, h1, h2⟩ := hG o ho hg
    have := hr r hm
    omega

/-- **From a cut to a leaf of its walk.** Region `0` of the environment is the frame; `lim` has the ranges that the walk writes: in region `0`, and in regions that lie in `rw` or in held blocks. -/
theorem leaf_keep (H : Home') (h : Kept' 2936 blocks W m0 σ' lines' own m) {env : Env} (he : env.mem0 = m.dmem) (hd : env.df = m.df) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (frameBase m0, frameSize)) {Sy : SState} (hm : Match env Sy m') (hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b n, env.regions[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions rw q ∨ InRegions own q)) :
    Kept' f' blocks W m0 σ' lines' own m' ∧ FrSame m0 (frOf lim) m.dmem m'.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, env.regions[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → m'.dmem.get? q = m.dmem.get? q := by
  have h1 := H.rsp
  have h2 := H.xbase_nat
  have h3 := H.wide
  have hs := hm.sameOutside_within hwf hw
  rw [he] at hs
  have hk := hm.kept_ro hwf
  rw [he] at hk
  refine ⟨h.walk H (by omega) hsp (hm.df.trans hd) hk hs fun q ⟨p, hp, b, n, hb, h5, h6⟩ ↦ ?_, fun o ho hr ↦ hs _ fun ⟨p, hp, b, n, hb, h5, h6⟩ ↦ ?_, fun q hq hr ↦ hs q fun ⟨p, hp, b, n, hb, h5, h6⟩ ↦ ?_⟩
  · rcases hl p hp with ⟨hp0, h7⟩ | ⟨hp0, h7⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold frameSize at h7
      refine .inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩
      have := (H.pushes (by omega)).mp hx
      omega
    · obtain ⟨h8, h9⟩ := h7 b n hb
      have hn := hwf.noWrap _ b n hb
      exact .inr (h9 q ((inRange_iff hn).mpr (by omega)))
  · have hn := H.xgf_nat (o := o) (by omega)
    rcases hl p hp with ⟨hp0, h7⟩ | ⟨hp0, h7⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have := hr (p.2.1 - 8, p.2.2 - 8) (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hp0]⟩, rfl⟩)
      simp only at this
      omega
    · obtain ⟨h8, h9⟩ := h7 b n hb
      have hw' := hwf.noWrap _ b n hb
      have hst := H.still (H.xslot_stk (o := o) (by omega))
      rcases h9 (fr m0 o) ((inRange_iff hw').mpr (by omega)) with hx | ⟨b', hb', hx⟩
      · exact hst.2.2 (inl_reg hx)
      · exact (h.own_src hb' hx).elim hst.1 fun hx ↦ hst.2.2 (inr_reg hx)
  · by_cases hp0 : p.1 = 0
    · rcases hl p hp with ⟨-, h7⟩ | ⟨h7, -⟩
      · rw [hp0, h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        unfold frameSize at h7
        exact hq (H.stkR.mpr (by omega))
      · exact h7 hp0
    · exact hr p hp hp0 b n hb ⟨h5, h6⟩

end

theorem ghosts_17 (m0 : MachineData) (vs : List (BitVec 64)) : ghosts m0 vs 17 = frameBase m0 := rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f : Nat} {q : BitVec 64} {r : BitVec 64 × Nat} {d d' : DataMem}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

theorem frameReg_wrap : NoWrap (frameReg m0).1 (frameReg m0).2 := by
  have h1 := H.rsp
  have h2 := H.xbase_nat
  have h3 := H.wide
  show (frameBase m0).toNat + 2888 + 8 ≤ _
  omega

/-- A byte of the frame's region is on the call's stack. -/
theorem frameReg_byte (hq : InRange (frameReg m0).1 (frameReg m0).2 q) : scratchRet m0 S q := by
  have h1 := H.rsp
  have h2 := H.xbase_nat
  have h3 := H.wide
  rw [inRange_iff (frameReg_wrap H)] at hq
  simp only [frameSize] at hq
  exact H.stkR.mpr (by omega)

theorem frameReg_apart (hr : Seen S m0 d r) : Apart (frameReg m0).1 (frameReg m0).2 r.1 r.2 :=
  Fragment.apart_of_disjoint (Nat.zero_lt_succ _) hr.pos (frameReg_wrap H) hr.noWrap fun q hq hq' ↦ hr.stack q hq' (frameReg_byte H hq)

/-- The frame is data memory at each cut. -/
theorem frameReg_map (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) : Mapped m.dmem (frameReg m0).1 (frameReg m0).2 := fun _ hi ↦
  h.stk_map H (frameReg_byte H (inRange_lt' hi))

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' : Nat} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState}
  {rs : List (BitVec 64 × Nat)}

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The environment of a template is well formed**: its regions are the frame and `rs`. -/
theorem tmpl_wf (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : (A.envAt k g st.data).WFRo := by
  refine wf_of (fun r hr' ↦ ?_) ?_
  · rw [hrs] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨frameReg_map H h, frameReg_wrap H⟩
    · exact ⟨(hr r hr').map, (hr r hr').noWrap⟩
  · rw [hrs]
    exact List.pairwise_cons.mpr ⟨fun r hr' ↦ frameReg_apart H (hr r hr'), hp⟩

/-- **A walk from a template with the frame and the regions `rs`.** -/
theorem tmpl_walk (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine walk_step hpl hw hpc (tmpl_wf H h hrs hr hp) (Cut2.match_of hregs (fun w hw i hi ↦ ?_) hlab hal hv hb) hret hs cont
  have := hwords w hw i hi
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

/-- **What a cut keeps at a leaf of such a walk** that writes the ranges `lim`: in the frame, and in regions that lie in `rw` or in held blocks. RSP is at offset `o` of region `0`, `f'` below the entry's. -/
theorem tmpl_leaf (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hrs : A.regions g = frameReg m0 :: rs)
    (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat}
    (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = 2936 + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions rw q ∨ InRegions own q)) :
    KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st'.data ∧ FrSame m0 (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) →
        st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hb : (A.regions g)[0]? = some (frameReg m0) := by rw [hrs]; rfl
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    have h1 : (A.envAt k g st.data).base 0 = frameBase m0 := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [hb]
      rfl
    have h2 := H.rsp
    have h3 := H.xbase_nat
    have h4 := H.wide
    rw [h0, h1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, H.sub (by omega)]
    omega
  exact leaf_keep H h (env := A.envAt k g st.data) rfl rfl (tmpl_wf H h hrs hr hp) hb hl.1 hrsp hw hlim

omit [Host] H in
/-- A template whose one region is the frame. -/
theorem frame_regions (hA : A.rs = [(17, frameSize)]) (hg : g 17 = frameBase m0) : A.regions g = frameReg m0 :: [] := by
  show A.rs.map _ = _
  rw [hA]
  show [(g 17, frameSize)] = _
  rw [hg]

/-- A word of the frame at a leaf. -/
theorem tmpl_word (hrs : A.regions g = frameReg m0 :: rs) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat} {v : Sym} (h : hasWord A lf.S 0 (o + 8) v = true) :
    WordAt st'.data.dmem (fr m0 o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have h1 := leaf_word hl.1 h (show (A.regions g)[0]? = some (frameReg m0) by rw [hrs]; rfl)
  rw [← H.xslot]
  exact h1

/-- What a word of the frame asks of memory. -/
theorem frame_in (hrs : A.regions g = frameReg m0 :: rs) {d : DataMem} {o n : Nat} {v : BitVec 64} (h : ByteWord d (fr m0 o) n v) :
    ByteWord d ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8)) n v := by
  have hb : (A.envAt k g st.data).base 0 = frameBase m0 := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [hrs]
    rfl
  rw [hb, H.xslot]
  exact h

/-- The value of a pointer into the frame. -/
theorem frame_ptr (hrs : A.regions g = frameReg m0 :: rs) (o : Nat) : (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (A.envAt k g st.data) = fr m0 o := by
  have hb : (A.envAt k g st.data).base 0 = frameBase m0 := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [hrs]
    rfl
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
  rw [hb, BitVec.ofInt_natCast, H.xslot]

end

omit [Host] in
/-- The base of the region after the frame with the number `i`. -/
theorem base_at [Host] {d : MachineData} {i : Nat} {r : BitVec 64 × Nat} (hrs : A.regions g = frameReg m0 :: rs) (hi : rs[i]? = some r) : (A.envAt k g d).base (i + 1) = r.1 := by
  show (((A.regions g)[i + 1]?).map (·.1)).getD 0 = _
  rw [hrs, List.getElem?_cons_succ, hi]
  rfl

/-- A register at a leaf. -/
theorem tmpl_reg {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {r : Reg64} {v : Sym} (h : lf.S.reg r = some v) : reg st'.data r = v.eval (A.envAt k g st.data) := hl.1.regs r v h

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {G Gr : BitVec 64 → Prop} {L : List (Nat × Nat)}
  {old new own' kp : List (BitVec 64 × Nat)} {l : Label}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **A call from the body** of a function that returns or ends in `E`: the callee takes the runtime from `σ'` to `σ''`, takes back the held blocks `old` and hands out `new`. It writes `G`: bytes of `old`, the ranges
`L` of the frame, the bytes `V` of the regions `rw`, and held blocks that are not in `kp`. -/
theorem callee_step {Q : MachineData → Prop} {E : MachineState → Prop} (hSr : Sr + 2888 + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! l)
    (hrun : RtPre rt Sr σ' st.data → CallRule st.data → Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st'.data) ∨ E st') st) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → E st' → Eventually (step1 Host.exe) R st')
    (hQ : ∀ m', Q m' → ∃ (σ'' : RtState) (G Gr V : BitVec 64 → Prop) (old new own' kp : List (BitVec 64 × Nat)) (L : List (Nat × Nat)), RtPostRel rt Sr σ' σ'' G Gr st.data m' ∧ HoleKept st.data m' ∧ m'.df = false ∧
      (∀ b, b ∈ σ''.live ↔ (b ∈ σ'.live ∧ b ∉ old) ∨ b ∈ new) ∧ (∀ b ∈ old, b ∈ own) ∧ (∀ b ∈ kp, b ∈ own ∧ b ∉ old) ∧
      (∀ q, G q → InRegions old q ∨ (∃ o < 2888, q = fr m0 o ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) ∨ (InRegions rw q ∧ V q) ∨ ∃ b ∈ own, b ∉ kp ∧ InRange b.1 b.2 q) ∧
      (∀ q, G q → σ''.own q → InRegions old q) ∧ (∀ q, Gr q → InRegions old q) ∧ (∀ b ∈ new, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions old q) ∧
      (∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ new) ∧ own'.Nodup ∧
      ∀ st' : MachineState, st'.data = m' → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own' m' → After m0 rw s0 st l L kp st' V →
        (∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ G q → m'.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.wide
  refine (eventually_reaches (hrun (h.rtPre H (by omega) (by omega)) (h.rule H (by omega) (by omega)))).bind fun st' ⟨hst, hre⟩ ↦ ?_
  rcases hst with ⟨hpc', hsp, hq⟩ | hst
  swap
  · exact stop st' hre hst
  obtain ⟨σ'', G, Gr, V, old, new, own', kp, L, hp, hh, hdf, hlive, hold, hkp, hG, hGo, hGr, hnew, how, hn, cont⟩ := hQ st'.data hq
  have hsp' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 2936 := by
    rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have frm : ∀ o < 2888, Mine S rw own m0 (fr m0 o) := fun o ho ↦ by
    have h4 := H.xgf_nat (o := o) (by omega)
    exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  have hk := h.rtCall H (by omega) (by omega) hp hsp' hdf hh (old := old) (new := new) (own' := own') hlive (fun b hb ↦ .inl (hold b hb))
    (fun q hq ↦ by
      rcases hG q hq with ⟨b, hb, hin⟩ | ⟨o, ho, e, -⟩ | ⟨hx, -⟩ | ⟨b, hb, -, hin⟩
      · exact .inr (.inr ⟨b, hold b hb, hin⟩)
      · exact e ▸ frm o ho
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨b, hb, hin⟩)) hGo hGr (fun b hb ↦ .inr (hnew b hb)) how hn
  have offRt : ∀ q, InRegions rw q → ¬ RtMem σ' T lines' st.data.dmem q := fun q hq hx ↦ (h.back hx).elim (H.rw_rt hq).2 (H.rw_blocks hq)
  refine cont st' rfl hk ⟨hpc', hr.trans hre, hp.1.1, frSame_rt H h hSr hp fun o ho hg ↦ ?_, ownSame_rt H h (by omega) (by omega) hp (fun b hb ↦ (hkp b hb).1) fun b hb q hq hg ↦ ?_,
    fun q hq hv ↦ hp.2.2.2.1 q fun hx ↦ ?_, fun C hC st'' hr' ↦ ?_⟩ fun b hb q hq hg ↦ h.own_keep_rt H (by omega) (by omega) hp hb hq hg
  · rcases hG _ hg with ⟨b, hb, hin⟩ | ⟨o', ho', e, hL⟩ | ⟨hx, -⟩ | ⟨b, hb, -, hin⟩
    · exact absurd (H.xslot_stk (by omega)) (h.own_stk H (hold b hb) hin)
    · have e1 := H.xgf_nat (o := o) (by omega)
      have e2 := H.xgf_nat (o := o') (by omega)
      rw [e] at e1
      obtain rfl : o = o' := by omega
      exact hL
    · exact absurd (inl_reg hx) (H.stk_blocks (H.xslot_stk (by omega)))
    · exact absurd (H.xslot_stk (by omega)) (h.own_stk H hb hin)
  · obtain ⟨h4, h5⟩ := hkp b hb
    rcases hG q hg with ⟨b', hb', hin⟩ | ⟨o, ho', e, _⟩ | ⟨hx, -⟩ | ⟨b', hb', hn', hin⟩
    · exact h5 (own_eq h h4 (hold b' hb') hq hin ▸ hb')
    · exact h.own_stk H h4 hq (e ▸ H.xslot_stk (by omega))
    · exact h.own_rw H h4 hq hx
    · exact hn' (own_eq h h4 hb' hq hin ▸ hb)
  · rcases hx with hx | hx | hx | hx
    · exact offRt q hq (.inl hx)
    · exact H.stk_blocks (H.stkR.mpr (by have := (h.callee_stk H (by omega)).mp hx; omega)) (inl_reg hq)
    · rcases hG q hx with ⟨b, hb, hin⟩ | ⟨o, ho, e, _⟩ | ⟨-, hx⟩ | ⟨b, hb, -, hin⟩
      · exact h.own_rw H (hold b hb) hin hq
      · exact H.stk_blocks (e ▸ H.xslot_stk (o := o) (by omega)) (inl_reg hq)
      · exact hv hx
      · exact h.own_rw H hb hin hq
    · exact offRt q hq (.inr (.inl hx))
  · exact ⟨st, st', ⟨hr, hpc, rfl⟩, hre, hpc', hsp, hC, trivial, hr'⟩

/-- **A call of a function of the runtime from the body**: it takes back the held blocks `old` and hands out `new`. It gets to write `G`: bytes of `old`, and the ranges `L` of the frame. -/
theorem rt_step {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! l) P Q) (hSr : Sr + 2888 + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! l) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P st.data)
    (hr : Reaches s0 st)
    (hQ : ∀ m', Q st.data m' → ∃ (σ'' : RtState) (G Gr : BitVec 64 → Prop) (old new own' : List (BitVec 64 × Nat)) (L : List (Nat × Nat)), RtPostRel rt Sr σ' σ'' G Gr st.data m' ∧ HoleKept st.data m' ∧ m'.df = false ∧
      (∀ b, b ∈ σ''.live ↔ (b ∈ σ'.live ∧ b ∉ old) ∨ b ∈ new) ∧ (∀ b ∈ old, b ∈ own) ∧ (∀ q, G q → InRegions old q ∨ ∃ o < 2888, q = fr m0 o ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) ∧
      (∀ q, G q → σ''.own q → InRegions old q) ∧ (∀ q, Gr q → InRegions old q) ∧ (∀ b ∈ new, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions old q) ∧
      (∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ new) ∧ own'.Nodup ∧
      ∀ st' : MachineState, st'.data = m' → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own' m' → After m0 rw s0 st l L (own.filter (· ∉ old)) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine callee_step H (E := fun _ ↦ False) (Q := Q st.data) hSr h hpc (fun h1 h2 ↦ ?_) hr (fun _ _ hx ↦ hx.elim) fun m' hq ↦ ?_
  · have := hspec st.data (hP h1 h2)
    rw [← hpc] at this
    exact this.mono fun _ h ↦ .inl h
  · obtain ⟨σ'', G, Gr, old, new, own', L, hp, hh, hdf, hlive, hold, hG, hGo, hGr, hnew, how, hn, cont⟩ := hQ m' hq
    exact ⟨σ'', G, Gr, fun _ ↦ False, old, new, own', own.filter (· ∉ old), L, hp, hh, hdf, hlive, hold, fun b hb ↦ by simpa using hb, fun q hq ↦ (hG q hq).imp_right .inl, hGo, hGr, hnew, how, hn,
      fun st' e hk ha _ ↦ cont st' e hk ha⟩

/-- **A call of a function that does not use the runtime**: it writes `X`, bytes of the ranges `L` of the frame, the bytes `V` of the regions `rw`, and held blocks that are not in `kp`. -/
theorem pure_step {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! l) P Q) (hSr : Sr + 2888 + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! l) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P st.data)
    (hr : Reaches s0 st) {X V : BitVec 64 → Prop} {kp : List (BitVec 64 × Nat)} (hkp : ∀ b ∈ kp, b ∈ own)
    (hQ : ∀ m', Q st.data m' → Saved st.data m' ∧ SameOutside st.data.dmem m'.dmem (fun q ↦ scratch st.data Sr q ∨ X q) ∧ m'.df = false)
    (hX : ∀ q, X q → (∃ o < 2888, q = fr m0 o ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) ∨ (InRegions rw q ∧ V q) ∨ ∃ b ∈ own, b ∉ kp ∧ InRange b.1 b.2 q)
    (cont : ∀ st' : MachineState, Q st.data st'.data → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → After m0 rw s0 st l L kp st' V →
      (∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ X q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.wide
  refine callee_step H (E := fun _ ↦ False) (Q := Q st.data) hSr h hpc (fun h1 h2 ↦ ?_) hr (fun _ _ hx ↦ hx.elim) fun m' hq ↦ ?_
  · have := hspec st.data (hP h1 h2)
    rw [← hpc] at this
    exact this.mono fun _ h ↦ .inl h
  · obtain ⟨hsv, hs, hdf⟩ := hQ m' hq
    have hM : ∀ q, scratch st.data Sr q ∨ X q → Mine S rw own m0 q := fun q hq ↦ by
      rcases hq with hq | hq
      · exact h.callee_mine H (by omega) (by omega) hq
      rcases hX q hq with ⟨o, ho, rfl, -⟩ | ⟨hq, -⟩ | ⟨b, hb, -, hq⟩
      · have h4 := H.xgf_nat (o := o) (by omega)
        exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
      · exact .inr (.inl hq)
      · exact .inr (.inr ⟨b, hb, hq⟩)
    have hm := fun q hq ↦ h.mine H (by omega) (hM q hq)
    have hrt : ProverAsm.Runtime.RtAt rt σ' m'.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same h.run.1 hsv.2 hs (fun q hq hx ↦ (hm q hq).2.1 (.inl hx)) fun l hl i hi hq ↦ (hm _ hq).2.2.1 l hl i hi rfl
    refine ⟨σ', X, fun _ ↦ False, V, [], [], own, kp, L, ⟨⟨hsv.1, fun q _ hx ↦ hsv.2 q hx⟩, hrt.1, hrt.2.1, fun q hq ↦ hs q fun hx ↦ hq ?_, fun q hq ↦ .inl hq, hrt.2.2, rfl, rfl⟩,
      HoleKept.of_sameOutside hs fun q hq ↦ h.mine_map H (hM q hq), hdf, fun b ↦ by simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ ⟨hkp b hb, List.not_mem_nil⟩, fun q hq ↦ .inr (hX q hq),
      fun q hq hx ↦ absurd (.inl hx) (hm q (.inr hq)).2.1, fun _ hx ↦ hx.elim, fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha hb ↦ ?_⟩
    · exact hx.elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ .inr (.inr (.inl hx))
    · subst e
      exact cont st' hq hk ha hb

/-- **`malloc(n)`**: RAX is null and nothing changed, or a new held block. -/
theorem malloc_step (hmal : MallocSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "malloc")
    (hdi : (reg st.data .rdi).toNat = n) (h0 : 0 < n) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' own', (reg st'.data .rax = 0 ∧ own' = own ∧ Host.refuses ∨ reg st'.data .rax ≠ 0 ∧ MallocAligned n (reg st'.data .rax) ∧ own' = (reg st'.data .rax, n) :: own) →
      KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own' st'.data → After m0 rw s0 st "malloc" [] own st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine rt_step H (hmal σ') hSr h hpc (fun h1 h2 ↦ ⟨h1, by omega, h2⟩) hr fun m' ⟨⟨σ'', hp, hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi] at hc
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  rcases hc with ⟨hx, hlv, href⟩ | ⟨hx, hha, hal, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact cont st' σ'' own (.inl ⟨hx, rfl, href⟩) hk (hf ▸ ha)
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [(reg m' .rax, n)], (reg m' .rax, n) :: own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hb
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      exact cont st' σ'' _ (.inr ⟨hx, hal, rfl⟩) hk (hf ▸ ha)

/-- **`free`** of the held block `b`. -/
theorem free_step (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own)
    (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (own.filter (· ∉ [b])) st'.data → After m0 rw s0 st "free" [] (own.filter (· ∉ [b])) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.wide
  obtain ⟨hm, hw, hne, -, hpos, -⟩ := own_live h hb
  have hl := h.own.live b hb
  have hoff : ∀ i < b.2, ¬ scratchRet st.data Sr (b.1 + BitVec.ofNat 64 i) := fun i hi hx ↦ h.own_stk H hb (inRange_lt' hi) (stk_ret H (h.callee_ret H (by omega) (by omega) hx))
  have inb : ∀ q, InRange b.1 b.2 q → InRegions [b] q := fun q hq ↦ ⟨b, List.mem_cons_self, hq⟩
  refine rt_step H (hfree σ' b.2) hSr h hpc (fun h1 h2 ↦ ⟨⟨h1, .inr (by rw [hdi]; exact ⟨hl, hm, hw, hoff⟩)⟩, h2⟩) hr fun m' ⟨⟨σ'', hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi] at hc
  obtain ⟨-, hp, hlv⟩ := hc.resolve_left fun hx ↦ hne hx.1
  refine ⟨σ'', _, _, [b], [], own.filter (· ∉ [b]), [], hp, hh, hdf, fun b' ↦ ?_, fun b' hb' ↦ List.mem_singleton.mp hb' ▸ hb, fun q hq ↦ .inl (inb q hq), fun q hq _ ↦ inb q hq, inb,
    fun _ hb ↦ absurd hb List.not_mem_nil, fun b' hb' ↦ .inl (by simpa using hb'), (own_nodup h).filter _, fun st' e hk ha ↦ ?_⟩
  · rw [hlv, ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart h.la.2.1 hpos]
    simp
  · subst e
    exact cont st' σ'' hk ha


end

#guard_axioms tmpl_walk
#guard_axioms tmpl_leaf
#guard_axioms callee_step
#guard_axioms pure_step
#guard_axioms malloc_step
#guard_axioms free_step

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
