module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Frame
public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Cuts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A walk of the stretch

`go`: from a template `tm` with its registers, words and regions, the run comes to a leaf, with what the leaf's `Exp` says (`Got`) and what the kit keeps (`KeptAt`). The places of the words are `place`: by the code
offset in the frame (`fr`), and by region elsewhere.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false

@[expose] public section

/-- The address of a word of a template. -/
abbrev place (m0 : MachineData) (E : Env) (w : Write) : BitVec 64 := if w.r = 0 then fr m0 (w.off - 8) else E.base w.r + BitVec.ofNat 64 w.off

/-- The regions of a template after the frame. -/
abbrev extra (m0 : MachineData) (vs : List (BitVec 64)) (rs : List (Nat × Nat)) : List (BitVec 64 × Nat) := rs.map fun p ↦ (ghosts m0 vs p.1, p.2)

/-- The leaves write the frame, and the first `n` bytes of region 1. -/
def limOk (n : Nat) (es : List Exp) : Bool := es.all fun e ↦ e.lim.all fun p ↦ (Nat.beq p.1 0 && Nat.ble p.2.2 frameSize) || (Nat.beq p.1 1 && Nat.blt 0 n && Nat.ble p.2.2 n)

/-- A template with the facts `bd` besides the alignment of the frame. -/
abbrev tmB (bd : List (Sym × Nat)) (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat)) (ro : List Nat) (labels : List (Label × Nat)) (vregs : List (RegMm × List Sym)) (al : List Nat) (aliases : List (Sym × Nat × Int)) : Cut2 :=
  { tm i ret regs words rs ro labels vregs al aliases with bounds := bd ++ al.map fun o ↦ alignFactAt 0 (o + 8) 16 }

/-- **What a leaf of a walk gives**, for its `Exp`: `d` is the memory before the walk, `rs` the regions after the frame. -/
structure Got [Host] (S : Nat) (m0 : MachineData) (rs : List (BitVec 64 × Nat)) (E : Env) (k : Nat) (e : Exp) (d : DataMem) (s0 st' : MachineState) : Prop where
  pc : e.stop.Ok E k st'
  conds : AllOf (fun c ↦ c.1.eval E = c.2) e.conds
  regs : AllOf (fun r ↦ reg st'.data r.1 = r.2.eval E) e.regs
  words : AllOf (fun w ↦ WordAt st'.data.dmem (place m0 E w) 8 (w.v.eval E).toNat) e.words
  vregs : AllOf (fun v ↦ VecOk E v.2 (st'.data.zmms.get512 v.1)) e.vregs
  frame : FrSame m0 (frOf e.lim) d st'.data.dmem
  off : ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ e.lim, p.1 = 1 → ∀ b n, rs[0]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st'.data.dmem.get? q = d.get? q
  reach : Reaches s0 st'

end

public section

/-- The checker's answer, leaf by leaf. -/
theorem allOk_spec {A : Cut2} : ∀ {lv : List Leaf} {es : List Exp}, allOk A lv es = true → ∀ {P : Leaf → Prop} {Q : Exp → Prop}, AllOf Q es → (∀ lf e, e ∈ es → e.ok A lf = true → Q e → P lf) → AllOf P lv
  | [], [], _, _, _, _, _ => trivial
  | lf :: lv, e :: es, h, _, _, hq, hi => by
    simp only [allOk, Bool.and_eq_true] at h
    exact ⟨hi lf e List.mem_cons_self h.1 hq.1, allOk_spec h.2 hq.2 fun l e' he ↦ hi l e' (List.mem_cons_of_mem _ he)⟩
  | [], _ :: _, h, _, _, _, _ => absurd h (by simp [allOk])
  | _ :: _, [], h, _, _, _, _ => absurd h (by simp [allOk])

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A walk of the stretch**, from a template with the facts `bd` besides, such as the alignment of a constant. -/
theorem goB (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hpl : Placed peCode k) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) {cs : List Nat} {i ret : Nat}
    {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)} {ro : List Nat} {labels : List (Label × Nat)} {vregs : List (RegMm × List Sym)} {al : List Nat} {aliases : List (Sym × Nat × Int)} {es : List Exp} {j : List (Nat × Nat)}
    {bd : List (Sym × Nat)} (hw : walkOk cs (tmB bd i ret regs words rs ro labels vregs al aliases) es j = true) (vs : List (BitVec 64)) (n : Nat) (hl : limOk n es = true) (hal : (al.all fun o ↦ Nat.beq (o % 16) 0 && Nat.blt o 2888) = true)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : ∀ r ∈ extra m0 vs rs, Seen S m0 st.data.dmem r) (hp : (extra m0 vs rs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (h1 : n = 0 ∨ ∃ r, (extra m0 vs rs)[0]? = some r ∧ n ≤ r.2 ∧ ∀ q, InRange r.1 r.2 q → InRegions own q) (hs : Reaches s0 st)
    (hregs : AllOf (fun r ↦ reg st.data r.1 = r.2.eval ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data)) regs)
    (hwords : AllOf (fun w ↦ WordAt st.data.dmem (place m0 ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) w) w.n
      (w.v.eval ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data)).toNat) words) (h8 : (words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true)
    (hlab : AllOf (fun p ↦ ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (hali : AllOf (fun p ↦ p.1.eval ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) =
      ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases)
    (hbd : ∀ p ∈ bd, (p.1.eval ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data)).toNat < p.2)
    (hv : AllOf (fun p ↦ VecOk ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) p.2 (st.data.zmms.get512 p.1)) vregs)
    (hret : AllOf (fun e ↦ e.stop.RetOk ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) k) es) (h8' : (es.all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true)
    (cont : AllOf (fun e ↦ ∀ st', Got S m0 (extra m0 vs rs) ((tmB bd i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) k e st.data.dmem s0 st' →
      KeptAt rt S σ T pool wp tb cell sc (2944 - e.o) blocks W m0 σ' lines' own st'.data → Eventually (step1 Host.exe) R st') es) : Eventually (step1 Host.exe) R st := by
  unfold walkOk at hw
  split at hw
  swap
  · cases hw
  rename_i lv hrun
  generalize hA : tmB bd i ret regs words rs ro labels vregs al aliases = A at *
  have hrs : A.regions (ghosts m0 vs) = frameReg m0 :: extra m0 vs rs := by subst hA; rfl
  have hb0 : (A.envAt k (ghosts m0 vs) st.data).base 0 = frameBase m0 := by subst hA; rfl
  have hplace : ∀ w : Write, (!Nat.beq w.r 0 || Nat.ble 8 w.off) = true → place m0 (A.envAt k (ghosts m0 vs) st.data) w = (A.envAt k (ghosts m0 vs) st.data).base w.r + BitVec.ofNat 64 w.off := fun w hw ↦ by
    unfold place
    split
    · rename_i h0
      simp only [h0, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_refl, Bool.true_eq_false, false_or] at hw
      rw [h0, hb0, ← H.xslot, Nat.sub_add_cancel hw]
    · rfl
  have rets := allOk_spec hw hret (P := fun lf ↦ lf.stop.RetOk (A.envAt k (ghosts m0 vs) st.data) k) fun lf e _ hk hq ↦ by
    simp only [Exp.ok, Bool.and_eq_true, decide_eq_true_eq] at hk
    rw [hk.1.1.1.1.1.1.1]
    exact hq
  refine tmpl_walk H h hpl hrun hrs hr hp (by rw [hpc]; subst hA; rfl) (fun r hr' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) rets hs
    (allOk_spec hw cont fun lf e he hk hc st' hlf hre ↦ ?_)
  · have : A.regs = (.rsp, .ptr 0 8) :: regs := by subst hA; rfl
    rw [this] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (h.rsp.trans H.xgf0.symm).trans (frame_ptr H hrs 0).symm
    · exact mem_of_allOf hregs hr'
  · have : A.words = words := by subst hA; rfl
    rw [this] at hw'
    rw [← hplace w (List.all_eq_true.mp h8 w hw')]
    exact ByteWord.of (mem_of_allOf hwords hw') rfl
  · have : A.labels = labels := by subst hA; rfl
    exact mem_of_allOf hlab (this ▸ hp')
  · have : A.aliases = aliases := by subst hA; rfl
    exact mem_of_allOf hali (this ▸ hp')
  · have : A.vregs = vregs := by subst hA; rfl
    exact mem_of_allOf hv (this ▸ hp')
  · have : A.bounds = bd ++ al.map fun o ↦ alignFactAt 0 (o + 8) 16 := by subst hA; rfl
    rw [this] at hp'
    rcases List.mem_append.mp hp' with hp' | hp'
    · exact hbd p hp'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp'
    have := List.all_eq_true.mp hal o ho
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    exact frame_bound H (n := frameSize) (by show (A.regions _)[0]? = _; rw [hrs]; rfl) rfl this.1 this.2
  · simp only [Exp.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq, Nat.ble_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := hk
    have hlim := List.all_eq_true.mp hl e he
    rw [List.all_eq_true] at hlim
    have lim1 : ∀ p ∈ e.lim, (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 = 1 ∧ 0 < n ∧ p.2.2 ≤ n) := fun p hp ↦ by
      have := hlim p hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at this
      omega
    have reg1 : ∀ b n', (A.regions (ghosts m0 vs))[1]? = some (b, n') ↔ (extra m0 vs rs)[0]? = some (b, n') := fun b n' ↦ by rw [hrs, List.getElem?_cons_succ]
    obtain ⟨g1, g2, g3⟩ := tmpl_leaf H h hrs hr hp hlf k2 (f' := 2944 - e.o) (by omega) k3 fun p hp ↦ by
      refine (lim1 p hp).imp_right fun ⟨e1, hn, h3⟩ ↦ ⟨by omega, fun b n' hb ↦ ?_⟩
      rw [e1, reg1] at hb
      obtain hx | ⟨r, hr, h4, h5⟩ := h1
      · omega
      · obtain rfl := Option.some.inj (hr.symm.trans hb)
        exact ⟨Nat.le_trans h3 h4, fun q hq ↦ .inr (h5 q hq)⟩
    refine hc st' ⟨k1 ▸ hlf.2.2, allOf_of_forall fun c hc ↦ mem_of_allOf hlf.2.1 (k4 c hc), allOf_of_forall fun r hr ↦ hlf.1.regs _ _ (k5 r hr), allOf_of_forall fun w hw ↦ ?_,
      allOf_of_forall fun v hv ↦ hlf.1.vregs _ _ (k7 v hv), g2, fun q hq hx ↦ g3 q hq fun p hp hne b n' hb ↦ ?_, hre⟩ g1
    · rw [hplace w (List.all_eq_true.mp (List.all_eq_true.mp h8' e he) w hw)]
      obtain ⟨⟨-, hlt⟩, hwd⟩ := k6 w hw
      have hex : ∃ x, (A.regions (ghosts m0 vs))[w.r]? = some x := by
        have hlen : (A.regions (ghosts m0 vs)).length = A.rs.length := List.length_map _
        exact ⟨_, List.getElem?_eq_getElem (hlen.symm ▸ Nat.blt_eq.mp hlt)⟩
      obtain ⟨x, hx⟩ := hex
      have hb : (A.envAt k (ghosts m0 vs) st.data).base w.r = x.1 := by
        show (((A.regions (ghosts m0 vs))[w.r]?).map (·.1)).getD 0 = _
        rw [hx]
        rfl
      rw [hb]
      exact leaf_word hlf.1 hwd hx
    · rcases lim1 p hp with h | ⟨e1, -⟩
      · exact absurd h.1 hne
      · rw [e1, reg1] at hb
        exact hx p hp e1 b n' hb

/-- **A walk of the stretch.** -/
theorem go (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hpl : Placed peCode k) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) {cs : List Nat} {i ret : Nat}
    {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)} {ro : List Nat} {labels : List (Label × Nat)} {vregs : List (RegMm × List Sym)} {al : List Nat} {aliases : List (Sym × Nat × Int)} {es : List Exp} {j : List (Nat × Nat)}
    (hw : walkOk cs (tm i ret regs words rs ro labels vregs al aliases) es j = true) (vs : List (BitVec 64)) (n : Nat) (hl : limOk n es = true) (hal : (al.all fun o ↦ Nat.beq (o % 16) 0 && Nat.blt o 2888) = true)
    (hpc : st.pc = Host.addrOf (k + i)) (hr : ∀ r ∈ extra m0 vs rs, Seen S m0 st.data.dmem r) (hp : (extra m0 vs rs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (h1 : n = 0 ∨ ∃ r, (extra m0 vs rs)[0]? = some r ∧ n ≤ r.2 ∧ ∀ q, InRange r.1 r.2 q → InRegions own q) (hs : Reaches s0 st)
    (hregs : AllOf (fun r ↦ reg st.data r.1 = r.2.eval ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data)) regs)
    (hwords : AllOf (fun w ↦ WordAt st.data.dmem (place m0 ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) w) w.n
      (w.v.eval ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data)).toNat) words) (h8 : (words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true)
    (hlab : AllOf (fun p ↦ ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (hali : AllOf (fun p ↦ p.1.eval ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) =
      ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases)
    (hv : AllOf (fun p ↦ VecOk ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) p.2 (st.data.zmms.get512 p.1)) vregs)
    (hret : AllOf (fun e ↦ e.stop.RetOk ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) k) es) (h8' : (es.all fun e ↦ e.words.all fun w ↦ !Nat.beq w.r 0 || Nat.ble 8 w.off) = true)
    (cont : AllOf (fun e ↦ ∀ st', Got S m0 (extra m0 vs rs) ((tm i ret regs words rs ro labels vregs al aliases).envAt k (ghosts m0 vs) st.data) k e st.data.dmem s0 st' →
      KeptAt rt S σ T pool wp tb cell sc (2944 - e.o) blocks W m0 σ' lines' own st'.data → Eventually (step1 Host.exe) R st') es) : Eventually (step1 Host.exe) R st := 
  goB H hpl h (bd := []) hw vs n hl hal hpc hr hp h1 hs hregs hwords h8 hlab hali (fun _ hp ↦ absurd hp List.not_mem_nil) hv hret h8' cont

end

#guard_axioms go

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
