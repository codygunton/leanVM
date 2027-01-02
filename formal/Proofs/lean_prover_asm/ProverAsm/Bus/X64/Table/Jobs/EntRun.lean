module

public import ProverAsm.Bus.X64.Table.Jobs.EntStep
import ProverAsm.Heavy

/-!
# `entries` of `table_sumcheck::expand`: its entry and its loops

`EntMem` is what the code reads; its panics (a column past the values, a vector past the state's) are excluded there. `entF` are the vectors that it writes. `ent_step`: from
the call to the linear form's loop. `mix_loop`: a linear form's loop, to its end. `GrSt` is the machine before a group.
-/

namespace ProverAsm.Bus.X64.Table.Ent

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Table
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT prodT limb limbN coef half)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.ExpandClosure2 (code)

@[expose] public section

/-- **The call's memory and values.** The addresses on the way from the closure `ent`; the values' address, `n` columns of eight, `kw c` those of column `c`; the output; the
coefficients' words `lw` of the linear form and `rw g` of group `g`'s right form, eight lanes each. -/
structure EntG where
  ent : BitVec 64
  form : BitVec 64
  linV : BitVec 64
  rightsV : BitVec 64
  linP : BitVec 64
  groupsP : BitVec 64
  rightsP : BitVec 64
  rightP : Nat → BitVec 64
  vals : BitVec 64
  out : BitVec 64
  n : Nat
  s : Summand
  kw : Nat → Nat → BitVec 64
  lw : Nat → Nat → F192
  rw : Nat → Nat → Nat → F192

namespace EntG

def group (y : EntG) (g : Nat) : Nat × Lin := y.s.groups.getD g default

/-- The sum of the products of `l`'s terms, `w` their coefficients. -/
def sumU (y : EntG) (l : Lin) (w : Nat → Nat → F192) (i : Nat) : Nat → F192Unreduced := mixU (w i) (y.kw (l.getD i default).1)

/-- **The vectors that the code writes.** -/
def entF (y : EntG) (j : Nat) : Nat → F192 :=
  if j = 0 then fun l ↦ (accU (y.sumU y.s.lin y.lw) y.s.lin.length l).reduce
  else if (j - 1) % 2 = 0 then liftF (y.kw (y.group ((j - 1) / 2)).1)
  else fun l ↦ (accU (y.sumU (y.group ((j - 1) / 2)).2 (y.rw ((j - 1) / 2))) (y.group ((j - 1) / 2)).2.length l).reduce

end EntG

/-- The terms of the linear form `l` in the buffer at `p`, each with its column's values. -/
def FormAt (x : Cx) (y : EntG) (p : BitVec 64) (l : Lin) (w : Nat → Nat → F192) : Prop :=
  ∀ i < l.length, TermAt x (off p (256 * i)) (l.getD i default).1 (w i) ∧ (l.getD i default).1 < y.n ∧ ValAt x (off y.vals (64 * (l.getD i default).1)) (y.kw (l.getD i default).1)

/-- **What the code finds.** -/
structure EntMem [Kraken.Labels] (x : Cx) (y : EntG) : Prop where
  oE : Obj x (off y.ent 8) 24
  oL : Obj x (off y.linV 8) 16
  oF : Obj x (off y.form 32) 16
  oR : Obj x (off y.rightsV 8) 16
  e0 : WAt x.m0.dmem (off y.ent 8) 0 y.linV
  e8 : WAt x.m0.dmem (off y.ent 8) 8 y.form
  e16 : WAt x.m0.dmem (off y.ent 8) 16 y.rightsV
  l0 : WAt x.m0.dmem (off y.linV 8) 0 y.linP
  l8 : WAt x.m0.dmem (off y.linV 8) 8 (BitVec.ofNat 64 y.s.lin.length)
  f0 : WAt x.m0.dmem (off y.form 32) 0 y.groupsP
  f8 : WAt x.m0.dmem (off y.form 32) 8 (BitVec.ofNat 64 y.s.groups.length)
  r0 : WAt x.m0.dmem (off y.rightsV 8) 0 y.rightsP
  r8 : WAt x.m0.dmem (off y.rightsV 8) 8 (BitVec.ofNat 64 y.s.groups.length)
  linLt : y.s.lin.length < 2 ^ 64
  lin : FormAt x y y.linP y.s.lin y.lw
  /-- A group: its left column with its values, its right form's `Vec`, and that form. -/
  grp : ∀ g < y.s.groups.length, (Obj x (off y.groupsP (32 * g)) 8 ∧ WAt x.m0.dmem (off y.groupsP (32 * g)) 0 (BitVec.ofNat 64 (y.group g).1)) ∧
    ((y.group g).1 < y.n ∧ ValAt x (off y.vals (64 * (y.group g).1)) (y.kw (y.group g).1)) ∧
    (Obj x (off y.rightsP (24 * g + 8)) 16 ∧ WAt x.m0.dmem (off y.rightsP (24 * g + 8)) 0 (y.rightP g) ∧ WAt x.m0.dmem (off y.rightsP (24 * g + 8)) 8 (BitVec.ofNat 64 (y.group g).2.length)) ∧
    (y.group g).2.length < 2 ^ 64 ∧ FormAt x y (y.rightP g) (y.group g).2 (y.rw g)
  tbl : TblAt tblE x
  nLt : y.n < 2 ^ 64
  oO : WObj x y.out (192 * y.s.width)
  aO : y.out.toNat % 32 = 0

/-- The caller's registers in the frame. -/
def SavesE (x : Cx) (d : MachineData) : Prop := (∀ q ∈ savedE, rdF x d (.mem 0 q.2) = reg x.m0 q.1) ∧ rdF x d (.mem 0 40) = word x.m0.dmem (rspOf x.m0)

/-- **Before group `g`.** -/
structure GrSt [Host] (x : Cx) (k : Nat) (y : EntG) (i g : Nat) (st : MachineState) : Prop where
  at' : AtE x k i st
  df : st.data.df = false
  rbp : reg st.data .rbp = reg x.m0 .rbp
  rcx : reg st.data .rcx = y.out
  rsi : reg st.data .rsi = y.vals
  rdx : reg st.data .rdx = BitVec.ofNat 64 y.n
  rbx : reg st.data .rbx = y.rightsP
  r10 : reg st.data .r10 = BitVec.ofNat 64 y.s.groups.length
  r11 : reg st.data .r11 = y.groupsP
  r12 : reg st.data .r12 = BitVec.ofNat 64 g
  r14 : reg st.data .r14 = BitVec.ofNat 64 y.s.groups.length
  r15 : reg st.data .r15 = BitVec.ofNat 64 y.s.groups.length
  cst : Cst vT st.data
  saves : SavesE x st.data
  reads : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a
  outs : ∀ j < 1 + 2 * g, VecW st.data.dmem (off y.out (192 * j)) (y.entF j)
  same : SameOutside x.m0.dmem st.data.dmem fun a ↦ InRange y.out (192 * y.s.width) a ∨ scratch x.m0 x.S a

end

public section

/-- **A linear form's loop**, from term `i` on. -/
theorem mix_loop [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {rp : Reg64}
    {vc : List (RegMm × List Nat)} {vl : List RegMm} {loc : Nat → Nat → Bool → Loc} {i0 e : Nat}
    (hk : (mixOk rp vc vl loc i0 e i0 false && mixOk rp vc vl loc i0 e e true) = true) (hloc : ∀ l < 8, ∀ c < 3, ∀ g, frOk 40 (loc l c g) = true) (hvc : vc = [] ∨ vc = vT) (hrp : rp = .r10 ∨ rp = .r13)
    {y : EntG} {p : BitVec 64} {l : Lin} {w : Nat → Nat → F192} (T : FormAt x y p l w) (hl : l.length < 2 ^ 64) (hn : y.n < 2 ^ 64) {R : MachineState → Prop} :
    ∀ (q i : Nat) (st : MachineState), i + q + 1 = l.length → AtE x k i0 st → (∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) → reg st.data rp = off (off p (256 * i)) 224 →
      reg st.data .r9 = BitVec.ofNat 64 (q + 1) → reg st.data .rsi = y.vals → reg st.data .rdx = BitVec.ofNat 64 y.n → Hi st.data vl → Cst vc st.data → SumF x st.data loc (accU (y.sumU l w) i) →
      (∀ st', Did x (Host.addrOf (k + e)) [.rax, .r9, rp] [] (fun _ ↦ False) st st' → Hi st'.data vl → Cst vc st'.data → SumF x st'.data loc (accU (y.sumU l w) l.length) → Eventually tr R st') →
      Eventually tr R st := by
  intro q
  induction q with
  | zero =>
    intro i st hi A hR h0 h9 hsi hdx hv cs sU cont
    obtain ⟨T1, T2, T3⟩ := T i (by omega)
    refine mix_step hlift hpl hk hloc hvc A hR T1 T3 T2 hn h0 h9 (by omega) hsi hdx hv cs sU fun s d _ _ hv' cs' sU' ↦ cont s d hv' cs' ?_
    rw [← hi]
    exact sU'
  | succ q ih =>
    intro i st hi A hR h0 h9 hsi hdx hv cs sU cont
    obtain ⟨T1, T2, T3⟩ := T i (by omega)
    refine mix_step hlift hpl hk hloc hvc A hR T1 T3 T2 hn h0 h9 (by omega) hsi hdx hv cs sU fun s d h0' h9' hv' cs' sU' ↦ ?_
    rw [ite_eq_right (by omega)] at d
    have hs : Reg64.rsp ∉ [Reg64.rax, .r9, rp] := by rcases hrp with rfl | rfl <;> simp
    have hm : ∀ r ∈ [Reg64.rsi, .rdx], r ∉ [Reg64.rax, .r9, rp] := by rcases hrp with rfl | rfl <;> simp
    have sm : ∀ a, s.data.dmem.get? a = st.data.dmem.get? a := fun a ↦ d.same a (by rintro (h | ⟨q, hq, -⟩); exacts [h, by cases hq])
    refine ih (i + 1) s (by omega) (A.next d hs) (fun a ha ↦ (sm a).trans (hR a ha)) ?_ h9' ((d.regs _ (hm _ (by simp))).trans hsi) ((d.regs _ (hm _ (by simp))).trans hdx) hv' cs' sU' fun s2 d2 ↦ cont s2 ?_
    · rw [h0', show off (off p (256 * i)) 256 = off p (256 * (i + 1)) by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl]
    · exact (d.trans d2 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {y : EntG}

/-- **The entry.** -/
theorem ent_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (hg : Good x) (hf : x.fsz = 40) (M : EntMem x y) (hst : st.data = x.m0) (hpc : st.pc = Host.addrOf (k + 0))
    (hdi : reg x.m0 .rdi = y.ent) (h8 : reg x.m0 .r8 = BitVec.ofNat 64 y.s.width) (hw : y.s.width < 2 ^ 64) {R : MachineState → Prop}
    (cont : ∀ st', AtE x k (if y.s.lin.length = 0 then 81 else 27) st' → Did x (Host.addrOf (k + if y.s.lin.length = 0 then 81 else 27)) [.rax, .r9, .r10, .rsp] [(0, 40)] (fun _ ↦ False) st st' →
      (y.s.lin.length ≠ 0 → reg st'.data .r10 = off y.linP 224) → reg st'.data .r9 = BitVec.ofNat 64 y.s.lin.length → SavesE x st'.data → Hi st'.data v1 → SumF x st'.data loc1 zeroU → Eventually tr R st') :
    Eventually tr R st := by
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 40#64, 48), (off y.ent 8, 24), (off y.linV 8, 16)]
  have hr : Rgs x pe bs := by
    refine rgs_of (F := 40) hf (by decide) (fun r a' n' hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
    · have hi : r < 2 := (List.getElem?_eq_some_iff.1 hb).1
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd (show r + 1 ∈ [1, 2] by simp; omega) h⟩
      interval_cases r <;> cases hb
      exacts [M.oE, M.oL]
    · have hr : r < 2 := hr
      exact absurd (show r + 1 ∈ [1, 2] by simp; omega) h
  have hk : Kept x.m0.dmem st.data.dmem := by rw [hst]; exact Kept.refl _
  have hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a := fun a _ ↦ by rw [hst]
  have hwf := hr.wf hg hk
  have l1 : (Sym.load 1 0 8).eval (pe.env bs st.data) = y.linV := rd_load hwf (r := 1) (n := 24) rfl M.oE hR M.e0 (by decide)
  have l2 : (Sym.load 2 8 8).eval (pe.env bs st.data) = BitVec.ofNat 64 y.s.lin.length := rd_load hwf (r := 2) (n := 16) rfl M.oL hR M.l8 (by decide)
  have l3 : (Sym.load 2 0 8).eval (pe.env bs st.data) = y.linP := rd_load hwf (r := 2) (n := 16) rfl M.oL hR M.l0 (by decide)
  have b8 : ∀ a : BitVec 64, a = off a 8 + BitVec.ofInt 64 (-8) := fun a ↦ by
    show a = a + 8#64 + BitVec.ofInt 64 (-8)
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have s0 : PSt pe bs k 0 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg hk hpc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [pe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [hst]
      exact ⟨(show rspOf x.m0 = rspOf x.m0 - 40#64 + 40#64 by rw [BitVec.sub_add_cancel]), hdi.trans (b8 _)⟩
    · simp only [pe, List.mem_singleton, forall_eq]
      exact l1.trans (b8 _)
  have z8 : (zeroB (.reg .r8)).eval (pe.env bs st.data) = false := ev_zero (show st.data.regs.get64 .r8 = _ by rw [hst]; exact h8) (by unfold Summand.width; omega) hw
  have zl : (zeroB (.load 2 8 8)).eval (pe.env bs st.data) = decide (y.s.lin.length = 0) := by
    by_cases h : y.s.lin.length = 0
    · rw [zeroB, eval_test, l2, h]; rfl
    · rw [ev_zero l2 (by omega) M.linLt, decide_eq_false h]
  have ok : entOk (if y.s.lin.length = 0 then 81 else 27) (decide (y.s.lin.length = 0)) = true := by
    have := ent_ok
    rw [Bool.and_eq_true] at this
    by_cases h : y.s.lin.length = 0
    · simp only [h, ite_true, decide_true]; exact this.2
    · simp only [h, ite_false, decide_false]; exact this.1
  refine PSt.toX (vc := []) (L := [(0, 40)]) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) ok ?_ (by simp [pe]) (by simp [pe]) fun s1 d1 r1 m1 hi1 t1 ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [z8]; decide
    · rw [zl]; cases decide (y.s.lin.length = 0) <;> decide
  · have k1 : Kept x.m0.dmem s1.data.dmem := hk.trans d1.kept
    have wf1 := hr.wf hg k1
    refine cont s1 ⟨hg, hf, k1, d1.pc, (r1 (.rsp, .ptr 0 0) (by simp)).trans (BitVec.add_zero _)⟩ d1 (fun h ↦ ?_) ((r1 (.r9, .load 2 8 8) (by simp)).trans l2) ⟨fun q hq ↦ ?_, ?_⟩ hi1
      (zero_sum hr wf1 (by rw [hf]; exact loc_ok.1) t1)
    · refine (r1 (.r10, .bin .add .W64 (.lit 224) (.load 2 0 8)) (by rw [ite_eq_right (by simpa using h)]; simp)).trans ?_
      refine (congrArg (BinOp.apply .add .W64 224#64) l3).trans ?_
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm ..
    · have ho : ∀ q ∈ savedE, frOk 40 (.mem 0 q.2) = true := by decide
      rw [← at_rdF hr wf1 (by rw [hf]; exact ho q hq), m1 (.mem 0 q.2, .reg q.1) (List.mem_map.2 ⟨q, hq, rfl⟩)]
      show st.data.regs.get64 q.1 = _
      rw [hst]
    · have hL : offL [(0, 40)] 40 = true := by decide
      rw [rdF_did d1 hg (fun _ h ↦ h.elim) hL (by rw [hf]), hst]
      show word _ (rspOf x.m0 - BitVec.ofNat 64 x.fsz + 40#64) = _
      rw [hf]
      show word _ (rspOf x.m0 - 40#64 + 40#64) = _
      rw [BitVec.sub_add_cancel]

end

end ProverAsm.Bus.X64.Table.Ent
