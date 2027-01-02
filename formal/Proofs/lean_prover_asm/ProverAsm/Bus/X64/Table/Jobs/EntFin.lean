module

public import ProverAsm.Bus.X64.Table.Jobs.EntGrp
public meta import Bridge.ProverX64V3Clmul.Code.Bus.ExpandClosure2
public meta import ProverAsm.Bus.X64.Table.Jobs.EntTabs
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `entries` of `table_sumcheck::expand`: the whole run

`entries_run`: called with a row block's values, the code writes the block's state vectors (`entF`) and returns. `entF_value`: the vectors are the model's `entries`.
-/

namespace ProverAsm.Bus.X64.Table.Ent

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Table
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.ExpandClosure2 (code)

@[expose] public section

/-- The frame alone. -/
def pq : Ph where
  sizes := [48]
  ro := []
  regs := [(.rsp, .ptr 0 0)]
  lim := []

/-- The words of the coefficients are the summand's. -/
structure Coefs (y : EntG) : Prop where
  lin : ∀ i < y.s.lin.length, ∀ l < 8, (y.lw i l).toE = (y.s.lin.getD i default).2
  right : ∀ g < y.s.groups.length, ∀ i < (y.group g).2.length, ∀ l < 8, (y.rw g i l).toE = ((y.group g).2.getD i default).2

end

sym_walk w341 := run code (jumpTable code) [0] 341 (pq.S [])

theorem w341_regs : (∀ q ∈ savedE, w341.S0.reg q.1 = some (.load 0 q.2 8)) ∧ w341.S0.reg .rsp = some (.ptr 0 48) ∧ w341.S0.reg .rbp = some (.reg .rbp) ∧ writesWithin w341.S0 [] = true := by decide +kernel

public section

/-! ## The values -/

theorem sum_value {y : EntG} {L : Lin} {w : Nat → Nat → F192} (hw : ∀ i < L.length, ∀ l < 8, (w i l).toE = (L.getD i default).2) {l : Nat} (hl : l < 8) :
    (accU (y.sumU L w) L.length l).reduce.toE = dotK L (fun c l ↦ kOf (y.kw c l)) l := by
  have h : ∀ n ≤ L.length, (accU (y.sumU L w) n l).reduce.toE = (L.take n).foldl (fun acc (q : Nat × E) ↦ acc + q.2 * ofK (kOf (y.kw q.1 l))) 0 := by
    intro n
    induction n with
    | zero => exact fun _ ↦ toE_zeroU
    | succ n ih =>
      intro hn
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
      have hg : L.getD n default = L[n] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      refine (toE_reduce_xor _ _).trans (congrArg (_ + ·) ?_)
      refine (toE_reduce_mulBaseUnreduced _ _).trans ?_
      rw [hw n (by omega) l hl, hg]
  have := h L.length (Nat.le_refl _)
  rwa [List.take_length] at this

/-- **The vectors are the model's.** -/
theorem entF_value {y : EntG} (C : Coefs y) {j : Nat} (hj : j < y.s.width) {l : Nat} (hl : l < 8) : (y.entF j l).toE = entries y.s (fun c l ↦ kOf (y.kw c l)) j l := by
  have hw : y.s.width = 1 + 2 * y.s.groups.length := rfl
  unfold EntG.entF entries
  by_cases h0 : j = 0
  · simp only [h0, ite_true]
    exact sum_value C.lin hl
  · simp only [h0, ite_false]
    have hg : (j - 1) / 2 < y.s.groups.length := by omega
    by_cases h1 : (j - 1) % 2 = 0
    · simp only [h1, ite_true]
      rfl
    · simp only [h1, ite_false]
      exact sum_value (C.right _ hg) hl

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {y : EntG}

/-- **The return.** -/
theorem ret_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (A : AtE x k 341 st) (sv : SavesE x st.data) (hbp : reg st.data .rbp = reg x.m0 .rbp) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf x.m0 → rspOf st'.data = rspOf x.m0 + 8#64 → (∀ r, calleeSaved r = true → reg st'.data r = reg x.m0 r) → st'.data.df = st.data.df → (∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) →
      Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hg, hf, hkp, hpc, hsp⟩ := A
  have hr : Rgs x pq [(rspOf x.m0 - 40#64, 48)] := rgs_of (F := 40) (rest := []) hf (by decide) (fun r a n h ↦ by cases h) fun r h ↦ by cases h
  have hwf := hr.wf hg hkp
  have s0 : PSt pq [(rspOf x.m0 - 40#64, 48)] k 341 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg hkp hpc ⟨rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    simp only [pq, List.mem_singleton, forall_eq]
    exact hsp.trans (BitVec.add_zero _).symm
  have rd : ∀ o, o + 8 ≤ 48 → (Sym.load 0 o 8).eval (pq.env [(rspOf x.m0 - 40#64, 48)] st.data) = rdF x st.data (.mem 0 o) := fun o ho ↦
    at_rdF hr hwf (l := .mem 0 o) (by simp [frOk, hf]; omega)
  refine s0.walk hlift hpl (hr.inB hg) w341 ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hp⟩ ↦ ?_, trivial⟩
  refine cont s1 (hp.trans ?_) ((hm.regs .rsp _ w341_regs.2.1).trans ?_) (fun r hr' ↦ ?_) hm.df fun a ↦ hm.sameOutside_within s0.wf (lim := []) w341_regs.2.2.2 a (by rintro ⟨q, hq, -⟩; cases hq)
  · rw [retOf_eq_word]
    exact congrArg Int64.ofBitVec ((rd 40 (by decide)).trans sv.2)
  · show rspOf x.m0 - 40#64 + 48#64 = _
    bv_omega
  · by_cases hb : r = .rbp
    · subst hb
      exact (hm.regs _ _ w341_regs.2.2.1).trans hbp
    · have hq : ∃ q ∈ savedE, q.1 = r := by
        have := calleeSaved_mem hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hb | simp [savedE]
      obtain ⟨q, hq, rfl⟩ := hq
      exact (hm.regs _ _ (w341_regs.1 q hq)).trans ((rd q.2 ((show ∀ q ∈ savedE, q.2 + 8 ≤ 48 by decide) q hq)).trans (sv.1 q hq))

/-- **The groups**, from `g` on. -/
theorem grp_loop' (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (M : EntMem x y) (hw : y.s.width < 2 ^ 64) {R : MachineState → Prop}
    (cont : ∀ st', GrSt x k y 341 y.s.groups.length st' → Eventually tr R st') : ∀ (q g : Nat) (st : MachineState), g + q + 1 = y.s.groups.length → GrSt x k y 255 g st → Eventually tr R st := by
  intro q
  induction q with
  | zero =>
    intro g st hg G
    refine grp_turn hlift hpl M G (by omega) hw fun s G' ↦ cont s ?_
    have hg : g + 1 = y.s.groups.length := by omega
    rwa [ite_eq_left hg, hg] at G'
  | succ q ih =>
    intro g st hg G
    refine grp_turn hlift hpl M G (by omega) hw fun s G' ↦ ih (g + 1) s (by omega) ?_
    rwa [ite_eq_right (by omega)] at G'

/-- **`entries` writes a block's state vectors and returns.** -/
theorem entries_run (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (hg : Good x) (hf : x.fsz = 40) (M : EntMem x y) (hst : st.data = x.m0) (hpc : st.pc = Host.addrOf (k + 0))
    (hdi : reg x.m0 .rdi = y.ent) (hsi : reg x.m0 .rsi = y.vals) (hdx : reg x.m0 .rdx = BitVec.ofNat 64 y.n) (hcx : reg x.m0 .rcx = y.out) (h8 : reg x.m0 .r8 = BitVec.ofNat 64 y.s.width) (hw : y.s.width < 2 ^ 64)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf x.m0 → rspOf st'.data = rspOf x.m0 + 8#64 → (∀ r, calleeSaved r = true → reg st'.data r = reg x.m0 r) → st'.data.df = false → Kept x.m0.dmem st'.data.dmem →
      SameOutside x.m0.dmem st'.data.dmem (fun a ↦ InRange y.out (192 * y.s.width) a ∨ scratch x.m0 x.S a) → (∀ j < y.s.width, VecW st'.data.dmem (off y.out (192 * j)) (y.entF j)) → Eventually tr R st') :
    Eventually tr R st := by
  have hwm : y.s.width = 1 + 2 * y.s.groups.length := rfl
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have u : ∀ a, scratch x.m0 x.S a → InRange y.out (192 * y.s.width) a ∨ scratch x.m0 x.S a := fun _ h ↦ .inr h
  have sub : ∀ a, InRange y.out 192 a → InRange y.out (192 * y.s.width) a := fun a ha ↦ in_sub (o := 0) (m := 192) M.oO.1 (by decide) (by omega) (by rw [o0]; exact ha)
  have oO : WObj x y.out 192 := by have := M.oO.part (o := 0) (m := 192) (by decide) (by omega); rwa [o0] at this
  have ends : ∀ s, AtE x k 341 s → s.data.df = false → SavesE x s.data → reg s.data .rbp = reg x.m0 .rbp → SameOutside x.m0.dmem s.data.dmem (fun a ↦ InRange y.out (192 * y.s.width) a ∨ scratch x.m0 x.S a) →
      (∀ j < y.s.width, VecW s.data.dmem (off y.out (192 * j)) (y.entF j)) → Eventually tr R s := fun s A hd sv hb hs hv ↦
    ret_step hlift hpl A sv hb fun s' e1 e2 e3 e4 e5 ↦ cont s' e1 e2 e3 (e4.trans hd) (fun a ha ↦ by rw [e5]; exact A.kept a ha) (fun a ha ↦ (e5 a).trans (hs a ha)) fun j hj ↦ VecW.of_agree (hv j hj) fun i _ ↦ e5 _
  -- from the linear form's sum on
  have tail : ∀ s (ch : List Reg64) (L : List (Nat × Nat)), (∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbp], r ∉ ch) → (∀ q ∈ L, q.2 ≤ x.fsz) → AtE x k 81 s → Did x (Host.addrOf (k + 81)) ch L (fun _ ↦ False) st s → SavesE x s.data → Hi s.data v1 →
      SumF x s.data loc1 (accU (y.sumU y.s.lin y.lw) y.s.lin.length) → Eventually tr R s := by
    intro s ch L hch hL A d sv hv sU
    have rg : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbp], s.data.regs.get64 r = reg x.m0 r := fun r hr ↦ (d.regs r (hch r hr)).trans (by rw [hst])
    have R0 : ∀ a, x.R a → s.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d.read hg (fun q hq ↦ by have := hL q hq; omega) hF ha).trans (by rw [hst])
    have S0 : SameOutside x.m0.dmem s.data.dmem (fun a ↦ InRange y.out (192 * y.s.width) a ∨ scratch x.m0 x.S a) := Did.outer d hg hL (by rw [hst]; exact SameOutside.refl _ _) u fun _ h ↦ h.elim
    have W1 : ∀ a, InRange y.out 192 a → x.O a := fun a ha ↦ obj_in oO ha
    refine red1_step hlift hpl A R0 M.tbl oO M.aO ((rg _ (by simp)).trans hcx) hv sU fun s1 d1 c1 w1 ↦ ?_
    have A1 := A.next d1 (by simp)
    have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read hg (by simp) W1 ha).trans (R0 a ha)
    have g1 : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbp], s1.data.regs.get64 r = reg x.m0 r := fun r hr ↦ (d1.regs r (by simp)).trans (rg r hr)
    have S1 := Did.outer d1 hg (by simp) S0 u fun a h ↦ .inl (sub a h)
    refine ctl_step hlift hpl M A1 R1 ((g1 _ (by simp)).trans hdi) ((g1 _ (by simp)).trans h8) hw c1 fun s2 d2 c2 h2 ↦ ?_
    have A2 := A1.next d2 (by simp)
    have g2 : ∀ r ∈ [Reg64.rsi, .rdx, .rcx, .rbp], s2.data.regs.get64 r = reg x.m0 r := fun r hr ↦ (d2.regs r ((show ∀ r ∈ [Reg64.rsi, .rdx, .rcx, .rbp], r ∉ [Reg64.rax, .rbx, .rdi, .r9, .r10, .r11, .r12, .r14, .r15] by simp) r hr)).trans
      (g1 r ((show ∀ r ∈ [Reg64.rsi, .rdx, .rcx, .rbp], r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbp] by simp) r hr))
    have S2 := Did.outer d2 hg (by simp) S1 u fun _ h ↦ h.elim
    have df2 : s2.data.df = false := (d2.df.trans d1.df).trans (d.df.trans (by rw [hst]; exact hg.df))
    have sv2 := (sv.did d1 hg hf W1).did d2 hg hf hF
    have w2 : VecW s2.data.dmem (off y.out (192 * 0)) (y.entF 0) := by
      show VecW s2.data.dmem (off y.out 0) _
      rw [o0]
      exact VecW.of_agree w1 fun i hi ↦ d2.own hg (by simp) (oO.2.2 i hi) fun h ↦ h
    by_cases h0 : y.s.groups.length = 0
    · rw [ite_eq_left h0] at A2
      refine ends s2 A2 df2 sv2 (g2 _ (by simp)) S2 fun j hj ↦ ?_
      obtain rfl : j = 0 := by omega
      exact w2
    · rw [ite_eq_right h0] at A2
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h2 h0
      refine grp_loop' hlift hpl M hw (fun s3 G ↦ ends s3 G.at' G.df G.saves G.rbp G.same fun j hj ↦ G.outs j (by omega)) (y.s.groups.length - 1) 0 s2 (by omega)
        ⟨A2, df2, g2 _ (by simp), (g2 _ (by simp)).trans hcx, (g2 _ (by simp)).trans hsi, (g2 _ (by simp)).trans hdx, e3, e1, e2, e6, e4, e5, c2, sv2, fun a ha ↦ (d2.read hg (by simp) hF ha).trans (R1 a ha), fun j hj ↦ ?_, S2⟩
      obtain rfl : j = 0 := by omega
      exact w2
  refine ent_step hlift hpl hg hf M hst hpc hdi h8 hw fun s1 A1 d1 h10 h9 sv hv z ↦ ?_
  by_cases h0 : y.s.lin.length = 0
  · rw [ite_eq_left h0] at A1 d1
    exact tail s1 _ _ (by simp) (by rw [hf]; decide) A1 d1 sv hv (by rw [h0]; exact z)
  · rw [ite_eq_right h0] at A1 d1
    have rg : ∀ r ∈ [Reg64.rsi, .rdx], s1.data.regs.get64 r = reg x.m0 r := fun r hr ↦ (d1.regs r ((show ∀ r ∈ [Reg64.rsi, .rdx], r ∉ [Reg64.rax, .r9, .r10, .rsp] by simp) r hr)).trans (by rw [hst])
    have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read hg (by rw [hf]; decide) hF ha).trans (by rw [hst])
    refine mix_loop hlift hpl mix1_ok loc_ok.1 (.inl rfl) (.inl rfl) M.lin M.linLt M.nLt (y.s.lin.length - 1) 0 s1 (by omega) A1 R1 ((h10 h0).trans (by rw [offs])) (h9.trans (by congr 1; omega)) ((rg _ (by simp)).trans hsi)
      ((rg _ (by simp)).trans hdx) hv (by simp [Cst]) z fun s2 d2 hv2 _ sU ↦ ?_
    exact tail s2 _ _ (by simp) (by rw [hf]; simp) (A1.next d2 (by simp)) (d1.trans (d2.mono (L' := [(0, 40)]) (fun _ h ↦ h) (by simp) fun _ h ↦ h) fun _ h ↦ h.elim id id) (sv.did d2 hg hf hF) hv2 sU

#guard_axioms entries_run
#guard_axioms entF_value

end

end ProverAsm.Bus.X64.Table.Ent
