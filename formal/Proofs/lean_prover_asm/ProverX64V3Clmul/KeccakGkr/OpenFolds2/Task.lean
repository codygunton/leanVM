module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Call
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure02
public meta import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Walks
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `step_sums`' folds: one task

`task_go`: from the head of the loop on the tasks, task `t` allocates the row's vector, collects the row, builds the group's `BitFold`, frees the
vector and stores the `BitFold` in the output: `segs y t` segment ends. The run stops only where an allocation failed (`foldCalls`).
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure02
open ProverX64V3Clmul.BitFold (inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj test_zero)
open ProverX64V3Clmul.KeccakGkr.OpenFolds

@[expose] public section

/-- After `malloc`'s return. -/
structure AtVec [Host] (x : Ctx 2) (k t : Nat) (V : BitVec 64) (st : MachineState) : Prop extends At x k 53 (taskL x t) st where
  rax : reg st.data .rax = V
  r14 : reg st.data .r14 = BitVec.ofNat 64 (x.y.m t)
  rbx : reg st.data .rbx = x.y.sp t
  rbp : reg st.data .rbp = BitVec.ofNat 64 (64 * x.y.slot t 0)
  r12 : reg st.data .r12 = x.y.wp (x.y.win t)

/-- The first element's place, as the code computes it. -/
def el0T : Sym := add64 (.reg .r12) (mulL (tri (.reg .rbp)) 8)

end

sym_walk w17 := run code jt [149, 212, 218, 224, 229] 17 s17
sym_walk w53 := run code jt [59] 53 frS
sym_walk w59 := run code jt [89] 59 s59

public section

variable [Host] {k kn : Nat} {x : Ctx 2} {bs0 : List (BitVec 64 × Nat)} {t : Nat} {V : BitVec 64}
  {End : List (BitVec 64 × Nat) → MachineState → Prop} {n : Nat}

/-- **`malloc` failed**: the claim's stop, which names the call. -/
theorem null_go (href : Host.refuses) (hx : x.Ok) (hp : Placed code k) {bs : List (BitVec 64 × Nat)} {st : MachineState} (h : AtVec x k t 0 st) : Eventually (x.w.tr bs) (ClaimNull (foldCalls k kn)) st := by
  have W := winsFr (bs := bs) hx h.mem
  have ea : (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 238)).toBitVec).regs .rax = 0#64 := h.rax
  refine (ClaimNull.of_run (s := .c "malloc" (Host.addrOf (k + 53)) VecExit) (by simp [foldCalls]) h.pc h.rax href
    (W.walkR (fun _ _ h ↦ .single h) hp w53 (ret := (Host.addrOf (k + 238)).toBitVec) h.pc (frMatch h.rsp) ⟨rfl, trivial, trivial⟩
      ⟨fun s ⟨h1, _, h3⟩ ↦ ?_, fun s ⟨_, c1, _⟩ ↦ ?_, trivial⟩)).of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp h)
  · refine .done _ ⟨h3.1, ?_⟩
    rw [show reg s.data .rdi = _ from h1.regs .rdi (.lit 8) (by decide +kernel)]
    exact ⟨by show (8 : BitVec 64) ≠ 0; decide, href⟩
  · exfalso
    have := c1.1
    simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] at this
    exact this ea

/-- **The first element to the vector.** -/
theorem first_go (hx : x.Ok) (hp : Placed code k) (ht : t < x.y.gs.length) {d0 : DataMem} {st : MachineState} (h : AtVec x k t V st)
    (hne : V ≠ 0) (hv : Vk x bs0 d0 t V (64 * 2 ^ 0) 0 st.data.dmem) :
    Eventually (x.w.tr ((V, 24 * (64 * 2 ^ 0)) :: bs0)) (AtPush x k bs0 d0 t V 0 1) st := by
  have hm1 : 1 ≤ x.y.m t := (hx.lay.ne ht).1
  have W := winsFr (bs := (V, 24 * (64 * 2 ^ 0)) :: bs0) hx h.mem
  have ea : (Sym.reg .rax).eval (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 238)).toBitVec) = V := h.rax
  refine W.walk hp w53 (ret := (Host.addrOf (k + 238)).toBitVec) h.pc (frMatch h.rsp) ⟨rfl, trivial, trivial⟩ ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · exfalso
    have := c1.1
    simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] at this
    exact hne (ea.symm.trans this)
  have e14 : (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 238)).toBitVec).regs .r14 = BitVec.ofNat 64 (x.y.m t) := h.r14
  have ebx : (wenv st.data [(x.B, 216)] [] (Host.addrOf (k + 238)).toBitVec).regs .rbx = x.y.sp t := h.rbx
  have r8 : reg s.data .r8 = x.y.nxt t 1 := by
    refine (h1.regs .r8 (.bin .add .W64 (.lit 8) (.reg .rbx)) (by decide +kernel)).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ebx]; rw [BitVec.add_comm]; rfl
  have r11 : reg s.data .r11 = x.y.nxt t (x.y.m t) := by
    refine (h1.regs .r11 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r14) (.lit 8))) (by decide +kernel)).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, e14, ebx]
    rw [← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  have m1 : Fm x (taskL x t) s.data.dmem := h.mem.walk hx W h1 (lim := []) (by decide +kernel) (fun _ h ↦ h) rfl fun _ h ↦ absurd h List.not_mem_nil
  have v1 : Vk x bs0 d0 t V (64 * 2 ^ 0) 0 s.data.dmem := hv.frame (Nat.zero_le _) fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq
  have sp1 : rspOf s.data = x.B + 8#64 := h1.regs .rsp (.ptr 0 8) (by decide +kernel)
  have df1 : s.data.df = false := h1.df.trans h.df
  have bp1 : reg s.data .rbp = BitVec.ofNat 64 (64 * x.y.slot t 0) := (h1.regs .rbp (.reg .rbp) (by decide +kernel)).trans h.rbp
  have r12 : reg s.data .r12 = x.y.wp (x.y.win t) := (h1.regs .r12 (.reg .r12) (by decide +kernel)).trans h.r12
  have r13 : reg s.data .r13 = V := (h1.regs .r13 (.reg .rax) (by decide +kernel)).trans h.rax
  clear h1 c1 ea e14 ebx W h
  -- the copy
  have hlt := v1.cap_lt
  have hw := v1.nw
  unfold NoWrap at hw
  obtain ⟨R2, Rb⟩ := elR (bs := (V, 24 * (64 * 2 ^ 0)) :: bs0) hx m1 ht (i := 0) (by omega)
  have R1 := v1.reg (bs := (V, 24 * (64 * 2 ^ 0)) :: bs0) List.mem_cons_self (o := 0) (n := 24) (by decide) (by omega)
  rw [show V + BitVec.ofNat 64 0 = V from BitVec.add_zero V] at R1
  have ap : Apart V 24 (x.y.elA t 0) 24 := apart_of_off (by decide) (by decide) (fun u hu hq ↦ by
    obtain ⟨o, ho, e⟩ := addr_of_range ((Sym.inRange_iff R2.noWrap).1 hq).1 ((Sym.inRange_iff R2.noWrap).1 hq).2
    refine v1.off u (by omega) (.inl ?_)
    rw [e, Lay.elA, add_off]
    exact ((hx.lay.wt _ (hx.lay.win t ht)).2 _ (by have := hx.lay.fit t ht 0 hm1; show 64 * x.y.slot t 0 + 0 < _; omega) o ho).2) R2.noWrap
  have W : Wins x.w ((V, 24 * (64 * 2 ^ 0)) :: bs0) s.data.dmem [(x.B, 216), (V, 24), (x.y.elA t 0, 24)] [2] := by
    refine wins hx m1 (by simpa using ⟨R1, R2⟩) fun u r hu ↦ ?_
    match u, hu with
    | 0, hu =>
      cases hu
      refine .inr ⟨fun o ho ↦ .inr (.inr ⟨_, List.mem_cons_self, inRange_of_lt _ (by have : o < 24 := ho; show o < 24 * (64 * 2 ^ 0); omega)⟩), fun v r' hv hr' ↦ ?_⟩
      match v, hv, hr' with
      | 0, hv, _ => exact absurd rfl hv
      | 1, _, hr' => cases hr'; exact ap
      | v + 2, _, hr' => cases hr'
    | 1, _ => exact .inl (by simp)
    | u + 2, hu => cases hu
  have ebp : (wenv s.data [(x.B, 216), (V, 24), (x.y.elA t 0, 24)] [2] 0).regs .rbp = BitVec.ofNat 64 (64 * x.y.slot t 0) := bp1
  have e12 : (wenv s.data [(x.B, 216), (V, 24), (x.y.elA t 0, 24)] [2] 0).regs .r12 = x.y.wp (x.y.win t) := r12
  have ev : el0T.eval (wenv s.data [(x.B, 216), (V, 24), (x.y.elA t 0, 24)] [2] 0) = x.y.elA t 0 := by
    simp only [el0T, add64, mulL, tri, Sym.eval, BinOp.apply, low_W64, ext_W64, ebp, e12]
    rw [tri8]; rfl
  have ev' : elT.eval (wenv s.data [(x.B, 216), (V, 24), (x.y.elA t 0, 24)] [2] 0) = x.y.elA t 0 + BitVec.ofInt 64 0 := by
    rw [ptr0]
    simp only [elT, add64, mulL, tri, Sym.eval, BinOp.apply, low_W64, ext_W64, ebp, e12]
    rw [tri8]; rfl
  have hm : Match (wenv s.data [(x.B, 216), (V, 24), (x.y.elA t 0, 24)] [2] 0) s59 s.data :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨frame_known sp1, r13.trans (ptr0 _).symm, trivial⟩ trivial trivial ⟨ev', trivial⟩
  refine W.walk hp w59 (ret := 0) h3 hm ⟨trivial, trivial⟩ ⟨fun s' ⟨h1, _, h4⟩ ↦ .done _ ?_, trivial⟩
  have hl : writesWithin w59.S0 [(1, 0, 24)] = true := by decide +kernel
  have same : ∀ q, (∀ o < 24, q ≠ V + BitVec.ofNat 64 o) → s'.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    Wins.byte W h1 hl fun p hp b n hg o _ h2 e ↦ by
      cases List.mem_singleton.1 hp
      cases hg
      exact hq o h2 e
  have mv := moved (r := 1) (r' := 2) (a := 0) (a' := 0) (n := 24) (sz := 24) (b := V) (b' := x.y.elA t 0) h1 rfl (by decide) rfl (by decide +kernel)
    (f := eB (x.y.el t 0)) fun o ho ↦ by rw [Nat.zero_add]; exact Rb o ho
  refine ⟨{
      pc := h4, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans df1, mem := ?_, vk := ?_,
      r10 := h1.regs .r10 (.lit 1) (by decide +kernel), rax := (h1.regs .rax (.ptr 1 0) (by decide +kernel)).trans (ptr0 _),
      r13 := (h1.regs .r13 (.ptr 1 0) (by decide +kernel)).trans (ptr0 _), rbx := h1.regs .rbx (.lit 0) (by decide +kernel),
      r12 := h1.regs .r12 (.lit 64) (by decide +kernel), r11 := (h1.regs .r11 (.reg .r11) (by decide +kernel)).trans r11,
      r8 := (h1.regs .r8 (.reg .r8) (by decide +kernel)).trans r8, r9 := (h1.regs .r9 (.load 0 24 8) (by decide +kernel)).trans (m1.load (by simp [taskL])),
      rdx := ?_,
      i1 := Nat.le_refl _, ile := by omega, cap := by decide, jle := Nat.zero_le _, c1 := Nat.le_refl _, cle := hm1 }, ?_⟩
  · refine m1.walk hx W h1 hl (fun _ h ↦ h) rfl fun p hp _ b n hg o ho ↦ ?_
    cases List.mem_singleton.1 hp
    cases hg
    have ho : o < 24 := ho
    exact ⟨fun hf ↦ v1.off _ (by omega) hf.rd, v1.stk (by omega)⟩
  · refine ⟨v1.nw, v1.off, fun u hu ↦ h1.kept_ro W.wf _ (v1.map u hu), fun u hu ↦ ?_, fun q hq hn hm ↦ (same q fun o ho e ↦ v1.off _ (by omega) (e ▸ hq)).trans (v1.kp q hq hn hm)⟩
    have := mv u (by omega)
    rw [Nat.zero_add] at this
    rw [this]
    unfold Lay.rb
    rw [show u / 24 = 0 by omega, show u % 24 = u by omega]
  · refine (h1.regs .rdx (.bin .add .W64 el0T (.lit 1536)) (by decide +kernel)).trans ?_
    rw [Sym.eval, ev]
    show x.y.elA t 0 + BitVec.ofNat 64 1536 = _
    unfold Lay.elA Lay.chA
    rw [add_off]
    exact congrArg (x.y.wp (x.y.win t) + BitVec.ofNat 64 ·) (show 24 * (64 * x.y.slot t 0 + 0) + 1536 = 24 * (64 * x.y.slot t 0 + 64) by omega)
  · refine (h1.regs .r15 (.bin .add .W64 el0T (.lit 24)) (by decide +kernel)).trans ?_
    rw [Sym.eval, ev]
    show x.y.elA t 0 + BitVec.ofNat 64 24 = _
    unfold Lay.elA Lay.chA
    rw [add_off]
    exact congrArg (x.y.wp (x.y.win t) + BitVec.ofNat 64 ·) (show 24 * (64 * x.y.slot t 0 + 0) + 24 = 24 * (64 * x.y.slot t 0 + 1) by omega)

/-- **From the head to the vector's `malloc`**: one segment end. -/
theorem head_go (hx : x.Ok) (hp : Placed code k) (ht : t < x.y.gs.length) {st : MachineState} (h : AtHead x k t st)
    (next : ∀ V bs s, AtVec x k t V s → (V = 0 ∨ bs = (V, 24 * (64 * 2 ^ 0)) :: bs0 ∧ Vk x bs0 st.data.dmem t V (64 * 2 ^ 0) 0 s.data.dmem) →
      (V = 0 → bs = bs0 ∧ Host.refuses) → x.Go End n bs s) : x.Go End (n + 1) bs0 st := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hx.lay.ent t ht
  have hm1 := (hx.lay.ne ht).1
  obtain ⟨s1, s2⟩ := hx.lay.slots t ht
  obtain ⟨s3, s4⟩ := s2 0 hm1
  have hsp0 : x.y.sp t + BitVec.ofNat 64 (8 * 0) = x.y.sp t := BitVec.add_zero _
  rw [hsp0] at s3 s4
  have hF := h.mem
  have rent : RegOk x.w bs0 st.data.dmem (x.y.ent t, 24) := hx.fixR hF (by decide) (hx.lay.entMap t ht) n4 fun u hu ↦ .inl (n5 u hu)
  have rsl : RegOk x.w bs0 st.data.dmem (x.y.sp t, 8) := hx.fixR hF (by decide) s3.1 (by unfold NoWrap at s1 ⊢; omega) fun u hu ↦ .inl (s4 u hu)
  obtain ⟨rg, g1⟩ := hx.gotR (bs := bs0) hF (g := "malloc") (by decide) (by decide)
  obtain ⟨rsa, sa0, sa8⟩ := hx.saR (bs := bs0) hF ht
  have hw2 : x.y.win t < 2 := hx.lay.win t ht
  have hl : gotLabel "malloc" = "malloc@GOTPCREL" := by decide
  have ob : ∀ {r : BitVec 64 × Nat}, r ∈ x.y.objs → RegOk x.w bs0 st.data.dmem r := fun hr ↦ hx.objR hF hr
  have W : Wins x.w bs0 st.data.dmem [(x.B, 216), (x.y.clo, 16), (x.y.bp, 8), (x.y.f, 16), (x.y.gv, 24), (x.y.ent t, 24), (x.y.sp t, 8), (x.y.sa t, 16), (gotAddr "malloc", 8)]
      [1, 2, 3, 4, 5, 6, 7, 8] :=
    winsRo hx hF (by simpa using ⟨ob (by simp [Lay.objs]), ob (by simp [Lay.objs]), ob (by simp [Lay.objs]), ob (by simp [Lay.objs]), rent, rsl, rsa, rg⟩) rfl
  generalize hE : wenv st.data [(x.B, 216), (x.y.clo, 16), (x.y.bp, 8), (x.y.f, 16), (x.y.gv, 24), (x.y.ent t, 24), (x.y.sp t, 8), (x.y.sa t, 16), (gotAddr "malloc", 8)]
    [1, 2, 3, 4, 5, 6, 7, 8] (Host.addrOf (k + 53)).toBitVec = E
  have wd : ∀ (a : BitVec 64) (o v n : Nat), (a, o, v) ∈ x.y.ws → (a, n) ∈ x.y.objs → o + 8 ≤ n → WordAt st.data.dmem (a + BitVec.ofNat 64 o) 8 v := fun a o v n h1 h2 h3 ↦ hx.word hF h1 h2 h3
  have en : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt x.m0.dmem (x.y.ent t + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (x.y.ent t + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦
    hw.of_agree fun i hi ↦ hF.fix _ (.inl (by rw [add_off]; exact n5 _ (by omega)))
  have l10 : (Sym.load 1 0 8).eval E = x.y.bp := by subst hE; exact ldW (b := x.y.clo) rfl (wd _ 0 _ 16 (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l18 : (Sym.load 1 8 8).eval E = x.y.f := by subst hE; exact ldW (b := x.y.clo) rfl (wd _ 8 _ 16 (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l20 : (Sym.load 2 0 8).eval E = x.y.buf := by subst hE; exact ldW (b := x.y.bp) rfl (wd _ 0 _ 8 (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l30 : (Sym.load 3 0 8).eval E = x.y.gv := by subst hE; exact ldW (b := x.y.f) rfl (wd _ 0 _ 16 (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l38 : (Sym.load 3 8 8).eval E = x.y.wa := by subst hE; exact ldW (b := x.y.f) rfl (wd _ 8 _ 16 (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l48 : (Sym.load 4 8 8).eval E = x.y.gp := by subst hE; exact ldW (b := x.y.gv) rfl (wd _ 8 _ 24 (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l58 : (Sym.load 5 8 8).eval E = x.y.sp t := by subst hE; exact ldW (b := x.y.ent t) rfl (en (by decide) n2)
  have l516 : (Sym.load 5 16 8).eval E = BitVec.ofNat 64 (x.y.m t) := by subst hE; exact ld (b := x.y.ent t) rfl (en (by decide) n3)
  have l60 : (Sym.load 6 0 8).eval E = BitVec.ofNat 64 (x.y.slot t 0) := by
    subst hE; exact ld (b := x.y.sp t) rfl (at0 (s3.of_agree fun u hu ↦ hF.fix _ (.inl (s4 u hu))))
  have l70 : (Sym.load 7 0 8).eval E = x.y.wp (x.y.win t) := by subst hE; exact ldW (b := x.y.sa t) rfl sa0
  have eG : (Sym.load 8 0 8).eval E = (Kraken.label! "malloc").toBitVec := by subst hE; exact ldW (b := gotAddr "malloc") rfl g1
  have e15 : E.regs .r15 = BitVec.ofNat 64 t := by subst hE; exact h.r15
  have eent : entT.eval E = x.y.ent t := by
    have l48' : E.load 4 8 8 = x.y.gp := l48
    simp only [entT, add64, mulL, tri, Sym.eval, BinOp.apply, low_W64, ext_W64, l48', e15]
    rw [tri8]; rfl
  have l50 : (Sym.load 5 0 8).eval E = BitVec.ofNat 64 (x.y.win t) := by subst hE; exact ld (b := x.y.ent t) rfl (en (by decide) n1)
  have esh : (Sym.bin .shl .W64 (.load 5 0 8) (.lit 4)).eval E = BitVec.ofNat 64 (16 * x.y.win t) := by
    have l50' : E.load 5 0 8 = BitVec.ofNat 64 (x.y.win t) := l50
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, l50', NativeRustcX64.Sym.shiftCount_lit .W64 4 (by decide)]
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 by decide, ← BitVec.ofNat_mul, Nat.mul_comm]
  have esa : saT.eval E = x.y.sa t := by
    show BinOp.apply .add .W64 ((Sym.load 3 8 8).eval E) ((Sym.bin .shl .W64 (.load 5 0 8) (.lit 4)).eval E) = _
    rw [l38, esh]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have esa2 : saT2.eval E = x.y.sa t := by
    show BinOp.apply .add .W64 ((Sym.bin .shl .W64 (.load 5 0 8) (.lit 4)).eval E) ((Sym.load 3 8 8).eval E) = _
    rw [l38, esh]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have hm : Match E s17 st.data := by
    have a1 : (Sym.load 1 0 8).eval E = E.base 2 + BitVec.ofInt 64 0 := l10.trans (by subst hE; exact (ptr0 _).symm)
    have a2 : (Sym.load 1 8 8).eval E = E.base 3 + BitVec.ofInt 64 0 := l18.trans (by subst hE; exact (ptr0 _).symm)
    have a3 : (Sym.load 3 0 8).eval E = E.base 4 + BitVec.ofInt 64 0 := l30.trans (by subst hE; exact (ptr0 _).symm)
    have a4 : entT.eval E = E.base 5 + BitVec.ofInt 64 0 := eent.trans (by subst hE; exact (ptr0 _).symm)
    have a5 : (Sym.load 5 8 8).eval E = E.base 6 + BitVec.ofInt 64 0 := l58.trans (by subst hE; exact (ptr0 _).symm)
    have a6 : saT.eval E = E.base 7 + BitVec.ofInt 64 0 := esa.trans (by subst hE; exact (ptr0 _).symm)
    have a7 : saT2.eval E = E.base 7 + BitVec.ofInt 64 0 := esa2.trans (by subst hE; exact (ptr0 _).symm)
    subst hE
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨frame_known h.rsp, h.rbx.trans (ptr0 _).symm, trivial⟩ ⟨by rw [← hl]; rfl, trivial⟩ trivial
      ⟨a1, a2, a3, a4, a5, a6, a7, trivial⟩
  -- the checks pass: the task is a group, its window is below 2, its first slot's weights are there
  have l416 : (Sym.load 4 16 8).eval E = BitVec.ofNat 64 x.y.gs.length := by
    subst hE; exact ld (b := x.y.gv) rfl (wd _ 16 _ 24 (by simp [Lay.ws]) (by simp [Lay.objs]) (by decide))
  have l78 : (Sym.load 7 8 8).eval E = BitVec.ofNat 64 (x.y.wt (x.y.win t)).size := by
    subst hE; exact ld (b := x.y.sa t) rfl sa8
  obtain ⟨ck3, ck4⟩ := chunk_ok l78 l60 (hx.lay.fit t ht 0 hm1) (wt_lt hx ht)
  have hlen : x.y.gs.length < 2 ^ 64 := by have := hx.outNw; unfold NoWrap at this; omega
  have ck0 : (SBool.not (.cmp .ult .W64 (.reg .r15) (.load 4 16 8))).eval E = false := by
    show (!(CmpOp.apply .ult .W64 (E.regs .r15) ((Sym.load 4 16 8).eval E))) = false
    have hlt : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 x.y.gs.length) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt (by omega)]
      exact ht
    rw [e15, l416]
    simp only [CmpOp.apply, low_W64, hlt, Bool.not_true]
  have ck2 : (SBool.and (.not (.cmp .ult .W64 (.load 5 0 8) (.lit 1))) (.not (.cmp .eq .W64 (.load 5 0 8) (.lit 1)))).eval E = false := by
    show (!(CmpOp.apply .ult .W64 ((Sym.load 5 0 8).eval E) (BitVec.ofNat 64 1)) && !(CmpOp.apply .eq .W64 ((Sym.load 5 0 8).eval E) (BitVec.ofNat 64 1))) = false
    rw [l50]
    rcases (by omega : x.y.win t = 0 ∨ x.y.win t = 1) with e | e <;> rw [e] <;> decide
  refine go_call (W.walk hp w17 (ret := (Host.addrOf (k + 53)).toBitVec) h.pc (hE ▸ hm) ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_)
  rw [hE]
  refine ⟨fun s ⟨_, c1, _⟩ ↦ absurd (ck0.symm.trans c1.1) Bool.false_ne_true, fun s ⟨_, c1, _⟩ ↦ ?_, fun s ⟨_, c1, _⟩ ↦ absurd (ck2.symm.trans c1.1) Bool.false_ne_true,
    fun s ⟨_, c1, _⟩ ↦ absurd (ck3.symm.trans c1.1) Bool.false_ne_true, fun s ⟨_, c1, _⟩ ↦ absurd (ck4.symm.trans c1.1) Bool.false_ne_true, fun s ⟨h1, _, h3⟩ ↦ .done _ (.inr ?_), trivial⟩
  · -- a group has a slot
    exfalso
    have hsl : 8 * x.y.m t ≤ 2 ^ 64 := by unfold NoWrap at s1; show 8 * (x.y.sl t).length ≤ _; omega
    have hm1' : 0 < x.y.m t := hm1
    have : BitVec.ofNat 64 (x.y.m t) = BitVec.ofNat 64 0 := l516.symm.trans (test_zero c1.1)
    have := ofNat_inj (by omega) (by decide) this
    omega
  have hrsp : rspOf s.data = x.B := (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (by subst hE; exact ptr0 _)
  have hdf : s.data.df = false := h1.df.trans (by subst hE; exact h.df)
  have hrdi : reg s.data .rdi = BitVec.ofNat 64 1536 := h1.regs .rdi (.lit 1536) (by decide +kernel)
  have hsz : (reg s.data .rdi).toNat = 1536 := by rw [hrdi]; rfl
  have h14 : reg s.data .r14 = BitVec.ofNat 64 (x.y.m t) := (h1.regs .r14 (.load 5 16 8) (by decide +kernel)).trans l516
  have hbx : reg s.data .rbx = x.y.sp t := (h1.regs .rbx (.load 5 8 8) (by decide +kernel)).trans l58
  have h12 : reg s.data .r12 = x.y.wp (x.y.win t) := (h1.regs .r12 (.load 7 0 8) (by decide +kernel)).trans l70
  have hbp : reg s.data .rbp = BitVec.ofNat 64 (64 * x.y.slot t 0) := by
    refine (h1.regs .rbp (.bin .shl .W64 (.load 6 0 8) (.lit 6)) (by decide +kernel)).trans ?_
    have l60' : E.load 6 0 8 = BitVec.ofNat 64 (x.y.slot t 0) := l60
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, l60', NativeRustcX64.Sym.shiftCount_lit .W64 6 (by decide)]
    exact shl6 _
  have hF' : Fm x (taskL x t) s.data.dmem := by
    subst hE
    exact (((hF.walk hx W h1 (lim := [(0, 0, 8), (0, 24, 32), (0, 56, 64), (0, 88, 96)]) (by decide +kernel) (fun _ h ↦ h) rfl fun p hp h0 ↦
      absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl) h0).cons
        (stored h1 (v := saT2) (by decide) (by decide +kernel) esa2)).cons (stored h1 (v := .reg .r15) (by decide) (by decide +kernel) e15)).cons
        (stored h1 (v := .load 2 0 8) (by decide) (by decide +kernel) l20)
  have hoff : ∀ q, ¬ scratchRet x.m0 x.S q → s.data.dmem.get? q = st.data.dmem.get? q := by subst hE; exact fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq
  refine .malloc (hx.heapCall hrsp (by call_rule hdf) hF'.stk) (h3.1.trans (by rw [eG]; exact Int64.ofBitVec_toBitVec _)) (by rw [hsz]; decide) fun st' bs' hc hr ↦ ?_
  have low : ∀ q, ¬ scratchRet x.m0 x.S q → ¬ scratch s.data x.S' q := fun q hq hs ↦
    hq (hx.low hrsp (by obtain ⟨-, -, -, h3⟩ := hx.B_toNat; omega) (LibcWitness.scratch_scratchRet hs)).1
  have A : AtVec x k t (reg st'.data .rax) st' := {
    pc := hc.pc.trans h3.2, rsp := by rw [hc.rsp, hrsp], df := hc.df, mem := hF'.back hx (by simp [taskL]) hrsp hc, rax := rfl,
    rbx := (hc.regs .rbx rfl).trans hbx, r14 := (hc.regs .r14 rfl).trans h14, rbp := (hc.regs .rbp rfl).trans hbp,
    r12 := (hc.regs .r12 rfl).trans h12 }
  rw [hsz] at hr
  rcases hr with ⟨h0, rfl, hr⟩ | ⟨hB, -, rfl⟩
  · exact next _ _ st' A (.inl h0) fun _ ↦ ⟨rfl, hr⟩
  · refine next _ _ st' A (.inr ⟨rfl, hB.noWrap, fun u hu ↦ hB.off _ (inRange_of_lt _ hu), hB.mapped, fun u hu ↦ absurd hu (by omega), fun q hq hn _ ↦ ?_⟩) fun h0 ↦ absurd h0 hB.ne
    exact (hc.mem q hq (low q hn) id).trans (hoff q hn)

/-- **One task.** -/
theorem task_go (hx : x.Ok) (hp : Placed code k) (hpn : Placed Field.BitFoldNew.code kn)
    (hst : ∀ s, ClaimNull (foldCalls k kn) s → x.stp s) (hs : x.start ≤ t) (ht : t < x.stop) {st : MachineState} (h : AtHead x k t st)
    (hd0 : Mapped st.data.dmem (x.y.outA t) 56) (hold : ∀ b ∈ bs0, ∀ q, InRange b.1 b.2 q → ¬ x.Fix q)
    (next : ∀ T N s, AtDone x k bs0 st.data.dmem t T N s → x.Go End n (x.y.nB t N :: x.y.tB t T :: bs0) s) : x.Go End (n + x.y.segs t) bs0 st := by
  have ht' : t < x.y.gs.length := Nat.lt_of_lt_of_le ht hx.le
  rw [show n + x.y.segs t = n + 3 + (Nat.clog 2 (x.y.m t) - 0) + 1 by unfold Lay.segs; omega]
  refine head_go hx hp ht' h fun V bs s hA hV hbs ↦ ?_
  by_cases h0 : V = 0
  · subst h0
    obtain ⟨rfl, hr⟩ := hbs rfl
    refine go_run ((null_go hr hx hp hA).monoR fun s h ↦ .inl (hst s h))
  · obtain ⟨rfl, hv⟩ := hV.resolve_left h0
    refine go_run ((first_go hx hp ht' hA h0 hv).monoR fun s1 h1 ↦ .inr ?_)
    exact push_go hx hp hst ht' (fun V' j s2 h2 ↦ full_go hx hp hpn hst hs ht hd0 hold h2 next) _ 1 V 0 s1 (Nat.le_refl _) h1

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds2
