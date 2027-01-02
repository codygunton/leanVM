module

public import ProverAsm.Bus.X64.Table.Jobs.ExpBlock
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: a task's blocks

`width_step` is the code between the gathering and the blocks' loop: three divisions whose least quotient is the number of blocks. `block_loop` is all blocks.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus

@[expose] public section

/-- The block closure's words, the width's and `n`'s. -/
def xw : Ph where
  sizes := [1920, 80, 8, 8]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 32)]
  aliases := [(.load 0 448 8, 1, 0), (.load 1 48 8, 2, 0), (.load 1 16 8, 3, 0)]
  lim := [(0, 776, 784)]

def widL : List (Nat × Nat) := [(88, 96), (192, 200), (208, 216), (744, 800)]

def xw2 : Ph where
  sizes := [1920, 80]
  ro := [1]
  regs := [(.rsp, .ptr 0 32), (.rcx, .ptr 1 0)]
  lim := [(0, 88, 96), (0, 192, 200), (0, 208, 216), (0, 744, 752), (0, 752, 760), (0, 760, 768), (0, 768, 776)]

def widL6 : List (Nat × Nat) := xw2.lim.map (·.2)

def dblN : Sym := .bin .add .W64 (.load 3 0 8) (.load 3 0 8)
def minSS (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b
def leftS : Sym := .ite (.not (.cmp .ult .W64 (.load 0 672 8) (.load 0 80 8))) (.bin .sub .W64 (.load 0 672 8) (.load 0 80 8)) (.lit 0)
def w3S : Sym := .bin .shl .W64 (.reg .r8) (.lit 6)

def widA : Bool := goesX Closure6Closure0Closure1.code xw [] [] [] [257, 1385, 1391] 245 257 [.rax, .rcx, .r8, .r9] [(.rcx, .load 0 448 8), (.r8, .load 2 0 8), (.r9, dblN), (.rax, .load 0 640 8)] [(.mem 0 776, .load 1 16 8)] [] []
  [(zeroB (.load 2 0 8), true), (.cmp .eq .W64 dblN (.lit 0), true)]
def widB (e : Nat) (t : Bool) : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [272] e 272 [.rax, .rsi] [(.rsi, if t then .un .trunc .W32 (.reg .rax) else .reg .rax), (.rax, .load 0 416 8)] [] [] [] []
def widC (e : Nat) : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [292] e 292 [.rax, .rdx, .rsi] [(.rsi, minSS (minSS (.reg .rsi) (.reg .rax)) leftS)] [] [] [] []
def widD (e : Nat) : Bool := goesX Closure6Closure0Closure1.code xw2 [] [] [] [329, 1241] e 329 [.rax, .rbx, .rsi, .r12, .r13]
  [(.rbx, .lit 0), (.r12, .bin .add .W64 (.load 0 56 8) (.lit 544)), (.r13, .bin .add .W64 (.load 0 64 8) (.lit 544))]
  [(.mem 0 760, .reg .r9), (.mem 0 88, .reg .r8), (.mem 0 744, .bin .add .W64 w3S (.bin .mul .W64 w3S (.lit 2))), (.mem 0 192, .load 1 72 8), (.mem 0 752, .load 1 64 8), (.mem 0 208, .load 1 56 8), (.mem 0 768, minSS (.reg .rax) (.reg .rsi))] [] []
  [(zeroB (minSS (.reg .rax) (.reg .rsi)), true)]

def widCh : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r12, .r13]

/-- The blocks `q` are those of the task `t` of `h`. -/
structure Bc.Of (q : Bc) (h : Xd) (t : Nat) : Prop where
  nA : q.nA = h.nA
  w : q.w = h.w
  n : q.n = h.n
  ent : q.y.ent = h.ent
  form : q.y.form = h.form
  eqP : q.eqP = h.eP
  el : q.el = h.el
  nb : q.nb = h.nb t
  t16 : q.t16 = 16 * t

/-- What a task's blocks write. -/
def Bc.Wt (q : Bc) (x : Cx) (a : BitVec 64) : Prop := InRange q.lo (192 * (q.w * q.nb)) a ∨ InRange q.hi (192 * (q.w * q.nb)) a ∨ InRange (off q.sl 32) 1152 a ∨ Low x a

/-- The vectors of the blocks below `b`. -/
def Bc.Done (q : Bc) (b : Nat) (d : DataMem) : Prop := ∀ b' < b, ∀ j < 2, ∀ c < q.w, VecW d (off (q.ent j b').out (192 * c)) ((q.ent j b').entF c)

end

public section

theorem wid_ok : (widA && widB 263 false && widB 269 true && widC 278 && widC 283 && widD 299 && widD 305) = true := by decide +kernel

variable [Host] {x : Cx} {k ke : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {q : Bc} {h : Xd}

/-- **The width and the number of blocks.** -/
theorem width_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (H : XdMem x h) {t : Nat} (ht : 16 * t < h.blocks) (Q : q.Of h t) (A : AtX x k 245 st) (df : st.data.df = false)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (hdi : reg st.data .rdi = BitVec.ofNat 64 (32 * h.n)) (g416 : FV x st.data 416 h.fcl) (g384 : FV x st.data 384 (BitVec.ofNat 64 (h.nb t * h.w))) (g608 : FV x st.data 608 (BitVec.ofNat 64 (h.nb t * h.w)))
    (g640 : FV x st.data 640 (BitVec.ofNat 64 (min h.blocks (16 * t + 16)))) (f704 : FV x st.data 704 q.p) (f32 : FV x st.data 32 q.lo) (f24 : FV x st.data 24 q.hi) (f40 : FV x st.data 40 q.sl) (f48 : FV x st.data 48 (BitVec.ofNat 64 (16 * t)))
    (f168 : FV x st.data 168 h.form) {R : MachineState → Prop} (cont : ∀ st', Did x (Host.addrOf (k + 329)) widCh widL (fun _ ↦ False) st st' → BlSt x k q 0 st' → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hz := A.fsz
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have ok := wid_ok
  have qk := xquots_ok
  simp only [Bool.and_eq_true] at ok qk
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := ok
  obtain ⟨⟨⟨⟨-, -⟩, q4⟩, q5⟩, q6⟩ := qk
  have nbp : 0 < h.nb t ∧ h.nb t ≤ 16 ∧ 16 * t + h.nb t ≤ h.blocks ∧ 16 * t + h.nb t = min h.blocks (16 * t + 16) := by unfold Xd.nb; omega
  have wp := H.wPos
  have np := H.nPos
  have nl := H.nLt
  have sm := H.small
  have bw : h.nb t * h.w ≤ h.blocks * h.w := Nat.mul_le_mul_right _ (by omega)
  have w1 : h.w ≤ h.nb t * h.w := Nat.le_mul_of_pos_left _ nbp.1
  have b1 : h.blocks ≤ h.blocks * h.w := Nat.le_mul_of_pos_right _ wp
  let rest : List (BitVec 64 × Nat) := [(h.fcl, 80), (h.wA, 8), (h.nA, 8)]
  have hr : Rgs x xw (fr x rest) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xw) (rest := rest) rfl (by simp only [rest, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨H.oF, H.oW, H.oN⟩)
    exact A.rgs a b c
  have hwf := hr.wf hg A.kept
  let env := xw.env (fr x rest) st.data
  have lf : ∀ {o : Nat} {v : BitVec 64}, WAt x.m0.dmem h.fcl o v → o + 8 ≤ 80 → (Sym.load 1 o 8).eval env = v := fun hw ho ↦ rd_load hwf (r := 1) (n := 80) rfl H.oF hR hw ho
  have e416 : (Sym.load 0 448 8).eval env = h.fcl := fv_eval A hr (o := 416) g416 (by decide)
  have e608 : (Sym.load 0 640 8).eval env = BitVec.ofNat 64 (h.nb t * h.w) := fv_eval A hr (o := 608) g608 (by decide)
  have ew : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 h.w := rd_load hwf (r := 2) (n := 8) rfl H.oW hR H.w0 (by decide)
  have en : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 h.n := rd_load hwf (r := 3) (n := 8) rfl H.oN hR H.n0 (by decide)
  have e2 : dblN.eval env = BitVec.ofNat 64 (2 * h.n) := (ev_add en en).trans (congrArg (BitVec.ofNat 64) (by omega))
  have s0 := A.start (p := xw) hr ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl rfl rfl (by
    simp only [xw, List.mem_singleton, forall_eq]
    exact A.rsp.trans (rsp_x x)) (by
    simp only [xw, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨e416.trans (BitVec.add_zero _).symm, (lf H.f48 (by decide)).trans (BitVec.add_zero _).symm, (lf H.f16 (by decide)).trans (BitVec.add_zero _).symm⟩)
  refine PSt.toX (vc := []) (L := [(776, 784)]) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) k1 ?_ (by simp [xw]) (by simp [xw]) fun s1 D1 r1 m1 _ _ ↦ ?_
  · intro q' hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [ev_zero ew wp (by omega)]; decide
    · rw [ev_eq e2 (ev_lit 0) (by omega) (by decide), decide_eq_false (by omega)]; decide
  have A1 := A.next D1 (by simp)
  have l1 : ∀ q' ∈ [(776, 784)], q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D1.read hg l1 hF ha).trans (hR a ha)
  have g744 : FV x s1.data 744 h.nA := fv_of A1 hr (by decide) ((m1 (.mem 0 776, .load 1 16 8) (by simp)).trans (lf H.f16 (by decide)))
  have cx1 : reg s1.data .rcx = h.fcl := (r1 (.rcx, .load 0 448 8) (by simp)).trans e416
  have r81 : reg s1.data .r8 = BitVec.ofNat 64 h.w := (r1 (.r8, .load 2 0 8) (by simp)).trans ew
  have r91 : reg s1.data .r9 = BitVec.ofNat 64 (2 * h.n) := (r1 (.r9, dblN) (by simp)).trans e2
  have dv : h.nb t * h.w / h.w = h.nb t := Nat.mul_div_cancel _ wp
  refine quot_x hlift hpl q4 A1 ((r1 (.rax, .load 0 640 8) (by simp)).trans e608) r81 (by omega) (by omega) wp fun s2 e he D2 ax2 _ ↦ ?_
  rw [dv] at ax2
  have A2 := A1.next D2 (by simp)
  have kb : widB e (decide (e = 269)) = true := by rcases he with rfl | rfl; exacts [k2, k3]
  obtain ⟨hr2, t2⟩ := A2.ctl
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr2 hg t2 (by simp) kb (by simp) (by simp [cx]) (by simp [cx]) fun s3 D3 r3 _ _ _ ↦ ?_
  have A3 := A2.next D3 (by simp)
  have si3 : reg s3.data .rsi = BitVec.ofNat 64 (h.nb t) := by
    refine (r3 (.rsi, if decide (e = 269) then .un .trunc .W32 (.reg .rax) else .reg .rax) (by simp)).trans ?_
    by_cases h0 : e = 269
    · simp only [h0, decide_true, ite_true]
      show UnOp.apply .trunc .W32 (reg s2.data .rax) = _
      rw [ax2]
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · simp only [h0, decide_false, Bool.false_eq_true, ite_false]
      exact ax2
  have c31 : ∀ {r}, r ∉ [Reg64.rax, .rdx, .rsi] → s3.data.regs.get64 r = s1.data.regs.get64 r := fun hn ↦ (D3.regs _ fun h' ↦ hn (mem_ch (by decide) h')).trans (D2.regs _ fun h' ↦ hn (mem_ch (by decide) h'))
  have fc : ∀ {o : Nat} {v : BitVec 64} {s s' : MachineState} {pc : Int64} {ch : List Reg64}, FV x s.data o v → Did x pc ch [] (fun _ ↦ False) s s' → o ≤ 1880 → FV x s'.data o v := fun h1 h2 h3 ↦ h1.did h2 hg hz hF (by simp [offL, h3])
  have f1 : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL [(776, 784)] (32 + o) && decide (o ≤ 1880)) = true → FV x s1.data o v := fun h1 h2 ↦ h1.did D1 hg hz hF h2
  refine quot_x hlift hpl q5 A3 ((r3 (.rax, .load 0 416 8) (by simp)).trans (fv_eval A2 hr2 (o := 384) (fc (f1 g384 (by decide)) D2 (by decide)) (by decide))) ((c31 (by simp)).trans r81) (by omega) (by omega) wp fun s4 e' he' D4 ax4 _ ↦ ?_
  rw [dv] at ax4
  have A4 := A3.next D4 (by simp)
  have kc : widC e' = true := by rcases he' with rfl | rfl; exacts [k4, k5]
  obtain ⟨hr4, t4⟩ := A4.ctl
  let env4 := cx.env (fr x []) s4.data
  have f4 : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL [(776, 784)] (32 + o) && decide (o ≤ 1880)) = true → o ≤ 1880 → FV x s4.data o v := fun h1 h2 h3 ↦ fc (fc (fc (f1 h1 h2) D2 h3) D3 h3) D4 h3
  have e640 : (Sym.load 0 672 8).eval env4 = BitVec.ofNat 64 (16 * t + h.nb t) := (fv_eval A4 hr4 (o := 640) (f4 g640 (by decide) (by decide)) (by decide)).trans (by rw [nbp.2.2.2])
  have e48 : (Sym.load 0 80 8).eval env4 = BitVec.ofNat 64 (16 * t) := fv_eval A4 hr4 (o := 48) (f4 f48 (by decide) (by decide)) (by decide)
  have el : leftS.eval env4 = BitVec.ofNat 64 (h.nb t) := by
    show (if (SBool.not (.cmp .ult .W64 (.load 0 672 8) (.load 0 80 8))).eval env4 = true then (Sym.bin .sub .W64 (.load 0 672 8) (.load 0 80 8)).eval env4 else (0 : BitVec 64)) = _
    rw [ev_not, eval_ult e640 e48 (by omega) (by omega), decide_eq_false (by omega), ite_eq_left (by decide)]
    exact (ev_sub e640 e48 (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr4 hg t4 (by simp) kc (by simp) (by simp [cx]) (by simp [cx]) fun s5 D5 r5 _ _ _ ↦ ?_
  have A5 := A4.next D5 (by simp)
  have si5 : reg s5.data .rsi = BitVec.ofNat 64 (h.nb t) := (r5 (.rsi, minSS (minSS (.reg .rsi) (.reg .rax)) leftS) (by simp)).trans
    ((ev_min (ev_min (show (Sym.reg .rsi).eval env4 = _ from (D4.regs _ (by simp)).trans si3) (show (Sym.reg .rax).eval env4 = _ from ax4) (by omega) (by omega)) el (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega)))
  have c51 : ∀ {r}, r ∉ [Reg64.rax, .rdx, .rsi] → s5.data.regs.get64 r = s1.data.regs.get64 r := fun hn ↦ (D5.regs _ fun h' ↦ hn (mem_ch (by decide) h')).trans ((D4.regs _ fun h' ↦ hn (mem_ch (by decide) h')).trans (c31 hn))
  refine quot_x hlift hpl q6 A5 ((c51 (by simp)).trans ((D1.regs _ (by simp)).trans hdi)) ((c51 (by simp)).trans r91) (by omega) (by omega) (by omega) fun s6 e'' he'' D6 ax6 _ ↦ ?_
  rw [show 32 * h.n / (2 * h.n) = 16 by rw [show 32 * h.n = 16 * (2 * h.n) by omega]; exact Nat.mul_div_cancel _ (by omega)] at ax6
  have A6 := A5.next D6 (by simp)
  have R6 : ∀ a, x.R a → s6.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D6.read hg (by simp) hF ha).trans ((D5.read hg (by simp) hF ha).trans ((D4.read hg (by simp) hF ha).trans ((D3.read hg (by simp) hF ha).trans ((D2.read hg (by simp) hF ha).trans (R1 a ha)))))
  have c61 : ∀ {r}, r ∉ [Reg64.rax, .rdx, .rsi] → s6.data.regs.get64 r = s1.data.regs.get64 r := fun hn ↦ (D6.regs _ fun h' ↦ hn (mem_ch (by decide) h')).trans (c51 hn)
  have si6 := (D6.regs .rsi (by simp)).trans si5
  have f6' : ∀ {o : Nat} {v : BitVec 64}, FV x s1.data o v → o ≤ 1880 → FV x s6.data o v := fun h1 h3 ↦ fc (fc (fc (fc (fc h1 D2 h3) D3 h3) D4 h3) D5 h3) D6 h3
  have f6 : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL [(776, 784)] (32 + o) && decide (o ≤ 1880)) = true → o ≤ 1880 → FV x s6.data o v := fun h1 h2 h3 ↦ f6' (f1 h1 h2) h3
  have kd : widD e'' = true := by rcases he'' with rfl | rfl; exacts [k6, k7]
  have hr6 : Rgs x xw2 (fr x [(h.fcl, 80)]) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xw2) (rest := [(h.fcl, 80)]) rfl (by simp only [List.mem_singleton, forall_eq]; exact H.oF)
    exact A6.rgs a b c
  have wf6 := hr6.wf hg A6.kept
  have t6 := A6.start (p := xw2) hr6 ⟨rfl, rfl, trivial⟩ rfl rfl rfl (by
    simp only [xw2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A6.rsp.trans (rsp_x x), ((c61 (by simp)).trans cx1).trans (BitVec.add_zero _).symm⟩) (fun _ hm ↦ by cases hm)
  let env6 := xw2.env (fr x [(h.fcl, 80)]) s6.data
  have l6 : ∀ {o : Nat} {v : BitVec 64}, WAt x.m0.dmem h.fcl o v → o + 8 ≤ 80 → (Sym.load 1 o 8).eval env6 = v := fun hw ho ↦ rd_load wf6 (r := 1) (n := 80) rfl H.oF R6 hw ho
  have em : (minSS (.reg .rax) (.reg .rsi)).eval env6 = BitVec.ofNat 64 (h.nb t) := (ev_min (show (Sym.reg .rax).eval env6 = _ from ax6) (show (Sym.reg .rsi).eval env6 = _ from si6) (by decide) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
  have e86 : (Sym.reg .r8).eval env6 = BitVec.ofNat 64 h.w := (c61 (by simp)).trans r81
  have e96 : (Sym.reg .r9).eval env6 = BitVec.ofNat 64 (2 * h.n) := (c61 (by simp)).trans r91
  refine PSt.toX (vc := []) (L := widL6) (W := fun _ ↦ False) hlift hpl hr6 hg t6 (by simp) kd ?_ (fun q' hq _ ↦ List.mem_map.2 ⟨q', hq, rfl⟩) (fun q' hq h0 ↦ absurd h0 ((show ∀ q ∈ xw2.lim, ¬ 0 < q.1 by decide) q' hq)) fun s7 D7 r7 m7 _ _ ↦ ?_
  · intro q' hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [ev_zero em nbp.1 (by omega)]; decide
  have A7 := A6.next D7 (by simp)
  have mv : ∀ {o : Nat} {s : Sym} {v : BitVec 64}, (Loc.mem 0 (32 + o), s) ∈ ([(.mem 0 760, .reg .r9), (.mem 0 88, .reg .r8), (.mem 0 744, .bin .add .W64 w3S (.bin .mul .W64 w3S (.lit 2))), (.mem 0 192, .load 1 72 8), (.mem 0 752, .load 1 64 8), (.mem 0 208, .load 1 56 8),
      (.mem 0 768, minSS (.reg .rax) (.reg .rsi))] : List (Loc × Sym)) → o ≤ 1880 → s.eval env6 = v → FV x s7.data o v := fun hm ho hv ↦ fv_of A7 (p := xw2) (bs := fr x [(h.fcl, 80)]) hr6 ho ((m7 _ hm).trans hv)
  have k7' : ∀ {o : Nat} {v : BitVec 64}, FV x s6.data o v → (offL widL6 (32 + o) && decide (o ≤ 1880)) = true → FV x s7.data o v := fun h1 h2 ↦ h1.did D7 hg hz hF h2
  have f7 : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL widL (32 + o) && decide (o ≤ 1880)) = true → (offL [(776, 784)] (32 + o) && decide (o ≤ 1880)) = true → (offL widL6 (32 + o) && decide (o ≤ 1880)) = true → o ≤ 1880 → FV x s7.data o v :=
    fun h1 _ h2 h4 h3 ↦ k7' (f6 h1 h2 h3) h4
  have c71 : ∀ {r}, r ∉ [Reg64.rax, .rbx, .rdx, .rsi, .r12, .r13] → s7.data.regs.get64 r = s1.data.regs.get64 r := fun hn ↦ (D7.regs _ fun h' ↦ hn (mem_ch (by decide) h')).trans (c61 fun h' ↦ hn (mem_ch (by decide) h'))
  have e3 : w3S.eval env6 = BitVec.ofNat 64 (64 * h.w) := (ev_shl (j := 6) e86 (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))
  have a544 : ∀ {o : Nat} {v : BitVec 64}, FV x s6.data o v → o ≤ 1880 → (Sym.bin .add .W64 (.load 0 (32 + o) 8) (.lit 544)).eval env6 = off v (192 * (q.w * 0) + 544) := fun h1 h2 ↦ by
    refine (congrArg (BinOp.apply .add .W64 · 544#64) (fv_eval A6 hr6 h1 h2)).trans ?_
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add]
  have mn : ∀ {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {s s' : MachineState}, Did x pc ch L (fun _ ↦ False) s s' → (ch.all fun r ↦ widCh.any (· == r)) = true → (∀ q' ∈ L, ∃ z ∈ widL, z.1 ≤ q'.1 ∧ q'.2 ≤ z.2) → Did x pc widCh widL (fun _ ↦ False) s s' :=
    fun d h1 h2 ↦ d.mono (fun _ h ↦ mem_ch h1 h) h2 fun _ h ↦ h
  have t2' : ∀ {pc pc' : Int64} {s s' s'' : MachineState}, Did x pc widCh widL (fun _ ↦ False) s s' → Did x pc' widCh widL (fun _ ↦ False) s' s'' → Did x pc' widCh widL (fun _ ↦ False) s s'' := fun h1 h2 ↦
    (h1.trans h2 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  have D := t2' (t2' (t2' (t2' (t2' (t2' (mn D1 (by decide) (by decide)) (mn D2 (by decide) (by decide))) (mn D3 (by decide) (by decide))) (mn D4 (by decide) (by decide))) (mn D5 (by decide) (by decide))) (mn D6 (by decide) (by decide))) (mn D7 (by decide) (by decide))
  refine cont s7 D ⟨?_, D.df.trans df, r7 (.rbx, .lit 0) (by simp), ((c71 (by simp)).trans r81).trans (by rw [Q.w]), ((c71 (by simp)).trans r91).trans (by rw [Q.n]),
    (r7 (.r12, .bin .add .W64 (.load 0 56 8) (.lit 544)) (by simp)).trans (a544 (o := 24) (f6 f24 (by decide) (by decide)) (by decide)), (r7 (.r13, .bin .add .W64 (.load 0 64 8) (.lit 544)) (by simp)).trans (a544 (o := 32) (f6 f32 (by decide) (by decide)) (by decide)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, f7 f704 (by decide) (by decide) (by decide) (by decide), f7 f32 (by decide) (by decide) (by decide) (by decide), f7 f24 (by decide) (by decide) (by decide) (by decide), f7 f40 (by decide) (by decide) (by decide) (by decide), ?_, ?_⟩⟩
  · rw [ite_eq_right (by rw [Q.nb]; omega)]; exact A7
  · rw [Q.nA]; exact k7' (f6' g744 (by decide)) (by decide)
  · rw [Q.w]; exact mv (o := 56) (s := .reg .r8) (by simp) (by decide) e86
  · rw [Q.n]; exact mv (o := 728) (s := .reg .r9) (by simp) (by decide) e96
  · rw [Q.w]; exact mv (o := 712) (s := .bin .add .W64 w3S (.bin .mul .W64 w3S (.lit 2))) (by simp) (by decide) ((ev_add e3 (ev_mul e3 (ev_lit 2))).trans (congrArg (BitVec.ofNat 64) (by omega)))
  · rw [Q.nb]; exact mv (o := 736) (s := minSS (.reg .rax) (.reg .rsi)) (by simp) (by decide) em
  · rw [Q.ent]; exact mv (o := 176) (s := .load 1 56 8) (by simp) (by decide) (l6 H.f56 (by decide))
  · rw [Q.eqP]; exact mv (o := 720) (s := .load 1 64 8) (by simp) (by decide) (l6 H.f64 (by decide))
  · rw [Q.el]; exact mv (o := 160) (s := .load 1 72 8) (by simp) (by decide) (l6 H.f72 (by decide))
  · rw [Q.t16]; exact f7 f48 (by decide) (by decide) (by decide) (by decide)
  · rw [Q.form]; exact f7 f168 (by decide) (by decide) (by decide) (by decide)

theorem ent_sub (M : BcMem x q) {b : Nat} (hb : b < q.nb) {a : BitVec 64} (h : q.W x b a) : q.Wt x a := by
  have bl := blk_le (w := q.w) hb
  have wp : 0 < q.w := by show 0 < 1 + 2 * _; omega
  rcases h with h | h | h | h
  · exact .inl (in_sub M.oL.1 (by omega) bl h)
  · exact .inr (.inl (in_sub M.oH.1 (by omega) bl h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **A task's blocks**, from `b` on. -/
theorem block_loop (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (hpe : Placed ExpandClosure2.code ke) (M : BcMem x q) (hg : Good x) (hz : x.fsz = 1912) {a1 a2 a3 : Nat → F192Unreduced} {R : MachineState → Prop} :
    ∀ (m b : Nat) (st : MachineState), b + m = q.nb → (∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) → BlSt x k q b st → (b < q.nb → q.Scr st.data.dmem) → q.Done b st.data.dmem →
      ProdW st.data.dmem (off q.sl 32) (accF a1 q.u1 b) → ProdW st.data.dmem (off q.sl 416) (accF a2 q.u2 b) → ProdW st.data.dmem (off q.sl 800) (accF a3 q.u3 b) → st.pc = Host.addrOf (k + if b = q.nb then 1241 else 329) →
      (∀ st', Did x (Host.addrOf (k + 1241)) blkCh blkL (q.Wt x) st st' → BlSt x k q q.nb st' → q.Done q.nb st'.data.dmem → ProdW st'.data.dmem (off q.sl 32) (accF a1 q.u1 q.nb) → ProdW st'.data.dmem (off q.sl 416) (accF a2 q.u2 q.nb) →
        ProdW st'.data.dmem (off q.sl 800) (accF a3 q.u3 q.nb) → Eventually tr R st') → Eventually tr R st := by
  have lB : ∀ q' ∈ blkL, q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have oW : ∀ a, q.Wt x a → x.O a ∨ Low x a := fun a h ↦ by
    rcases h with h | h | h | h
    exacts [.inl (obj_in M.oL h), .inl (obj_in M.oH h), .inl (obj_in (M.oS.part (by decide) (by decide)) h), .inr h]
  intro m
  induction m with
  | zero =>
    intro b st hb hR B _ hD c1 c2 c3 hpc cont
    obtain rfl : b = q.nb := by omega
    rw [ite_eq_left rfl] at hpc
    exact cont st ⟨hpc, fun _ _ ↦ rfl, rfl, Kept.refl _, SameOutside.refl _ _⟩ B hD c1 c2 c3
  | succ m ih =>
    intro b st hb hR B K hD c1 c2 c3 hpc cont
    have hb' : b < q.nb := by omega
    refine block_step hlift hpl hpe M hR hb' B (K hb') c1 c2 c3 fun s D B1 v1 p1 p2 p3 ↦ ?_
    have D' := D.mono (ch' := blkCh) (L' := blkL) (W' := q.Wt x) (fun _ h ↦ h) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun a h ↦ ent_sub M hb' h
    refine ih (b + 1) s (by omega) (fun a ha ↦ (readL D' hg lB oW ha).trans (hR a ha)) B1 (fun hb1 j hj b' hb2 c hc hcn ↦ ?_) (fun b' hb2 j hj c hc ↦ ?_) p1 p2 p3 D.pc fun s2 D2 ↦ cont s2 ?_
    · have le : 2 * q.n * b' + q.n * j + c < 32 * q.n := by
        have n16 := M.nb16
        have h1 : 2 * q.n * b' ≤ 2 * q.n * 15 := Nat.mul_le_mul_left _ (by omega)
        have h2 : q.n * j ≤ q.n * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
      have hle : 64 * (2 * q.n * b' + q.n * j) + 64 * c + 64 ≤ 2048 * q.n := by omega
      have o := M.oP.part (o := 64 * (2 * q.n * b' + q.n * j) + 64 * c) (m := 64) (by decide) hle
      have sb : ∀ u, InRange (off q.p (64 * (2 * q.n * b' + q.n * j) + 64 * c)) 64 u → InRange q.p (2048 * q.n) u := fun u hu ↦ in_sub M.oP.1 (by decide) hle hu
      refine Did.valW D' hg lB o (fun u hu h ↦ ?_) (K hb' j hj b' hb2 c hc hcn)
      rcases h with h | h | h | h
      · exact apart_not M.lp h (sb u hu) M.oP.1 M.oL.1
      · exact apart_not M.hp h (sb u hu) M.oP.1 M.oH.1
      · exact apart_not M.ps (sb u hu) (in_sub M.oS.1 (by decide) (by decide) h) M.oS.1 M.oP.1
      · exact low_own hg (obj_in o hu) h
    · by_cases he : b' = b
      · subst he
        exact v1 j hj c hc
      · have hb3 : b' < b := by omega
        have bl := blk_le (w := q.w) hb'
        have bl' := blk_le (w := q.w) (show b' < q.nb by omega)
        have cl : 192 * c + 192 ≤ 192 * q.w := by omega
        have wp : 0 < q.w := by omega
        have ne : 192 * (q.w * b') + 192 * q.w ≤ 192 * (q.w * b) := blk_le hb3
        -- the two halves' objects
        have key : ∀ {a c' : BitVec 64} (oa : WObj x a (192 * (q.w * q.nb))) (oc : WObj x c' (192 * (q.w * q.nb))) (_ : Apart a (192 * (q.w * q.nb)) c' (192 * (q.w * q.nb))) (_ : Apart a (192 * (q.w * q.nb)) q.sl 1184) (f : Nat → F192),
            (∀ u, q.W x b u → InRange (off a (192 * (q.w * b))) (192 * q.w) u ∨ InRange (off c' (192 * (q.w * b))) (192 * q.w) u ∨ InRange (off q.sl 32) 1152 u ∨ Low x u) → VecW st.data.dmem (off (off a (192 * (q.w * b'))) (192 * c)) f →
            VecW s.data.dmem (off (off a (192 * (q.w * b'))) (192 * c)) f := fun {a c'} oa oc ac as f hW hv ↦ by
          have o1 := oa.part (o := 192 * (q.w * b')) (m := 192 * q.w) (by omega) bl'
          have o := o1.part (o := 192 * c) (m := 192) (by decide) cl
          have sb : ∀ u, InRange (off (off a (192 * (q.w * b'))) (192 * c)) 192 u → InRange (off a (192 * (q.w * b'))) (192 * q.w) u := fun u hu ↦ in_sub o1.1 (by decide) cl hu
          refine Did.vecW D hg lB o (fun u hu h ↦ ?_) hv
          have hu1 := sb u hu
          have hu2 : InRange a (192 * (q.w * q.nb)) u := in_sub oa.1 (by omega) bl' hu1
          rcases hW u h with h | h | h | h
          · have e1 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oa.1 (i := 192 * (q.w * b')) (by omega)
            have e2 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oa.1 (i := 192 * (q.w * b)) (by omega)
            have i1 := (Sym.inRange_iff o1.1).1 hu1
            have i2 := (Sym.inRange_iff (oa.part (o := 192 * (q.w * b)) (m := 192 * q.w) (by omega) bl).1).1 h
            have e1 : (off a (192 * (q.w * b'))).toNat = _ := e1
            have e2 : (off a (192 * (q.w * b))).toNat = _ := e2
            omega
          · exact apart_not ac hu2 (in_sub oc.1 (by omega) bl h) oc.1 oa.1
          · exact apart_not as hu2 (in_sub M.oS.1 (by decide) (by decide) h) M.oS.1 oa.1
          · exact low_own hg (obj_in o hu) h
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact key M.oL M.oH M.lh M.ls _ (fun u h ↦ h) (hD b' hb3 0 (by decide) c hc)
        · exact key M.oH M.oL (apart_symm M.lh) M.hs _ (fun u h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim .inl fun h ↦ .inr (.inr h)) (hD b' hb3 1 (by decide) c hc)
    · exact (D'.trans D2 (W'' := q.Wt x) fun _ h ↦ h.elim id id).mono (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h

end

end ProverAsm.Bus.X64.Table.Exp
