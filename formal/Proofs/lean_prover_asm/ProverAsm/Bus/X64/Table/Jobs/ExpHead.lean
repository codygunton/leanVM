module

public import ProverAsm.Bus.X64.Table.Jobs.ExpKit
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: the head of a task

`XdMem` is what the task's code finds on its way: the closures' words and the numbers. `task_head`: from the loop's head to the gathering of the used columns: the task's
two chunks of the state, its blocks, and the words that the rest reads from the frame.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus

@[expose] public section

/-- **The job's objects**: the closures' words, the two halves `b 0` and `b 1`, the numbers and addresses, the used columns. -/
structure Xd where
  mrc : BitVec 64
  fcl : BitVec 64
  vw : BitVec 64
  bA : BitVec 64
  form : BitVec 64
  nA : BitVec 64
  colsP : BitVec 64
  hA : BitVec 64
  wA : BitVec 64
  ent : BitVec 64
  eP : BitVec 64
  usedP : BitVec 64
  b : Nat → BitVec 64
  w : Nat
  blocks : Nat
  n : Nat
  half : Nat
  el : Nat
  used : List Nat

/-- What the head finds in memory. -/
structure XdMem (x : Cx) (h : Xd) : Prop where
  oM : Obj x h.mrc 16
  oV : Obj x h.vw 48
  oF : Obj x h.fcl 80
  oB : Obj x h.bA 8
  oN : Obj x h.nA 8
  oH : Obj x h.hA 8
  oW : Obj x h.wA 8
  oU : Obj x (off h.form 56) 16
  m0 : WAt x.m0.dmem h.mrc 0 h.fcl
  m8 : WAt x.m0.dmem h.mrc 8 h.vw
  v0 : ∀ j < 2, WAt x.m0.dmem h.vw (24 * j) (h.b j)
  v8 : ∀ j < 2, WAt x.m0.dmem h.vw (24 * j + 8) (BitVec.ofNat 64 (16 * h.w))
  v16 : ∀ j < 2, WAt x.m0.dmem h.vw (24 * j + 16) (BitVec.ofNat 64 (h.blocks * h.w))
  f0 : WAt x.m0.dmem h.fcl 0 h.bA
  f8 : WAt x.m0.dmem h.fcl 8 h.form
  f16 : WAt x.m0.dmem h.fcl 16 h.nA
  f24 : WAt x.m0.dmem h.fcl 24 h.colsP
  f32 : WAt x.m0.dmem h.fcl 32 (BitVec.ofNat 64 h.n)
  f40 : WAt x.m0.dmem h.fcl 40 h.hA
  f48 : WAt x.m0.dmem h.fcl 48 h.wA
  f56 : WAt x.m0.dmem h.fcl 56 h.ent
  f64 : WAt x.m0.dmem h.fcl 64 h.eP
  f72 : WAt x.m0.dmem h.fcl 72 (BitVec.ofNat 64 h.el)
  b0 : WAt x.m0.dmem h.bA 0 (BitVec.ofNat 64 h.blocks)
  n0 : WAt x.m0.dmem h.nA 0 (BitVec.ofNat 64 h.n)
  h0 : WAt x.m0.dmem h.hA 0 (BitVec.ofNat 64 h.half)
  w0 : WAt x.m0.dmem h.wA 0 (BitVec.ofNat 64 h.w)
  u0 : WAt x.m0.dmem (off h.form 56) 0 h.usedP
  u8 : WAt x.m0.dmem (off h.form 56) 8 (BitVec.ofNat 64 h.used.length)
  wPos : 0 < h.w
  nPos : 0 < h.n
  nLt : h.n < 2 ^ 52
  small : 192 * (h.blocks * h.w) < 2 ^ 64
  usedLt : 8 * h.used.length < 2 ^ 64

/-- The blocks of task `t`. -/
def Xd.nb (h : Xd) (t : Nat) : Nat := min 16 (h.blocks - 16 * t)

/-! ## The checks -/

/-- The closure's two words, and the views of the halves. -/
def xm : Ph where
  sizes := [1920, 16, 48]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 32), (.r13, .ptr 1 0)]
  aliases := [(.load 1 8 8, 2, 0)]
  lim := []

/-- The views. -/
def xv (so : List Nat) : Ph where
  sizes := [1920, 48]
  ro := [1]
  regs := [(.rsp, .ptr 0 32), (.rsi, .ptr 1 0)]
  lim := so.map fun o ↦ (0, 32 + o, 40 + o)

def pS : Sym := .bin .mul .W64 (.reg .rcx) (.reg .r15)
def ltB : SBool := .cmp .ult .W64 (.reg .r15) ceilS
def chS (vo : Nat) : Sym := .bin .add .W64 (.load 1 vo 8) (.bin .shl .W64 (.bin .add .W64 pS (.bin .mul .W64 pS (.lit 2))) (.lit 6))
def lnS (n : Reg64) : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg n) pS) (.reg .rcx))) (.reg .rcx) (.bin .sub .W64 (.reg n) pS)

def xheadOk : Bool := goesX Closure6Closure0Closure1.code xm [] [] [] [56, 1450] 49 56 [.rcx, .rsi, .r8, .r9]
  [(.rsi, .load 1 8 8), (.r8, .load 1 0 8), (.rcx, .load 2 8 8), (.r9, .load 2 16 8)] [] [] [] [(zeroB (.load 2 8 8), true)]
def xlo (e : Nat) : Bool := goesX Closure6Closure0Closure1.code (xv [32]) [] [] [] [67, 87, 91] e 67 [.rax] [] [] [] [] [(.not ltB, true), (ltB, false)]
def xloB : Bool := goesX Closure6Closure0Closure1.code (xv [32]) [] [] [] [91] 67 91 [.rax, .r9] [(.r9, lnS .r9)] [(.mem 0 64, chS 0)] [] [] []
def xmid : Bool := goesX Closure6Closure0Closure1.code (xv []) [] [] [] [96, 1450] 91 96 [.rcx, .rax, .r10] [(.rcx, .load 1 32 8), (.r10, .load 1 40 8)] [] [] [] [(zeroB (.load 1 32 8), true)]
def xhi (e : Nat) : Bool := goesX Closure6Closure0Closure1.code (xv [24, 384, 608]) [] [] [] [131] e 131 [.rax, .r10] []
  [(.mem 0 56, chS 24), (.mem 0 640, lnS .r10), (.mem 0 416, .reg .r9)] [] [] [(.not ltB, true)]

/-- The fold closure's words, the number of blocks, the used columns' slice. -/
def xf : Ph where
  sizes := [1920, 80, 8, 16]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 32), (.r8, .ptr 1 0)]
  aliases := [(.load 1 0 8, 2, 0), (.load 1 8 8, 3, -56)]
  lim := [(0, 80, 88), (0, 168, 176), (0, 200, 208), (0, 448, 456), (0, 480, 488), (0, 544, 552), (0, 576, 584), (0, 672, 680), (0, 864, 872)]

def t16S : Sym := .bin .shl .W64 (.reg .r15) (.lit 4)
def endS : Sym := .ite (.cmp .ult .W64 (.load 2 0 8) (.bin .add .W64 t16S (.lit 16))) (.load 2 0 8) (.bin .add .W64 t16S (.lit 16))
def cntS : Sym := .ite (.not (.cmp .ult .W64 endS t16S)) (.bin .sub .W64 endS t16S) (.lit 0)

def xform (j : Nat) (z : Bool) : Bool := goesX Closure6Closure0Closure1.code xf [] [] [] [171, 245] 131 j [.rax, .rbx, .rcx, .rdx, .rsi, .r13, .r15]
  (if z then [] else [(.rbx, .load 1 16 8), (.r13, .load 1 40 8), (.rdx, .load 3 0 8)])
  ([(.mem 0 200, .load 1 8 8), (.mem 0 672, endS), (.mem 0 80, t16S), (.mem 0 168, .reg .r15), (.mem 0 448, .ptr 1 0)] ++
    if z then [] else [(.mem 0 480, .load 1 32 8), (.mem 0 864, cntS), (.mem 0 544, .load 1 24 8), (.mem 0 576, .bin .add .W64 (.load 3 0 8) (.bin .mul .W64 (.load 3 8 8) (.lit 8)))]) [] []
  [(zeroB (.load 3 8 8), !z)]

def xfL : List (Nat × Nat) := xf.lim.map (·.2)
def xheadL : List (Nat × Nat) := [(56, 64), (64, 72), (80, 88), (168, 176), (200, 208), (416, 424), (448, 456), (480, 488), (544, 552), (576, 584), (640, 648), (672, 680), (864, 872)]
def xheadCh : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r13, .r15]

end

public section

theorem xhead_ok : (xheadOk && xlo 63 && xlo 83 && xloB && xmid && xhi 103 && xhi 109 && xform 171 false && xform 245 true) = true := by decide +kernel

/-- The regions of `xf`, as their checks ask. -/
theorem ro_all {x : Cx} {p : Ph} {rest : List (BitVec 64 × Nat)} (hp : p.ro = (List.range rest.length).map (· + 1)) (ho : ∀ q ∈ rest, Obj x q.1 q.2) :
    0 ∉ p.ro ∧ (∀ r a n, rest[r]? = some (a, n) → (r + 1 ∈ p.ro → Obj x a n) ∧ (r + 1 ∉ p.ro → WObj x a n)) ∧ ∀ r < rest.length, ∀ r' < rest.length, r + 1 ∉ p.ro → r' + 1 ∉ p.ro → r = r' := by
  have h1 : ∀ r < rest.length, r + 1 ∈ p.ro := fun r hr ↦ by rw [hp]; exact List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩
  refine ⟨by rw [hp]; simp, fun r a n h ↦ ⟨fun _ ↦ ho (a, n) (List.mem_of_getElem? h), fun h' ↦ absurd (h1 r (List.getElem?_eq_some_iff.1 h).1) h'⟩, fun r hr _ _ h ↦ absurd (h1 r hr) h⟩

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {h : Xd}

theorem chS_eval {env : Env} {vo : Nat} {a : BitVec 64} {CW t : Nat} (hl : (Sym.load 1 vo 8).eval env = a) (hp : pS.eval env = BitVec.ofNat 64 (CW * t)) : (chS vo).eval env = off a (192 * (CW * t)) := by
  have e3 := ev_shl (j := 6) (ev_add hp (ev_mul hp (ev_lit 2))) (by decide)
  refine (congrArg₂ (BinOp.apply .add .W64) hl e3).trans ?_
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show (CW * t + CW * t * 2) * 2 ^ 6 = 192 * (CW * t) by omega]

theorem lnS_eval {env : Env} {n : Reg64} {Q CW t : Nat} (hn : env.regs n = BitVec.ofNat 64 Q) (hc : env.regs .rcx = BitVec.ofNat 64 CW) (hp : pS.eval env = BitVec.ofNat 64 (CW * t)) (hlt : CW * t < Q) (hQ : Q < 2 ^ 64)
    (hCW : CW < 2 ^ 64) : (lnS n).eval env = BitVec.ofNat 64 (min CW (Q - CW * t)) :=
  ev_min' (ev_sub (show (Sym.reg n).eval env = _ from hn) hp (by omega)) (show (Sym.reg .rcx).eval env = _ from hc) (by omega) hCW

/-- **The head of task `t`.** -/
theorem task_head (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (H : XdMem x h) (A : AtX x k 49 st) {t : Nat} (ht : 16 * t < h.blocks)
    (h13 : reg st.data .r13 = h.mrc) (h15 : reg st.data .r15 = BitVec.ofNat 64 t) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if h.used.length = 0 then 245 else 171)) xheadCh xheadL (fun _ ↦ False) st st' →
      FV x st'.data 24 (off (h.b 1) (192 * (16 * t * h.w))) → FV x st'.data 32 (off (h.b 0) (192 * (16 * t * h.w))) → FV x st'.data 384 (BitVec.ofNat 64 (h.nb t * h.w)) → FV x st'.data 608 (BitVec.ofNat 64 (h.nb t * h.w)) →
      FV x st'.data 416 h.fcl → FV x st'.data 136 (BitVec.ofNat 64 t) → FV x st'.data 48 (BitVec.ofNat 64 (16 * t)) → FV x st'.data 640 (BitVec.ofNat 64 (min h.blocks (16 * t + 16))) → FV x st'.data 168 h.form →
      (h.used.length ≠ 0 → reg st'.data .rbx = h.nA ∧ reg st'.data .r13 = h.hA ∧ reg st'.data .rdx = h.usedP ∧ FV x st'.data 832 (BitVec.ofNat 64 (h.nb t)) ∧ FV x st'.data 512 h.colsP ∧
        FV x st'.data 448 (BitVec.ofNat 64 h.n) ∧ FV x st'.data 544 (off h.usedP (8 * h.used.length))) → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hz := A.fsz
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have sm := H.small
  have wp := H.wPos
  have ok := xhead_ok
  have qk := xquots_ok
  simp only [Bool.and_eq_true] at ok qk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩ := ok
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, -⟩, -⟩, -⟩, -⟩ := qk
  have bw : h.blocks ≤ h.blocks * h.w := Nat.le_mul_of_pos_right _ wp
  have ww : h.w ≤ h.blocks * h.w := Nat.le_mul_of_pos_left _ (by omega)
  have cw0 : 0 < 16 * h.w := by omega
  have cw64 : 16 * h.w < 2 ^ 64 := by omega
  have tcw : t * (16 * h.w) < h.blocks * h.w := by
    rw [← Nat.mul_assoc, Nat.mul_comm t 16]
    exact Nat.mul_lt_mul_of_pos_right ht wp
  have cwt : 16 * h.w * t = 16 * t * h.w := Nat.mul_right_comm ..
  have len : min (16 * h.w) (h.blocks * h.w - 16 * h.w * t) = h.nb t * h.w := by
    unfold Xd.nb
    rw [cwt, show h.blocks * h.w - 16 * t * h.w = (h.blocks - 16 * t) * h.w by rw [Nat.sub_mul]]
    rcases Nat.le_total 16 (h.blocks - 16 * t) with hl | hl
    · rw [Nat.min_eq_left hl, Nat.min_eq_left (Nat.mul_le_mul_right _ hl)]
    · rw [Nat.min_eq_right hl, Nat.min_eq_right (Nat.mul_le_mul_right _ hl)]
  have t64 : t < 2 ^ 64 := by omega
  -- the two chunks' common part
  have ceil : ∀ {d : MachineData} {bs : List (BitVec 64 × Nat)} {p : Ph}, reg d .r15 = BitVec.ofNat 64 t → reg d .rax = BitVec.ofNat 64 (h.blocks * h.w / (16 * h.w)) → reg d .rdx = BitVec.ofNat 64 (h.blocks * h.w % (16 * h.w)) →
      ltB.eval (p.env bs d) = true := fun {d bs p} h1 h2 h3 ↦ by
    have mlt : h.blocks * h.w % (16 * h.w) < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ cw0) cw64
    rw [ltB, eval_ult (env := p.env bs d) (s := .reg .r15) h1 (ev_ceil h2 h3 mlt) t64 (by
      have := Nat.div_le_self (h.blocks * h.w) (16 * h.w)
      split <;> omega)]
    exact decide_eq_true (ceil_lt cw0 tcw)
  have pe : ∀ {d : MachineData} {bs : List (BitVec 64 × Nat)} {p : Ph}, reg d .r15 = BitVec.ofNat 64 t → reg d .rcx = BitVec.ofNat 64 (16 * h.w) → pS.eval (p.env bs d) = BitVec.ofNat 64 (16 * h.w * t) := fun {d bs p} h1 h2 ↦
    ev_mul (env := p.env bs d) (s := .reg .rcx) (t := .reg .r15) h2 h1
  -- the closure's words
  have hr1 : Rgs x xm (fr x [(h.mrc, 16), (h.vw, 48)]) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xm) (rest := [(h.mrc, 16), (h.vw, 48)]) rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨H.oM, H.oV⟩)
    exact A.rgs a b c
  have hwf1 := hr1.wf hg A.kept
  have l8 : (Sym.load 1 8 8).eval (xm.env (fr x [(h.mrc, 16), (h.vw, 48)]) st.data) = h.vw := rd_load hwf1 (r := 1) (n := 16) rfl H.oM hR H.m8 (by decide)
  have lc : (Sym.load 2 8 8).eval (xm.env (fr x [(h.mrc, 16), (h.vw, 48)]) st.data) = BitVec.ofNat 64 (16 * h.w) := rd_load hwf1 (r := 2) (n := 48) rfl H.oV hR (H.v8 0 (by decide)) (by decide)
  have s0 := A.start (p := xm) hr1 ⟨rfl, rfl, rfl, trivial⟩ rfl rfl rfl (by
    simp only [xm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.rsp.trans (rsp_x x), h13.trans (BitVec.add_zero _).symm⟩) (by
    simp only [xm, List.mem_singleton, forall_eq]
    exact l8.trans (BitVec.add_zero _).symm)
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr1 hg s0 (by simp) k1 ?_ (by simp [xm]) (by simp [xm]) fun s1 d1 r1 _ _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [ev_zero lc cw0 cw64]
    exact Bool.false_ne_true
  have A1 := A.next d1 (by simp)
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read hg (by simp) hF ha).trans (hR a ha)
  have si1 : reg s1.data .rsi = h.vw := (r1 (.rsi, .load 1 8 8) (by simp)).trans l8
  have f1 : reg s1.data .r8 = h.fcl := (r1 (.r8, .load 1 0 8) (by simp)).trans (rd_load hwf1 (r := 1) (n := 16) rfl H.oM hR H.m0 (by decide))
  have c1 : reg s1.data .rcx = BitVec.ofNat 64 (16 * h.w) := (r1 (.rcx, .load 2 8 8) (by simp)).trans lc
  have n1 : reg s1.data .r9 = BitVec.ofNat 64 (h.blocks * h.w) := (r1 (.r9, .load 2 16 8) (by simp)).trans (rd_load hwf1 (r := 2) (n := 48) rfl H.oV hR (H.v16 0 (by decide)) (by decide))
  have t1 : reg s1.data .r15 = BitVec.ofNat 64 t := (d1.regs _ (by simp)).trans h15
  refine quot_x hlift hpl q1 A1 n1 c1 (by omega) cw64 cw0 fun s2 e he d2 ax2 dx2 ↦ ?_
  have A2 := A1.next d2 (by simp)
  have R2 : ∀ a, x.R a → s2.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d2.read hg (by simp) hF ha).trans (R1 a ha)
  have g2 : ∀ {r}, r ∉ [Reg64.rax, .rdx] → s2.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦ d2.regs _ hr
  have hrv : ∀ {so : List Nat} {i : Nat} {s : MachineState}, AtX x k i s → Rgs x (xv so) (fr x [(h.vw, 48)]) := fun {so i s} A ↦ by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xv so) (rest := [(h.vw, 48)]) rfl (by simp only [List.mem_singleton, forall_eq]; exact H.oV)
    exact A.rgs a b c
  have sv : ∀ {so : List Nat} {i : Nat} {s : MachineState}, AtX x k i s → reg s.data .rsi = h.vw → PSt (xv so) (fr x [(h.vw, 48)]) k i s.data [] (fun _ ↦ 0) [] s := fun {so i s} A hs ↦
    A.start (p := xv so) (hrv A) ⟨rfl, rfl, trivial⟩ rfl rfl rfl (by
      simp only [xv, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_x x), hs.trans (BitVec.add_zero _).symm⟩) (fun _ hm ↦ by cases hm)
  have lim0 : ∀ so : List Nat, ∀ q ∈ (xv so).lim, 0 < q.1 → False := fun so q hq h0 ↦ by
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 hq
    exact absurd h0 (Nat.lt_irrefl _)
  -- the lower chunk
  have kl : xlo e = true := by rcases he with rfl | rfl; exacts [k2, k3]
  have t2 := (g2 (by simp)).trans t1
  refine PSt.toX (vc := []) (L := [(64, 72)]) (W := fun _ ↦ False) hlift hpl (hrv A2) hg (sv A2 ((g2 (by simp)).trans si1)) (by simp) kl ?_ (by simp [xv]) (fun q hq h0 ↦ (lim0 _ q hq h0).elim) fun s3 d3 _ _ _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [ev_not, ceil t2 ax2 dx2]; decide
    · rw [ceil t2 ax2 dx2]; decide
  have A3 := A2.next d3 (by simp)
  have g3 : ∀ {r}, r ∉ [Reg64.rax, .rdx] → s3.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦ (d3.regs _ fun h ↦ hr (by simp at h; simp [h])).trans (g2 hr)
  have R3 : ∀ a, x.R a → s3.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d3.read hg (by rw [hz]; decide) hF ha).trans (R2 a ha)
  have t3 := (g3 (by simp)).trans t1
  have c3 := (g3 (by simp)).trans c1
  refine PSt.toX (vc := []) (L := [(64, 72)]) (W := fun _ ↦ False) hlift hpl (hrv A3) hg (sv A3 ((g3 (by simp)).trans si1)) (by simp) k4 (by simp) (by simp [xv]) (fun q hq h0 ↦ (lim0 _ q hq h0).elim) fun s4 d4 r4 m4 _ _ ↦ ?_
  have A4 := A3.next d4 (by simp)
  have R4 : ∀ a, x.R a → s4.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d4.read hg (by rw [hz]; decide) hF ha).trans (R3 a ha)
  have hwf3 := (hrv (so := [32]) A3).wf hg A3.kept
  have f32 : FV x s4.data 32 (off (h.b 0) (192 * (16 * t * h.w))) := fv_of A4 (hrv (so := [32]) A4) (by decide) ((m4 (.mem 0 64, chS 0) (by simp)).trans
    ((chS_eval (rd_load hwf3 (r := 1) (n := 48) rfl H.oV R3 (H.v0 0 (by decide)) (by decide)) (pe t3 c3)).trans (by rw [cwt])))
  have n4 : reg s4.data .r9 = BitVec.ofNat 64 (h.nb t * h.w) := (r4 (.r9, lnS .r9) (by simp)).trans ((lnS_eval ((g3 (by simp)).trans n1) c3 (pe t3 c3) (by rw [Nat.mul_comm]; exact tcw) (by omega) cw64).trans (by rw [len]))
  have g4 : ∀ {r}, r ∉ [Reg64.rax, .rdx, .r9] → s4.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦ (d4.regs _ fun h ↦ hr (by simp at h; rcases h with h | h <;> simp [h])).trans (g3 fun h ↦ hr (by simp at h; rcases h with h | h <;> simp [h]))
  -- the upper one
  have hwf4 := (hrv (so := []) A4).wf hg A4.kept
  have lc' : (Sym.load 1 32 8).eval ((xv []).env (fr x [(h.vw, 48)]) s4.data) = BitVec.ofNat 64 (16 * h.w) := rd_load hwf4 (r := 1) (n := 48) rfl H.oV R4 (H.v8 1 (by decide)) (by decide)
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl (hrv A4) hg (sv A4 ((g4 (by simp)).trans si1)) (by simp) k5 ?_ (by simp [xv]) (fun q hq h0 ↦ (lim0 _ q hq h0).elim) fun s5 d5 r5 _ _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [ev_zero lc' cw0 cw64]
    exact Bool.false_ne_true
  have A5 := A4.next d5 (by simp)
  have R5 : ∀ a, x.R a → s5.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d5.read hg (by simp) hF ha).trans (R4 a ha)
  have c5 : reg s5.data .rcx = BitVec.ofNat 64 (16 * h.w) := (r5 (.rcx, .load 1 32 8) (by simp)).trans lc'
  have n5 : reg s5.data .r10 = BitVec.ofNat 64 (h.blocks * h.w) := (r5 (.r10, .load 1 40 8) (by simp)).trans (rd_load hwf4 (r := 1) (n := 48) rfl H.oV R4 (H.v16 1 (by decide)) (by decide))
  refine quot_x hlift hpl q2 A5 n5 c5 (by omega) cw64 cw0 fun s6 e' he' d6 ax6 dx6 ↦ ?_
  have A6 := A5.next d6 (by simp)
  have R6 : ∀ a, x.R a → s6.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d6.read hg (by simp) hF ha).trans (R5 a ha)
  have g6 : ∀ {r}, r ∉ [Reg64.rax, .rdx, .r9, .rcx, .r10] → s6.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦
    (d6.regs _ fun h ↦ hr (by simp at h; rcases h with h | h <;> simp [h])).trans ((d5.regs _ fun h ↦ hr (by simp at h; rcases h with h | h | h <;> simp [h])).trans (g4 fun h ↦ hr (by simp at h; rcases h with h | h | h <;> simp [h])))
  have t6 := (g6 (by simp)).trans t1
  have c6 := (d6.regs .rcx (by simp)).trans c5
  have kh : xhi e' = true := by rcases he' with rfl | rfl; exacts [k6, k7]
  refine PSt.toX (vc := []) (L := [(56, 64), (416, 424), (640, 648)]) (W := fun _ ↦ False) hlift hpl (hrv A6) hg (sv A6 ((g6 (by simp)).trans si1)) (by simp) kh ?_ (by simp [xv]) (fun q hq h0 ↦ (lim0 _ q hq h0).elim) fun s7 d7 _ m7 _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [ev_not, ceil t6 ax6 dx6]; decide
  have A7 := A6.next d7 (by simp)
  have R7 : ∀ a, x.R a → s7.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d7.read hg (by rw [hz]; decide) hF ha).trans (R6 a ha)
  have hwf6 := (hrv (so := [24, 384, 608]) A6).wf hg A6.kept
  have f24 : FV x s7.data 24 (off (h.b 1) (192 * (16 * t * h.w))) := fv_of A7 (hrv (so := [24, 384, 608]) A7) (by decide) ((m7 (.mem 0 56, chS 24) (by simp)).trans
    ((chS_eval (rd_load hwf6 (r := 1) (n := 48) rfl H.oV R6 (H.v0 1 (by decide)) (by decide)) (pe t6 c6)).trans (by rw [cwt])))
  have f608 : FV x s7.data 608 (BitVec.ofNat 64 (h.nb t * h.w)) := fv_of A7 (hrv (so := [24, 384, 608]) A7) (by decide) ((m7 (.mem 0 640, lnS .r10) (by simp)).trans
    ((lnS_eval ((d6.regs .r10 (by simp)).trans n5) c6 (pe t6 c6) (by rw [Nat.mul_comm]; exact tcw) (by omega) cw64).trans (by rw [len])))
  have f384 : FV x s7.data 384 (BitVec.ofNat 64 (h.nb t * h.w)) := fv_of A7 (hrv (so := [24, 384, 608]) A7) (by decide) ((m7 (.mem 0 416, .reg .r9) (by simp)).trans
    ((d6.regs .r9 (by simp)).trans ((d5.regs .r9 (by simp)).trans n4)))
  have f32 := ((f32.did d5 hg hz hF (by decide)).did d6 hg hz hF (by decide)).did d7 hg hz hF (by decide)
  have g7 : ∀ {r}, r ∉ [Reg64.rax, .rdx, .r9, .rcx, .r10] → s7.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦ (d7.regs _ fun h ↦ hr (by simp at h; rcases h with h | h <;> simp [h])).trans (g6 hr)
  have t7 : reg s7.data .r15 = BitVec.ofNat 64 t := (g7 (by simp)).trans t1
  have f7 : reg s7.data .r8 = h.fcl := (g7 (by simp)).trans f1
  -- the closure of the blocks
  let rest : List (BitVec 64 × Nat) := [(h.fcl, 80), (h.bA, 8), (off h.form 56, 16)]
  have hr : Rgs x xf (fr x rest) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xf) (rest := rest) rfl (by simp only [rest, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨H.oF, H.oB, H.oU⟩)
    exact A7.rgs a b c
  have hwf := hr.wf hg A7.kept
  let env := xf.env (fr x rest) s7.data
  have lf : ∀ {o : Nat} {v : BitVec 64}, WAt x.m0.dmem h.fcl o v → o + 8 ≤ 80 → (Sym.load 1 o 8).eval env = v := fun hv ho ↦ rd_load hwf (r := 1) (n := 80) rfl H.oF R7 hv ho
  have lb : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 h.blocks := rd_load hwf (r := 2) (n := 8) rfl H.oB R7 H.b0 (by decide)
  have lu : (Sym.load 3 0 8).eval env = h.usedP := rd_load hwf (r := 3) (n := 16) rfl H.oU R7 H.u0 (by decide)
  have lul : (Sym.load 3 8 8).eval env = BitVec.ofNat 64 h.used.length := rd_load hwf (r := 3) (n := 16) rfl H.oU R7 H.u8 (by decide)
  have ul := H.usedLt
  have b56 : h.form = off h.form 56 + BitVec.ofInt 64 (-56) := by
    show h.form = h.form + 56#64 + BitVec.ofInt 64 (-56)
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have sf := A7.start (p := xf) hr ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl rfl rfl (by
    simp only [xf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A7.rsp.trans (rsp_x x), f7.trans (BitVec.add_zero _).symm⟩) (by
    simp only [xf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(lf H.f0 (by decide)).trans (BitVec.add_zero _).symm, (lf H.f8 (by decide)).trans b56⟩)
  have zu : (zeroB (.load 3 8 8)).eval env = decide (h.used.length = 0) := by
    by_cases h0 : h.used.length = 0
    · rw [zeroB, eval_test, lul, h0]; rfl
    · rw [ev_zero lul (by omega) (by omega), decide_eq_false h0]
  have e16 : t16S.eval env = BitVec.ofNat 64 (16 * t) := (ev_shl (j := 4) (show (Sym.reg .r15).eval env = _ from t7) (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))
  have ee : endS.eval env = BitVec.ofNat 64 (min h.blocks (16 * t + 16)) := ev_min lb (ev_add e16 (ev_lit 16)) (by omega) (by omega)
  have ec : cntS.eval env = BitVec.ofNat 64 (h.nb t) := by
    rw [cntS, ev_ite, ev_not, eval_ult ee e16 (by omega) (by omega), decide_eq_false (by omega)]
    rw [Bool.not_false, ite_eq_left rfl, ev_sub ee e16 (by omega)]
    exact congrArg (BitVec.ofNat 64) (by unfold Xd.nb; omega)
  have kf : xform (if h.used.length = 0 then 245 else 171) (decide (h.used.length = 0)) = true := by
    by_cases h0 : h.used.length = 0
    · simp only [h0, ite_true, decide_true]; exact k9
    · simp only [h0, ite_false, decide_false]; exact k8
  refine PSt.toX (vc := []) (L := xfL) (W := fun _ ↦ False) hlift hpl hr hg sf (by simp) kf ?_ (by decide) (fun q hq h0 ↦ absurd h0 ((show ∀ q ∈ xf.lim, ¬ 0 < q.1 by decide) q hq)) fun s8 d8 r8 m8 _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [zu]
    cases decide (h.used.length = 0) <;> decide
  have A8 := A7.next d8 (by simp)
  have mm : ∀ {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {a b : MachineState}, Did x pc ch L (fun _ ↦ False) a b → (ch.all fun r ↦ xheadCh.any (· == r)) = true →
      (L.all fun q ↦ xheadL.any fun q' ↦ decide (q'.1 ≤ q.1) && decide (q.2 ≤ q'.2)) = true → Did x pc xheadCh xheadL (fun _ ↦ False) a b := fun d h1 h2 ↦ d.mono (fun _ hr ↦ mem_ch h1 hr) (fW_mono h2) fun _ h ↦ h
  have F : ∀ a : BitVec 64, False ∨ False → False := fun _ h ↦ h.elim id id
  have D := ((((((((mm d1 (by decide) (by decide)).trans (mm d2 (by decide) (by decide)) F).trans (mm d3 (by decide) (by decide)) F).trans (mm d4 (by decide) (by decide)) F).trans (mm d5 (by decide) (by decide)) F).trans
    (mm d6 (by decide) (by decide)) F).trans (mm d7 (by decide) (by decide)) F).trans (mm d8 (by decide) (by decide)) F).mono (ch' := xheadCh) (L' := xheadL) (W' := fun _ ↦ False) (by simp)
      (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  have fv : ∀ (o : Nat) (s : Sym) (v : BitVec 64), o ≤ 1880 → (Loc.mem 0 (32 + o), s) ∈ ([(.mem 0 200, .load 1 8 8), (.mem 0 672, endS), (.mem 0 80, t16S), (.mem 0 168, .reg .r15), (.mem 0 448, .ptr 1 0)] : List (Loc × Sym)) → s.eval env = v → FV x s8.data o v :=
    fun o s v ho hs hv ↦ fv_of A8 (p := xf) (bs := fr x rest) hr ho ((m8 _ (List.mem_append_left _ hs)).trans hv)
  have f8 : FV x s8.data 416 h.fcl := fv 416 (.ptr 1 0) _ (by decide) (by simp) (BitVec.add_zero _)
  refine cont s8 D (f24.did d8 hg hz hF (by decide)) (f32.did d8 hg hz hF (by decide)) (f384.did d8 hg hz hF (by decide)) (f608.did d8 hg hz hF (by decide)) f8 (fv 136 (.reg .r15) _ (by decide) (by simp) t7)
    (fv 48 t16S _ (by decide) (by simp) e16) (fv 640 endS _ (by decide) (by simp) ee) (fv 168 (.load 1 8 8) _ (by decide) (by simp) (lf H.f8 (by decide))) fun h0 ↦ ?_
  rw [decide_eq_false h0] at r8 m8
  have fw : ∀ (o : Nat) (s : Sym) (v : BitVec 64), o ≤ 1880 → (Loc.mem 0 (32 + o), s) ∈ ([(.mem 0 480, .load 1 32 8), (.mem 0 864, cntS), (.mem 0 544, .load 1 24 8), (.mem 0 576, .bin .add .W64 (.load 3 0 8) (.bin .mul .W64 (.load 3 8 8) (.lit 8)))] : List (Loc × Sym)) →
      s.eval env = v → FV x s8.data o v := fun o s v ho hs hv ↦ fv_of A8 (p := xf) (bs := fr x rest) hr ho ((m8 _ (List.mem_append_right _ hs)).trans hv)
  refine ⟨(r8 (.rbx, .load 1 16 8) (by simp)).trans (lf H.f16 (by decide)), (r8 (.r13, .load 1 40 8) (by simp)).trans (lf H.f40 (by decide)), (r8 (.rdx, .load 3 0 8) (by simp)).trans lu, fw 832 cntS _ (by decide) (by simp) ec,
    fw 512 (.load 1 24 8) _ (by decide) (by simp) (lf H.f24 (by decide)), fw 448 (.load 1 32 8) _ (by decide) (by simp) (lf H.f32 (by decide)),
    fw 544 (.bin .add .W64 (.load 3 0 8) (.bin .mul .W64 (.load 3 8 8) (.lit 8))) _ (by decide) (by simp) ?_⟩
  refine (congrArg₂ (BinOp.apply .add .W64) lu (ev_mul lul (ev_lit 8))).trans ?_
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.mul_comm h.used.length]

end

end ProverAsm.Bus.X64.Table.Exp
