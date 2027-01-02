module

public import ProverAsm.Bus.X64.Table.Jobs.Ctl
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: the head of a task

`map_reduce_chunks_mut` gives a task its chunk of each of the four quarters, by four divisions that tell whether the quarter has a chunk `t`, and
`fold_and_message` counts the chunks' blocks, by four more.

- `Hd`, `HdMem`: the words that the head reads. `chunk_step`: one chunk. `head_task`: from the head of task `t` to its first block, with the task `Hd.tk`.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- **The job's objects**: the closures' words, the four quarters `b 0` to `b 3`, the numbers and addresses. -/
structure Hd where
  mrc : BitVec 64
  fcl : BitVec 64
  vw : BitVec 64
  wA : BitVec 64
  bA : BitVec 64
  r : BitVec 64
  eP : BitVec 64
  aO : BitVec 64
  sl : BitVec 64
  b : Nat → BitVec 64
  w : Nat
  m : Nat
  blocks : Nat
  el : Nat
  one : Bool

/-- What the head finds in memory. -/
structure HdMem (x : Cx) (h : Hd) : Prop where
  oM : Obj x h.mrc 16
  oV : Obj x h.vw 96
  oF : Obj x h.fcl 48
  oW : Obj x h.wA 8
  oB : Obj x h.bA 8
  m0 : WAt x.m0.dmem h.mrc 0 h.fcl
  m8 : WAt x.m0.dmem h.mrc 8 h.vw
  v0 : ∀ j < 4, WAt x.m0.dmem h.vw (24 * j) (h.b j)
  v8 : ∀ j < 4, WAt x.m0.dmem h.vw (24 * j + 8) (BitVec.ofNat 64 (32 * h.w))
  v16 : ∀ j < 4, WAt x.m0.dmem h.vw (24 * j + 16) (BitVec.ofNat 64 (h.blocks * h.w))
  f0 : WAt x.m0.dmem h.fcl 0 h.wA
  f8 : WAt x.m0.dmem h.fcl 8 h.bA
  f16 : WAt x.m0.dmem h.fcl 16 h.r
  f24 : WAt x.m0.dmem h.fcl 24 h.eP
  f32 : WAt x.m0.dmem h.fcl 32 (BitVec.ofNat 64 h.el)
  f40 : WAt x.m0.dmem h.fcl 40 h.aO
  w0 : WAt x.m0.dmem h.wA 0 (BitVec.ofNat 64 h.w)
  b0 : WAt x.m0.dmem h.bA 0 (BitVec.ofNat 64 h.blocks)
  odd : h.w = 1 + 2 * h.m
  small : 192 * (h.blocks * h.w) < 2 ^ 64

/-- The blocks of task `t`. -/
def Hd.nb (h : Hd) (t : Nat) : Nat := min 32 (h.blocks - 32 * t)

/-- **Task `t`.** -/
def Hd.tk (h : Hd) (t : Nat) : Tk where
  lo := off (h.b 0) (192 * (32 * t * h.w))
  hi := off (h.b 1) (192 * (32 * t * h.w))
  lu := off (h.b 2) (192 * (32 * t * h.w))
  hu := off (h.b 3) (192 * (32 * t * h.w))
  r := h.r
  eP := h.eP
  aO := h.aO
  sl := h.sl
  w := h.w
  m := h.m
  nb := h.nb t
  t0 := 32 * t
  el := h.el
  one := h.one

/-! ## The checks -/

/-- The views, the closure's words, the width and the number of blocks are the regions `1` to `4`. -/
def wp (so : Nat) : Ph where
  sizes := [2088, 96, 48, 8, 8]
  ro := [1, 2, 3, 4]
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.r10, .ptr 2 0)]
  aliases := [(.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0)]
  lim := [(0, 8 + so, 16 + so)]

/-- The closure's two words, then as `wp`. -/
def mp : Ph where
  sizes := [2088, 16, 96]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
  aliases := [(.load 1 8 8, 2, 0)]
  lim := []

/-- The end of the head. -/
def fp : Ph where
  sizes := [2088, 48, 8]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8), (.r10, .ptr 1 0)]
  aliases := [(.load 1 8 8, 2, 0)]
  lim := [(0, 32, 40), (0, 224, 288)]

/-- The quotient rounded up. -/
def ceilS : Sym := .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))
def prodS (c : Reg64) : Sym := .bin .mul .W64 (.reg c) (.reg .r14)
def baseS (vo : Nat) (c : Reg64) : Sym :=
  .bin .add .W64 (.load 1 vo 8) (.bin .shl .W64 (.bin .add .W64 (prodS c) (.bin .mul .W64 (prodS c) (.lit 2))) (.lit 6))
def lenS (c n : Reg64) : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg n) (prodS c)) (.reg c))) (.reg c) (.bin .sub .W64 (.reg n) (prodS c))
def zeroB (z : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 z z) (.lit 0)

def chunkOk (e next : Nat) (c n : Reg64) (vo so : Nat) (z : Sym) (ex : List (Reg64 × Sym)) (ch : List Reg64) : Bool :=
  goes (wp so) [next, 1360, 1345] e next ch ((n, lenS c n) :: ex) [(.mem 0 (8 + so), baseS vo c)]
    [(zeroB z, true), (.cmp .ult .W64 (.reg .r14) ceilS, false), (.not (.cmp .ult .W64 (.reg .r14) ceilS), true)]

/-- A chunk's sites: the division's, the next cut, the registers of the chunk's width and of the quarter's length, the view's offset, the frame's word. -/
structure Ck where
  i : Nat
  s : Nat
  s' : Nat
  next : Nat
  c : Reg64
  n : Reg64
  vo : Nat
  so : Nat
  z : Sym
  ex : List (Reg64 × Sym)
  ch : List Reg64

def ck0 : Ck := ⟨102, 108, 128, 142, .rdi, .rcx, 0, 8, .load 1 32 8, [(.r8, .load 1 32 8), (.rdi, .load 1 40 8)], [.rax, .rcx, .r8, .rdi]⟩
def ck1 : Ck := ⟨142, 148, 168, 182, .r8, .rdi, 24, 0, .load 1 56 8, [(.r9, .load 1 56 8), (.r8, .load 1 64 8)], [.rax, .rdi, .r9, .r8]⟩
def ck2 : Ck := ⟨182, 188, 208, 222, .r9, .r8, 48, 40, .load 1 80 8, [(.r11, .load 1 80 8), (.r9, .load 1 88 8)], [.rax, .r8, .r11, .r9]⟩
def ck3 : Ck := ⟨222, 228, 248, 262, .r11, .r9, 72, 32, .load 3 0 8, [(.rsi, .load 3 0 8)], [.rax, .r9, .rsi]⟩

def Ck.ok (q : Ck) : Bool := quotOk q.i q.s q.s' q.n q.c && chunkOk (q.s + 1) q.next q.c q.n q.vo q.so q.z q.ex q.ch && chunkOk (q.s' + 1) q.next q.c q.n q.vo q.so q.z q.ex q.ch &&
  [Reg64.rax, .rdx].all (fun r ↦ !(r == q.c) && !(r == q.n)) && !(q.ch.any (· == .rsp)) && decide (q.so ≤ 40) && decide (q.vo + 8 ≤ 96)

/-- The task's count, as the code computes it. -/
def m1S : Sym := .ite (.cmp .ult .W64 (.reg .rax) (.reg .rdi)) (.reg .rax) (.reg .rdi)
def m2S : Sym := .ite (.not (.cmp .ult .W64 m1S (.reg .rcx))) (.reg .rcx) m1S
def t32S : Sym := .bin .shl .W64 (.reg .r14) (.lit 5)
def m3S : Sym := .ite (.cmp .ult .W64 (.load 2 0 8) (.bin .add .W64 t32S (.lit 32))) (.load 2 0 8) (.bin .add .W64 t32S (.lit 32))
def m4S : Sym := .ite (.not (.cmp .ult .W64 m3S t32S)) (.bin .sub .W64 m3S t32S) (.lit 0)
def nbS : Sym := .ite (.cmp .ult .W64 m2S m4S) m2S m4S
def halfS : Sym := .bin .shr .W64 (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)) (.lit 1)

def finOk (e : Nat) : Bool :=
  goes fp [89, 835] e 835 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r13, .r14]
    [(.r8, .lit 0), (.r9, .load 1 16 8), (.r10, .bin .add .W64 (.load 0 16 8) (.lit 544)), (.r13, .bin .add .W64 (.load 0 8 8) (.lit 544))]
    [(.mem 0 224, .reg .r14), (.mem 0 280, t32S), (.mem 0 272, nbS), (.mem 0 264, .load 1 24 8), (.mem 0 32, .load 1 32 8), (.mem 0 256, .load 1 40 8),
      (.mem 0 248, .bin .sub .W64 (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)) halfS), (.mem 0 232, .bin .add .W64 (.bin .sub .W64 halfS (.reg .rsi)) (.lit 1)),
      (.mem 0 240, .bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rsi) (.lit 6)) (.lit 2)))]
    [(zeroB nbS, true)]

end

public theorem cks_ok : (ck0.ok && ck1.ok && ck2.ok && ck3.ok) = true := by heavy_decide
public theorem first_ok : goes mp [102, 1360] 95 102 [.rax, .rsi, .rdi, .r10, .rcx] [(.rsi, .load 1 8 8), (.r10, .load 1 0 8), (.rdi, .load 2 8 8), (.rcx, .load 2 16 8)] []
    [(zeroB (.load 2 8 8), true)] = true := by heavy_decide
public theorem mid_ok : (goes cp [270] 269 270 [.rcx] [(.rcx, .reg .rax)] [] [] && goes cp [285] 284 285 [.rcx] [(.rcx, .un .trunc .W32 (.reg .rax))] [] [] &&
    goes cp [296] 278 296 [.rcx] [(.rcx, .ite (.cmp .ult .W64 (.reg .rax) (.reg .rcx)) (.reg .rax) (.reg .rcx))] [] [] &&
    goes cp [296] 293 296 [.rcx] [(.rcx, .ite (.cmp .ult .W64 (.reg .rax) (.reg .rcx)) (.reg .rax) (.reg .rcx))] [] [] &&
    goes cp [304] 303 304 [.rdi] [(.rdi, .reg .rax)] [] [] && goes cp [319] 318 319 [.rdi] [(.rdi, .un .trunc .W32 (.reg .rax))] [] []) = true := by heavy_decide
public theorem fin_ok : (finOk 312 && finOk 327) = true := by heavy_decide


public section

/-! ## Values of symbolic words that are numbers -/

section
variable [Kraken.Labels] {env : Env} {s t : Sym} {a b : Nat}

theorem ev_add (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) : (Sym.bin .add .W64 s t).eval env = BitVec.ofNat 64 (a + b) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, ht, BitVec.ofNat_add]

theorem ev_mul (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) : (Sym.bin .mul .W64 s t).eval env = BitVec.ofNat 64 (a * b) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, ht, BitVec.ofNat_mul]

theorem ev_sub (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) (h : b ≤ a) : (Sym.bin .sub .W64 s t).eval env = BitVec.ofNat 64 (a - b) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, ht]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem ev_lit (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

theorem ev_not (c : SBool) : (SBool.not c).eval env = !c.eval env := by simp only [SBool.eval]

theorem ev_ite (c : SBool) : (Sym.ite c s t).eval env = if c.eval env then s.eval env else t.eval env := by simp only [Sym.eval]

theorem ev_shl (hs : s.eval env = BitVec.ofNat 64 a) {j : Nat} (hj : j < 64) : (Sym.bin .shl .W64 s (.lit j)).eval env = BitVec.ofNat 64 (a * 2 ^ j) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs, shiftCount_lit .W64 j hj]
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofNat]

theorem ev_zero (hs : s.eval env = BitVec.ofNat 64 a) (h0 : 0 < a) (h : a < 2 ^ 64) : (zeroB s).eval env = false := by
  rw [zeroB, eval_test, hs]
  refine decide_eq_false fun he ↦ ?_
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact absurd this (by show ¬ a = 0; omega)

/-- The quotient rounded up. -/
theorem ev_ceil {q r : Nat} (hq : env.regs .rax = BitVec.ofNat 64 q) (hr : env.regs .rdx = BitVec.ofNat 64 r) (hr' : r < 2 ^ 64) :
    ceilS.eval env = BitVec.ofNat 64 (if r = 0 then q else q + 1) := by
  have e1 : (Sym.reg .rax).eval env = BitVec.ofNat 64 q := hq
  have e2 : (Sym.reg .rdx).eval env = BitVec.ofNat 64 r := hr
  have e3 := eval_ult e2 (ev_lit (env := env) 1) hr' (by decide)
  have e4 : (Sym.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)).eval env = BitVec.ofNat 64 (q + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at e1 ⊢
    rw [e1, BitVec.ofNat_add, BitVec.sub_eq_add_neg]
    rfl
  have e5 : (Sym.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)).eval env = BitVec.ofNat 64 (if r = 0 then 1 else 0) := by
    rw [ev_ite, e3]
    by_cases h : r = 0
    · simp [h]; rfl
    · simp [h, show ¬ r < 1 by omega]; rfl
  rw [ceilS, ev_sub e4 e5 (by split <;> omega)]
  congr 1
  split <;> omega

theorem ev_min (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (Sym.ite (.cmp .ult .W64 s t) s t).eval env = BitVec.ofNat 64 (min a b) := by
  rw [ev_ite, eval_ult hs ht ha hb]
  by_cases h : a < b
  · simp only [h, decide_true, ite_true, hs]; congr 1; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, ht]; congr 1; omega

theorem ev_min' (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (Sym.ite (.not (.cmp .ult .W64 s t)) t s).eval env = BitVec.ofNat 64 (min b a) := by
  rw [ev_ite, ev_not, eval_ult hs ht ha hb]
  by_cases h : a < b
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hs]; congr 1; omega
  · simp only [h, decide_false, Bool.not_false, ite_true, ht]; congr 1; omega

end

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {h : Hd}

/-- A word that the code only reads, in a stretch's environment. -/
theorem rd_load {p : Ph} {bs : List (BitVec 64 × Nat)} {d : MachineData} (hwf : (p.env bs d).WFRo) {r n o : Nat} {a v : BitVec 64} (hb : bs[r]? = some (a, n)) (oA : Obj x a n)
    (hR : ∀ q, x.R q → d.dmem.get? q = x.m0.dmem.get? q) (hv : WAt x.m0.dmem a o v) (hle : o + 8 ≤ n) : (Sym.load r o 8).eval (p.env bs d) = v := by
  have hv' : WAt d.dmem (off a 0) o v := WAt.off.2 (by rw [Nat.zero_add]; exact hv.of_agree fun t ht ↦ hR _ (oA.2.2 _ (by omega)))
  have := at_of_wAt hwf hb hv' (by omega)
  rwa [Nat.zero_add] at this

/-- The head's regions. -/
abbrev bsW (x : Cx) (h : Hd) : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), (h.vw, 96), (h.fcl, 48), (h.wA, 8), (h.bA, 8)]

omit [Host] in
theorem wp_rgs (H : HdMem x h) (hf : x.fsz = 2080) (so : Nat) : Rgs x (wp so) (bsW x h) := by
  refine ⟨by rw [hf]; rfl, by simp [wp], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
  all_goals have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
  · interval_cases i <;> cases hb
    exacts [H.oV, H.oF, H.oW, H.oB]
  all_goals exact absurd (show i ∈ [1, 2, 3, 4] by simp; omega) hro

/-- The start of a segment of the head. -/
theorem wp_start (H : HdMem x h) {i : Nat} (A : AtF x k i st) (hsi : reg st.data .rsi = h.vw) (h10 : reg st.data .r10 = h.fcl)
    (hR : ∀ q, x.R q → st.data.dmem.get? q = x.m0.dmem.get? q) (so : Nat) : PSt (wp so) (bsW x h) k i st.data [] (fun _ ↦ 0) [] st := by
  have hr := wp_rgs H A.fsz so
  have hwf := hr.wf A.good A.kept
  refine hr.start A.good A.kept A.pc ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
  · simp only [wp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.rsp.trans (rsp_ptr x), hsi.trans (BitVec.add_zero _).symm, h10.trans (BitVec.add_zero _).symm⟩
  · simp only [wp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(rd_load hwf (r := 2) (n := 48) rfl H.oF hR H.f0 (by decide)).trans (BitVec.add_zero _).symm,
      (rd_load hwf (r := 2) (n := 48) rfl H.oF hR H.f8 (by decide)).trans (BitVec.add_zero _).symm⟩

omit [Host] in
theorem ceil_lt {t c n : Nat} (h0 : 0 < c) (h : t * c < n) : t < if n % c = 0 then n / c else n / c + 1 := by
  have h1 : t ≤ n / c := (Nat.le_div_iff_mul_le h0).2 (by omega)
  split
  · rename_i hz
    have := Nat.div_add_mod n c
    rw [hz, Nat.add_zero, Nat.mul_comm] at this
    rw [← this] at h
    exact Nat.lt_of_mul_lt_mul_right h
  · omega

/-- **One chunk**: the frame's word is its address, and the register of the quarter's length now has the chunk's. -/
theorem chunk_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (H : HdMem x h) {q : Ck} (hq : q.ok = true) (A : AtF x k q.i st) {t CW Q : Nat} {base : BitVec 64}
    (hc : reg st.data q.c = BitVec.ofNat 64 CW) (hn : reg st.data q.n = BitVec.ofNat 64 Q) (h14 : reg st.data .r14 = BitVec.ofNat 64 t) (hsi : reg st.data .rsi = h.vw)
    (h10 : reg st.data .r10 = h.fcl) (hb : WAt x.m0.dmem h.vw q.vo base) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (h0 : 0 < CW) (ht : t * CW < Q) (hCW : CW < 2 ^ 64)
    (hQ : 192 * Q < 2 ^ 64) {vv : Reg64 → BitVec 64}
    (hex : ∀ d, ((wp q.so).env (bsW x h) d).WFRo → (∀ a, x.R a → d.dmem.get? a = x.m0.dmem.get? a) → ∀ e ∈ q.ex, e.2.eval ((wp q.so).env (bsW x h) d) = vv e.1)
    (hz : ∀ d, ((wp q.so).env (bsW x h) d).WFRo → (∀ a, x.R a → d.dmem.get? a = x.m0.dmem.get? a) → (zeroB q.z).eval ((wp q.so).env (bsW x h) d) = false) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + q.next)) ([.rax, .rdx] ++ q.ch) [(8 + q.so, 16 + q.so)] (fun _ ↦ False) st st' → FW x st'.data q.so (off base (192 * (CW * t))) →
      reg st'.data q.n = BitVec.ofNat 64 (min CW (Q - CW * t)) → (∀ e ∈ q.ex, reg st'.data e.1 = vv e.1) → Eventually tr R st') : Eventually tr R st := by
  unfold Ck.ok at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.not_eq_true', Bool.and_true] at hq
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, ⟨g4, g5⟩, g6, g7⟩, g8⟩, g9⟩, g10⟩ := hq
  have t64 : t < 2 ^ 64 := by have := Nat.le_mul_of_pos_right t h0; omega
  refine quot_step hlift hpl g1 A hn hc (by omega) hCW h0 fun s1 e he d1 ha hd ↦ ?_
  have A1 := A.next d1 (by simp)
  have ne : ∀ {r : Reg64}, (Reg64.rax == r) = false → (Reg64.rdx == r) = false → s1.data.regs.get64 r = st.data.regs.get64 r := fun {r} ha hb ↦ d1.regs _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h ↦ (by rw [h] at ha; cases ha), fun h ↦ (by rw [h] at hb; cases hb)⟩)
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read A.good (by simp) (fun _ h ↦ h.elim) ha).trans (hR a ha)
  have s0 := wp_start H A1 ((ne rfl rfl).trans hsi) ((ne rfl rfl).trans h10) R1 q.so
  have hr := wp_rgs H A.fsz q.so
  have hwf := hr.wf A.good A1.kept
  have hg : chunkOk e q.next q.c q.n q.vo q.so q.z q.ex q.ch = true := by rcases he with rfl | rfl <;> assumption
  let env := (wp q.so).env (bsW x h) s1.data
  have ec : (Sym.reg q.c).eval env = BitVec.ofNat 64 CW := (ne g4 g6).trans hc
  have en : (Sym.reg q.n).eval env = BitVec.ofNat 64 Q := (ne g5 g7).trans hn
  have e14 : (Sym.reg .r14).eval env = BitVec.ofNat 64 t := (ne rfl rfl).trans h14
  have mlt : Q % CW < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt _ h0) hCW
  have eu : (SBool.cmp .ult .W64 (.reg .r14) ceilS).eval env = true := by
    rw [eval_ult e14 (ev_ceil ha hd mlt) t64 (by
      have := Nat.div_le_self Q CW
      split <;> omega)]
    exact decide_eq_true (ceil_lt h0 ht)
  have ep : (prodS q.c).eval env = BitVec.ofNat 64 (CW * t) := ev_mul ec e14
  have hct : CW * t < Q := by rw [Nat.mul_comm]; exact ht
  refine PSt.to (L := [(8 + q.so, 16 + q.so)]) (W := fun _ ↦ False) hlift hpl hr A.good s0 hg ?_ (by simp [wp]) (by simp [wp]) fun s2 d2 r2 m2 ↦ ?_
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [hz _ hwf R1]; exact Bool.false_ne_true
    · rw [show SBool.eval _ _ = _ from eu]; exact Bool.false_ne_true.symm
    · rw [ev_not, show SBool.eval _ _ = _ from eu]; exact Bool.false_ne_true
  · refine cont s2 ((d1.mono (ch' := [.rax, .rdx]) (L' := [(8 + q.so, 16 + q.so)]) (W' := fun _ ↦ False) (fun _ h ↦ h) (by simp) fun _ h ↦ h).trans d2 fun _ h ↦ h.elim id id) ?_ ?_
      fun e he ↦ (r2 e (List.mem_cons_of_mem _ he)).trans (hex _ hwf R1 e he)
    · have := m2 (.mem 0 (8 + q.so), baseS q.vo q.c) (by simp)
      rw [at_rdF hr (hr.wf A.good (A1.next d2 (fun hn ↦ by
        have : q.ch.any (· == .rsp) = true := List.any_eq_true.2 ⟨_, hn, rfl⟩
        rw [this] at g8; cases g8)).kept) (by simp [frOk, A.fsz]; omega)] at this
      refine (show rdF x s2.data (.mem 0 (8 + q.so)) = _ from this).trans ?_
      have e1 := ev_shl (j := 6) (ev_add ep (ev_mul ep (ev_lit 2))) (by decide)
      have e2 : (Sym.load 1 q.vo 8).eval env = base := rd_load hwf (r := 1) (n := 96) rfl H.oV R1 hb g10
      show (Sym.bin .add .W64 _ _).eval env = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at e1 e2 ⊢
      rw [e1, e2]
      unfold off
      congr 2
      omega
    · refine (r2 (q.n, lenS q.c q.n) (by simp)).trans ?_
      exact ev_min' (ev_sub en ep (by omega)) ec (by omega) hCW

end

end ProverAsm.Bus.X64.Table.Fold
