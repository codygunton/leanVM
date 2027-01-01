module

public import ProverAsm.Bus.X64.Table.Jobs.ExpCall
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: one block

`block_step` is the code from the blocks' loop's head to its next turn: both calls of `entries`, the message, and the accumulators.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (EntG offs)
open ProverX64V3Clmul.Bus

@[expose] public section

/-! ## The checks -/

def blkL : List (Nat × Nat) := [(0, 32), (96, 160), (224, 704), (784, 928), (992, 1888)]
def blkCh : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- `n`'s word. -/
def xb : Ph where
  sizes := [1920, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 32)]
  aliases := [(.load 0 776 8, 1, 0)]
  lim := [(0, 792, 800), (0, 992, 1000), (0, 1024, 1032), (0, 1184, 1192)]

def xb2 : Ph := { cx with lim := [(0, 784, 792)] }

def kS : Sym := .bin .add .W64 (.load 0 736 8) (.bin .shl .W64 (.bin .mul .W64 (.reg .rbx) (.reg .r9)) (.lit 6))
def wS : Sym := .bin .shl .W64 (.bin .mul .W64 (.reg .rbx) (.reg .r8)) (.lit 6)
def oS (o : Nat) : Sym := .bin .add .W64 (.load 0 o 8) (.bin .add .W64 wS (.bin .mul .W64 wS (.lit 2)))
def subN : Sym := .bin .sub .W64 (.reg .r9) (.load 1 0 8)

def blkA : Bool := goesX Closure6Closure0Closure1.code xb [] [] [] [355, 1373] 329 355 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r10, .r14, .r15]
  [(.rbx, kS), (.rcx, oS 64), (.rdx, .load 1 0 8), (.rsi, kS), (.rdi, .load 0 208 8), (.r14, oS 56), (.r15, .bin .add .W64 kS (.bin .shl .W64 (.load 1 0 8) (.lit 6)))]
  [(.mem 0 1024, subN), (.mem 0 992, oS 64), (.mem 0 1184, .load 1 0 8), (.mem 0 792, .reg .rbx)] [] [] [(.cmp .ult .W64 (.reg .r9) (.load 1 0 8), true)]
def blkB : Bool := goesX Closure6Closure0Closure1.code xb2 [] [] [] [362] 356 362 [.rcx, .rdx, .rsi, .rdi, .r8]
  [(.rcx, .reg .r14), (.rdx, .load 0 1024 8), (.rsi, .reg .r15), (.rdi, .load 0 208 8), (.r8, .load 0 88 8)] [(.mem 0 784, .reg .r14)] [] [] []
def rS8 : Sym := .bin .shl .W64 (.bin .add .W64 (.load 0 792 8) (.load 0 80 8)) (.lit 3)
/-- The sums' registers keep their lanes. -/
def kV : List (Loc × Sym) := vS.flatMap fun r ↦ (List.range 4).map fun j ↦ (.vr r j, .vreg r j)
def locK : Loc → Bool
  | .vr r j => vS.any (fun q ↦ decide (q = r)) && decide (j < 4)
  | .mem _ _ => true
def blkC : Bool := goesX Closure6Closure0Closure1.code cx [] vS vS [649, 1367] 641 649 [.rax, .rbx, .rdi] [(.rbx, .load 0 792 8), (.rdi, rS8)] kV [] [] [(.not (.cmp .ult .W64 (.bin .add .W64 rS8 (.lit 7)) (.load 0 192 8)), true)]
def incB : Sym := .bin .add .W64 (.reg .rbx) (.lit 1)
def blkD (j : Nat) (b : Bool) : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [329, 1241] 1234 j [.rax, .rbx, .r9, .r12, .r13]
  [(.rbx, incB), (.r9, .load 0 760 8), (.r12, .bin .add .W64 (.load 0 744 8) (.reg .r12)), (.r13, .bin .add .W64 (.load 0 744 8) (.reg .r13))] [] [] [] [(.cmp .ult .W64 incB (.load 0 768 8), b)]

/-! ## A task's blocks -/

/-- A task's blocks: the closure's words and `entries`'s (`y`), the scratch, the outputs' first vectors, the worker's slot, `eqr`; the numbers; the scratch's words by half, block, column. -/
structure Bc where
  y : EntG
  used : List Nat
  nA : BitVec 64
  p : BitVec 64
  lo : BitVec 64
  hi : BitVec 64
  sl : BitVec 64
  eqP : BitVec 64
  nb : Nat
  t16 : Nat
  el : Nat
  ks : Nat → Nat → Nat → Nat → BitVec 64
  fq : Nat → F192

namespace Bc

def w (q : Bc) : Nat := q.y.s.width
def n (q : Bc) : Nat := q.y.n

/-- `entries`'s data for half `j` of block `b`. -/
def ent (q : Bc) (j b : Nat) : EntG :=
  { q.y with vals := off q.p (64 * (2 * q.n * b + q.n * j)), out := off (if j = 0 then q.lo else q.hi) (192 * (q.w * b)), kw := q.ks j b }

/-- The message's. -/
def msg (q : Bc) (b : Nat) : Bk :=
  { form := q.y.form, gP := q.y.groupsP, lo := (q.ent 0 b).out, hi := (q.ent 1 b).out, kL := (q.ent 0 b).vals, kH := (q.ent 1 b).vals, m := q.y.s.groups.length, n := q.n, col := fun g ↦ (q.y.group g).1,
    fa := (q.ent 0 b).entF, fb := (q.ent 1 b).entF, ka := q.ks 0 b, kb := q.ks 1 b }

/-- `eqr` at the block's rows. -/
def eq (q : Bc) (b : Nat) (l : Nat) : F192 := q.fq (8 * (q.t16 + b) + l)

/-- The block's three products. -/
def u1 (q : Bc) (b l : Nat) : F192Unreduced := mulUnreduced (((q.msg b).fa 0 l).add (accU (tP (q.msg b)) (q.msg b).m l).reduce) (q.eq b l)
def u2 (q : Bc) (b l : Nat) : F192Unreduced := mulUnreduced (((q.msg b).fb 0 l).add (accU (tR (q.msg b)) (q.msg b).m l).reduce) (q.eq b l)
def u3 (q : Bc) (b l : Nat) : F192Unreduced := mulUnreduced (accU (tS (q.msg b)) (q.msg b).m l).reduce (q.eq b l)

end Bc

/-- What the blocks find. -/
structure BcMem [Kraken.Labels] (x : Cx) (q : Bc) : Prop where
  E : EntSt x q.y q.used
  oN : Obj x q.nA 8
  n0 : WAt x.m0.dmem q.nA 0 (BitVec.ofNat 64 q.n)
  oP : WObj x q.p (2048 * q.n)
  aP : q.p.toNat % 32 = 0
  oL : WObj x q.lo (192 * (q.w * q.nb))
  oH : WObj x q.hi (192 * (q.w * q.nb))
  aL : q.lo.toNat % 32 = 0
  aH : q.hi.toNat % 32 = 0
  oS : WObj x q.sl 1184
  aS : q.sl.toNat % 32 = 0
  lh : Apart q.lo (192 * (q.w * q.nb)) q.hi (192 * (q.w * q.nb))
  lp : Apart q.lo (192 * (q.w * q.nb)) q.p (2048 * q.n)
  hp : Apart q.hi (192 * (q.w * q.nb)) q.p (2048 * q.n)
  ls : Apart q.lo (192 * (q.w * q.nb)) q.sl 1184
  hs : Apart q.hi (192 * (q.w * q.nb)) q.sl 1184
  ps : Apart q.p (2048 * q.n) q.sl 1184
  nb16 : q.nb ≤ 16
  eqO : ∀ b < q.nb, Obj x (off q.eqP (192 * (q.t16 + b))) 192
  eqW : ∀ b < q.nb, ∀ i < 24, WAt x.m0.dmem (off q.eqP (192 * (q.t16 + b))) (8 * i) (limb (q.eq b (i / 3)) (i % 3))
  elB : 8 * (q.t16 + q.nb) ≤ q.el
  elLt : q.el < 2 ^ 64
  tb : TblAt tblX x
  grpU : ∀ g < q.y.s.groups.length, (q.y.group g).1 ∈ q.used
  stk : 1928 ≤ x.S

/-- **The frame's words during the blocks.** -/
structure BcFr (x : Cx) (q : Bc) (d : MachineData) : Prop where
  f744 : FV x d 744 q.nA
  f56 : FV x d 56 (BitVec.ofNat 64 q.w)
  f728 : FV x d 728 (BitVec.ofNat 64 (2 * q.n))
  f712 : FV x d 712 (BitVec.ofNat 64 (192 * q.w))
  f736 : FV x d 736 (BitVec.ofNat 64 q.nb)
  f176 : FV x d 176 q.y.ent
  f720 : FV x d 720 q.eqP
  f160 : FV x d 160 (BitVec.ofNat 64 q.el)
  f704 : FV x d 704 q.p
  f32 : FV x d 32 q.lo
  f24 : FV x d 24 q.hi
  f40 : FV x d 40 q.sl
  f48 : FV x d 48 (BitVec.ofNat 64 q.t16)
  f168 : FV x d 168 q.y.form

/-- The scratch holds the used columns' rows. -/
def Bc.Scr (q : Bc) (d : DataMem) : Prop := ∀ j < 2, ∀ b < q.nb, ∀ c ∈ q.used, c < q.n → ValW d (off q.p (64 * (2 * q.n * b + q.n * j) + 64 * c)) (q.ks j b c)

/-- What block `b` writes. -/
def Bc.W (q : Bc) (x : Cx) (b : Nat) (a : BitVec 64) : Prop := InRange (q.ent 0 b).out (192 * q.w) a ∨ InRange (q.ent 1 b).out (192 * q.w) a ∨ InRange (off q.sl 32) 1152 a ∨ Low x a

/-- At the loop's head, block `b` next; after the last one at the loop's end. -/
structure BlSt [Host] (x : Cx) (k : Nat) (q : Bc) (b : Nat) (st : MachineState) : Prop where
  at' : AtX x k (if b = q.nb then 1241 else 329) st
  df : st.data.df = false
  rbx : reg st.data .rbx = BitVec.ofNat 64 b
  r8 : reg st.data .r8 = BitVec.ofNat 64 q.w
  r9 : reg st.data .r9 = BitVec.ofNat 64 (2 * q.n)
  r12 : reg st.data .r12 = off q.hi (192 * (q.w * b) + 544)
  r13 : reg st.data .r13 = off q.lo (192 * (q.w * b) + 544)
  fr : BcFr x q st.data

end

public section

theorem blk_ok : (blkA && blkB && blkC && blkD 329 false && blkD 1241 true) = true := by decide +kernel

/-- Parts of apart objects are apart. -/
theorem apart_sub {x : Cx} {a b : BitVec 64} {n o m n' o' m' : Nat} (ha : WObj x a n) (hb : WObj x b n') (h : Apart a n b n') (h1 : 0 < m) (h2 : 0 < m') (h3 : o + m ≤ n) (h4 : o' + m' ≤ n') : Apart (off a o) m (off b o') m' := by
  have e1 : (off a o).toNat = a.toNat + o := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off ha.1 (by omega)
  have e2 : (off b o').toNat = b.toNat + o' := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off hb.1 (by omega)
  unfold Apart at h ⊢
  rw [e1, e2]
  omega

/-- Values at a place that a stretch does not write. -/
theorem Did.valW {x : Cx} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {st st' : MachineState} (d : Did x pc ch L W st st') (h : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) {a : BitVec 64} {v : Nat → BitVec 64}
    (o : WObj x a 64) (hW : ∀ q, InRange a 64 q → ¬ W q) (hv : ValW st.data.dmem a v) : ValW st'.data.dmem a v := hv.agree fun i hi ↦ d.own h hL (o.2.2 i hi) (hW _ (inRange_ofNat hi (by decide)))

theorem Did.vecW {x : Cx} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {st st' : MachineState} (d : Did x pc ch L W st st') (h : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) {a : BitVec 64} {f : Nat → F192}
    (o : WObj x a 192) (hW : ∀ q, InRange a 192 q → ¬ W q) (hv : VecW st.data.dmem a f) : VecW st'.data.dmem a f := hv.of_agree fun i hi ↦ d.own h hL (o.2.2 i hi) (hW _ (inRange_ofNat hi (by decide)))

theorem Did.prodW {x : Cx} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {st st' : MachineState} (d : Did x pc ch L W st st') (h : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) {a : BitVec 64} {f : Nat → F192Unreduced}
    (o : WObj x a 384) (hW : ∀ q, InRange a 384 q → ¬ W q) (hv : ProdW st.data.dmem a f) : ProdW st'.data.dmem a f := Fold.ProdW.agree hv fun i hi ↦ d.own h hL (o.2.2 i hi) (hW _ (inRange_ofNat hi (by decide)))

theorem blk_le {w b nb : Nat} (h : b < nb) : 192 * (w * b) + 192 * w ≤ 192 * (w * nb) := by
  have : w * (b + 1) ≤ w * nb := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add] at this
  omega

variable [Host] {x : Cx} {k ke : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {q : Bc}

omit [Host] in
theorem BcFr.didL {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {st' : MachineState} (F : BcFr x q st.data) (d : Did x pc ch L W st st') (h : Good x) (hz : x.fsz = 1912) (hW : ∀ a, W a → x.O a ∨ Low x a)
    (hL : ([744, 56, 728, 712, 736, 176, 720, 160, 704, 32, 24, 40, 48, 168].all fun o ↦ offL L (32 + o) && decide (o ≤ 1880)) = true) : BcFr x q st'.data := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true (offL _ _ && _)] at hL
  have c : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL L (32 + o) && decide (o ≤ 1880)) = true → FV x st'.data o v := fun f h' ↦ f.didL d h hz hW h'
  exact ⟨c F.f744 hL.1, c F.f56 hL.2.1, c F.f728 hL.2.2.1, c F.f712 hL.2.2.2.1, c F.f736 hL.2.2.2.2.1, c F.f176 hL.2.2.2.2.2.1, c F.f720 hL.2.2.2.2.2.2.1, c F.f160 hL.2.2.2.2.2.2.2.1, c F.f704 hL.2.2.2.2.2.2.2.2.1,
    c F.f32 hL.2.2.2.2.2.2.2.2.2.1, c F.f24 hL.2.2.2.2.2.2.2.2.2.2.1, c F.f40 hL.2.2.2.2.2.2.2.2.2.2.2.1, c F.f48 hL.2.2.2.2.2.2.2.2.2.2.2.2.1, c F.f168 hL.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 1600000 in
/-- **One block.** -/
theorem block_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (hpe : Placed ExpandClosure2.code ke) (M : BcMem x q) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a)
    {b : Nat} (hb : b < q.nb) (B : BlSt x k q b st) (K : q.Scr st.data.dmem) {a1 a2 a3 : Nat → F192Unreduced} (c1 : ProdW st.data.dmem (off q.sl 32) a1) (c2 : ProdW st.data.dmem (off q.sl 416) a2) (c3 : ProdW st.data.dmem (off q.sl 800) a3)
    {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if b + 1 = q.nb then 1241 else 329)) blkCh blkL (q.W x b) st st' → BlSt x k q (b + 1) st' → (∀ j < 2, ∀ c < q.w, VecW st'.data.dmem (off (q.ent j b).out (192 * c)) ((q.ent j b).entF c)) →
      ProdW st'.data.dmem (off q.sl 32) (fun l ↦ (a1 l).xor (q.u1 b l)) → ProdW st'.data.dmem (off q.sl 416) (fun l ↦ (a2 l).xor (q.u2 b l)) → ProdW st'.data.dmem (off q.sl 800) (fun l ↦ (a3 l).xor (q.u3 b l)) → Eventually tr R st') : Eventually tr R st := by
  have A := B.at'
  rw [ite_eq_right (by omega)] at A
  have hg := A.good
  have hz := A.fsz
  have ok := blk_ok
  have ck := calls_ok
  simp only [Bool.and_eq_true] at ok ck
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := ok
  have b16 : b < 16 := by have := M.nb16; omega
  have nl : q.n < 2 ^ 52 := M.E.nLt
  have bl := blk_le (w := q.w) hb
  have sL : ∀ j < 2, 64 * (2 * q.n * b + q.n * j) + 64 * q.n ≤ 2048 * q.n := fun j hj ↦ by
    have h1 : 2 * q.n * b ≤ 2 * q.n * 15 := Nat.mul_le_mul_left _ (by omega)
    have h2 : q.n * j ≤ q.n * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have np : 0 < q.n := by have := M.oP.2.1; omega
  have wp : 0 < q.w := by show 0 < 1 + 2 * _; omega
  have pn := M.oP.1
  have ln := M.oL.1
  have hn := M.oH.1
  unfold NoWrap at pn ln hn
  -- the block's objects
  have oK : ∀ j < 2, WObj x (q.ent j b).vals (64 * q.n) := fun j hj ↦ M.oP.part (by omega) (sL j hj)
  have aK : ∀ j < 2, (q.ent j b).vals.toNat % 32 = 0 := fun j hj ↦ by
    show (off q.p _).toNat % 32 = 0
    rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oP.1 (by have := sL j hj; omega)]
    have := M.aP; omega
  have oLo : WObj x (q.ent 0 b).out (192 * q.w) := M.oL.part (by omega) bl
  have oHi : WObj x (q.ent 1 b).out (192 * q.w) := M.oH.part (by omega) bl
  have aLo : (q.ent 0 b).out.toNat % 32 = 0 := by
    show (off q.lo _).toNat % 32 = 0
    rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oL.1 (by omega)]; have := M.aL; omega
  have aHi : (q.ent 1 b).out.toNat % 32 = 0 := by
    show (off q.hi _).toNat % 32 = 0
    rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oH.1 (by omega)]; have := M.aH; omega
  have apLH : Apart (q.ent 0 b).out (192 * q.w) (q.ent 1 b).out (192 * q.w) := apart_sub M.oL M.oH M.lh (by omega) (by omega) bl bl
  have apLK : ∀ j < 2, Apart (q.ent 0 b).out (192 * q.w) (q.ent j b).vals (64 * q.n) := fun j hj ↦ apart_sub M.oL M.oP M.lp (by omega) (by omega) bl (sL j hj)
  have apHK : ∀ j < 2, Apart (q.ent 1 b).out (192 * q.w) (q.ent j b).vals (64 * q.n) := fun j hj ↦ apart_sub M.oH M.oP M.hp (by omega) (by omega) bl (sL j hj)
  have ac : WObj x (off q.sl 32) 1152 := M.oS.part (by decide) (by decide)
  have apKK : Apart (q.ent 0 b).vals (64 * q.n) (q.ent 1 b).vals (64 * q.n) := by
    have e0 : (q.ent 0 b).vals.toNat = _ := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oP.1 (i := 64 * (2 * q.n * b + q.n * 0)) (by have := sL 0 (by decide); omega)
    have e1 : (q.ent 1 b).vals.toNat = _ := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oP.1 (i := 64 * (2 * q.n * b + q.n * 1)) (by have := sL 1 (by decide); omega)
    unfold Apart
    rw [e0, e1]
    omega
  -- a part of an object is off another object
  have na : ∀ {a c : BitVec 64} {n m : Nat}, WObj x a n → WObj x c m → Apart a n c m → ∀ u, InRange a n u → ¬ InRange c m u := fun h1 h2 h u h3 h4 ↦ apart_not h h3 h4 h2.1 h1.1
  have nlo : ∀ {a : BitVec 64} {n : Nat}, WObj x a n → ∀ u, InRange a n u → ¬ Low x u := fun h1 u h2 ↦ low_own hg (obj_in h1 h2)
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have hFL : ∀ a : BitVec 64, False → x.O a ∨ Low x a := fun _ h ↦ h.elim
  have W0 : ∀ a, InRange (q.ent 0 b).out (192 * q.w) a ∨ Low x a → x.O a ∨ Low x a := fun a h ↦ h.imp_left (obj_in oLo)
  have W1 : ∀ a, InRange (q.ent 1 b).out (192 * q.w) a ∨ Low x a → x.O a ∨ Low x a := fun a h ↦ h.imp_left (obj_in oHi)
  have W2 : ∀ a, InRange (off q.sl 32) 1152 a → x.O a := fun a h ↦ obj_in ac h
  have l32 : ∀ q' ∈ [(0, 32)], q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  -- to the first call
  let rest : List (BitVec 64 × Nat) := [(q.nA, 8)]
  have hr : Rgs x xb (fr x rest) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xb) (rest := rest) rfl (by simp only [rest, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact M.oN)
    exact A.rgs a b c
  have hwf := hr.wf hg A.kept
  let env := xb.env (fr x rest) st.data
  have F := B.fr
  have ev : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → o ≤ 1880 → (Sym.load 0 (32 + o) 8).eval env = v := fun h1 h2 ↦ fv_eval A hr h1 h2
  have s0 := A.start (p := xb) hr ⟨rfl, rfl, trivial⟩ rfl rfl rfl (by
    simp only [xb, List.mem_singleton, forall_eq]
    exact A.rsp.trans (rsp_x x)) (by
    simp only [xb, List.mem_singleton, forall_eq]
    exact (ev (o := 744) F.f744 (by decide)).trans (BitVec.add_zero _).symm)
  have en : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 q.n := rd_load hwf (r := 1) (n := 8) rfl M.oN hR M.n0 (by decide)
  have e9 : (Sym.reg .r9).eval env = BitVec.ofNat 64 (2 * q.n) := B.r9
  have eb : (Sym.reg .rbx).eval env = BitVec.ofNat 64 b := B.rbx
  have e8 : (Sym.reg .r8).eval env = BitVec.ofNat 64 q.w := B.r8
  have ekS : kS.eval env = (q.ent 0 b).vals := by
    refine (congrArg₂ (BinOp.apply .add .W64) (ev (o := 704) F.f704 (by decide)) (ev_shl (j := 6) (ev_mul eb e9) (by decide))).trans ?_
    simp only [BinOp.apply, low_W64, ext_W64]
    show off q.p _ = off q.p _
    exact congrArg (off q.p) (by rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm b]; omega)
  have ewS : wS.eval env = BitVec.ofNat 64 (64 * (q.w * b)) := (ev_shl (j := 6) (ev_mul eb e8) (by decide)).trans (congrArg (BitVec.ofNat 64) (by rw [Nat.mul_comm b]; omega))
  have eoS : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → o ≤ 1880 → (oS (32 + o)).eval env = off v (192 * (q.w * b)) := fun h1 h2 ↦ by
    refine (congrArg₂ (BinOp.apply .add .W64) (ev h1 h2) (ev_add ewS (ev_mul ewS (ev_lit 2)))).trans ?_
    simp only [BinOp.apply, low_W64, ext_W64]
    exact congrArg (off _) (by omega)
  refine PSt.toX (vc := []) (L := [(792, 800), (992, 1000), (1024, 1032), (1184, 1192)]) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) k1 ?_ (by simp [xb]) (by simp [xb]) fun s1 D1 r1 m1 _ _ ↦ ?_
  · intro q' hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [eval_ult e9 en (by omega) (by omega), decide_eq_false (by omega)]; decide
  have A1 := A.next D1 (by simp)
  have l1 : ∀ q' ∈ [(792, 800), (992, 1000), (1024, 1032), (1184, 1192)], q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D1.read hg l1 hF ha).trans (hR a ha)
  have F1 := F.didL D1 hg hz hFL (by decide)
  have g1152 : FV x s1.data 1152 (BitVec.ofNat 64 q.n) := fv_of A1 hr (by decide) ((m1 (.mem 0 1184, .load 1 0 8) (by simp)).trans en)
  have g992 : FV x s1.data 992 (BitVec.ofNat 64 q.n) := fv_of A1 hr (by decide) ((m1 (.mem 0 1024, subN) (by simp)).trans ((ev_sub e9 en (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))))
  have g960 : FV x s1.data 960 (q.ent 0 b).out := fv_of A1 hr (by decide) ((m1 (.mem 0 992, oS 64) (by simp)).trans (eoS (o := 32) F.f32 (by decide)))
  have g760 : FV x s1.data 760 (BitVec.ofNat 64 b) := fv_of A1 hr (by decide) ((m1 (.mem 0 792, .reg .rbx) (by simp)).trans eb)
  have bx1 : reg s1.data .rbx = (q.ent 0 b).vals := (r1 (.rbx, kS) (by simp)).trans ekS
  have h141 : reg s1.data .r14 = (q.ent 1 b).out := (r1 (.r14, oS 56) (by simp)).trans (eoS (o := 24) F.f24 (by decide))
  have h151 : reg s1.data .r15 = (q.ent 1 b).vals := by
    refine (r1 (.r15, .bin .add .W64 kS (.bin .shl .W64 (.load 1 0 8) (.lit 6))) (by simp)).trans ((congrArg₂ (BinOp.apply .add .W64) ekS (ev_shl (j := 6) en (by decide))).trans ?_)
    simp only [BinOp.apply, low_W64, ext_W64]
    show off (off q.p _) _ = off q.p _
    rw [offs]
    exact congrArg (off q.p) (by omega)
  have K1 : ∀ j < 2, ∀ c ∈ q.used, c < q.n → ValW s1.data.dmem (off (q.ent j b).vals (64 * c)) (q.ks j b c) := fun j hj c hc hcn ↦ by
    have := K j hj b hb c hc hcn
    rw [← offs] at this
    exact Did.valW D1 hg l1 ((oK j hj).part (by decide) (by omega)) (fun _ _ h ↦ h) this
  -- the first call
  have E' : ∀ j, EntSt x (q.ent j b) q.used := fun j ↦ { M.E with }
  have wl : q.w < 2 ^ 64 := by omega
  refine ent_call hlift hpl hpe ck.1 A1 M.stk R1 (D1.df.trans B.df) (E' 0) (oK 0 (by decide)) (aK 0 (by decide)) oLo aLo (apLK 0 (by decide)) (K1 0 (by decide)) wl ((r1 (.rdi, .load 0 208 8) (by simp)).trans (ev (o := 176) F.f176 (by decide)))
    ((r1 (.rsi, kS) (by simp)).trans ekS) ((r1 (.rdx, .load 1 0 8) (by simp)).trans en) ((r1 (.rcx, oS 64) (by simp)).trans (eoS (o := 32) F.f32 (by decide))) ((D1.regs .r8 (by simp)).trans B.r8) fun s2 D2 v2 ↦ ?_
  have A2 := A1.next D2 (by simp [callCh])
  have R2 : ∀ a, x.R a → s2.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (readL D2 hg l32 W0 ha).trans (R1 a ha)
  have F2 := F1.didL D2 hg hz W0 (by decide)
  have K2 : ∀ j < 2, ∀ c ∈ q.used, c < q.n → ValW s2.data.dmem (off (q.ent j b).vals (64 * c)) (q.ks j b c) := fun j hj c hc hcn ↦ by
    have o := (oK j hj).part (o := 64 * c) (m := 64) (by decide) (by omega)
    exact Did.valW D2 hg l32 o (fun u hu h ↦ h.elim (na (oK j hj) oLo (apart_symm (apLK j hj)) u (in_sub (oK j hj).1 (by decide) (by omega) hu)) (nlo o u hu)) (K1 j hj c hc hcn)
  -- to the second call
  have hr2 : Rgs x xb2 (fr x []) := A2.rgs (by decide) (fun r a n h ↦ by cases h) fun r h ↦ by cases h
  have t0 := A2.start (p := xb2) hr2 ⟨rfl, trivial⟩ rfl rfl rfl (by
    simp only [xb2, cx, List.mem_singleton, forall_eq]
    exact A2.rsp.trans (rsp_x x)) (fun _ hm ↦ by cases hm)
  have ev2 : ∀ {o : Nat} {v : BitVec 64}, FV x s2.data o v → o ≤ 1880 → (Sym.load 0 (32 + o) 8).eval (xb2.env (fr x []) s2.data) = v := fun h1 h2 ↦ fv_eval A2 hr2 h1 h2
  refine PSt.toX (vc := []) (L := [(784, 792)]) (W := fun _ ↦ False) hlift hpl hr2 hg t0 (by simp) k2 (by simp) (by simp [xb2]) (by simp [xb2]) fun s3 D3 r3 m3 _ _ ↦ ?_
  have A3 := A2.next D3 (by simp)
  have l3 : ∀ q' ∈ [(784, 792)], q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have R3 : ∀ a, x.R a → s3.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D3.read hg l3 hF ha).trans (R2 a ha)
  have F3 := F2.didL D3 hg hz hFL (by decide)
  have cs : ∀ {r}, r ∉ callCh → s2.data.regs.get64 r = s1.data.regs.get64 r := fun h ↦ D2.regs _ h
  have h142 : reg s2.data .r14 = (q.ent 1 b).out := (cs (by simp [callCh])).trans h141
  have g752 : FV x s3.data 752 (q.ent 1 b).out := fv_of A3 hr2 (by decide) ((m3 (.mem 0 784, .reg .r14) (by simp)).trans h142)
  have K3 : ∀ j < 2, ∀ c ∈ q.used, c < q.n → ValW s3.data.dmem (off (q.ent j b).vals (64 * c)) (q.ks j b c) := fun j hj c hc hcn ↦
    Did.valW D3 hg l3 ((oK j hj).part (by decide) (by omega)) (fun _ _ h ↦ h) (K2 j hj c hc hcn)
  -- the second call
  refine ent_call hlift hpl hpe ck.2 A3 M.stk R3 (D3.df.trans (D2.df.trans (D1.df.trans B.df))) (E' 1) (oK 1 (by decide)) (aK 1 (by decide)) oHi aHi (apHK 1 (by decide)) (K3 1 (by decide)) wl ((r3 (.rdi, .load 0 208 8) (by simp)).trans (ev2 (o := 176) F2.f176 (by decide)))
    ((r3 (.rsi, .reg .r15) (by simp)).trans ((cs (by simp [callCh])).trans h151)) ((r3 (.rdx, .load 0 1024 8) (by simp)).trans (ev2 (o := 992) (g992.didL D2 hg hz W0 (by decide)) (by decide))) ((r3 (.rcx, .reg .r14) (by simp)).trans h142)
    ((r3 (.r8, .load 0 88 8) (by simp)).trans (ev2 (o := 56) F2.f56 (by decide))) fun s4 D4 v4 ↦ ?_
  have A4 := A3.next D4 (by simp [callCh])
  have R4 : ∀ a, x.R a → s4.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (readL D4 hg l32 W1 ha).trans (R3 a ha)
  have F4 := F3.didL D4 hg hz W1 (by decide)
  have K4 : ∀ j < 2, ∀ c ∈ q.used, c < q.n → ValW s4.data.dmem (off (q.ent j b).vals (64 * c)) (q.ks j b c) := fun j hj c hc hcn ↦ by
    have o := (oK j hj).part (o := 64 * c) (m := 64) (by decide) (by omega)
    exact Did.valW D4 hg l32 o (fun u hu h ↦ h.elim (na (oK j hj) oHi (apart_symm (apHK j hj)) u (in_sub (oK j hj).1 (by decide) (by omega) hu)) (nlo o u hu)) (K3 j hj c hc hcn)
  have v4' : ∀ c < q.w, VecW s4.data.dmem (off (q.ent 0 b).out (192 * c)) ((q.ent 0 b).entF c) := fun c hc ↦ by
    have o := oLo.part (o := 192 * c) (m := 192) (by decide) (by omega)
    exact Did.vecW D4 hg l32 o (fun u hu h ↦ h.elim (na oLo oHi apLH u (in_sub oLo.1 (by decide) (by omega) hu)) (nlo o u hu)) (Did.vecW D3 hg l3 o (fun _ _ h ↦ h) (v2 c hc))
  have c34 : ∀ {r}, r ∉ callCh → r ∉ [Reg64.rcx, .rdx, .rsi, .rdi, .r8] → s4.data.regs.get64 r = s1.data.regs.get64 r := fun h h' ↦ (D4.regs _ h).trans ((D3.regs _ h').trans (cs h))
  have c0 : ∀ {r}, r ∉ callCh → r ∉ [Reg64.rcx, .rdx, .rsi, .rdi, .r8] → r ∉ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r10, .r14, .r15] → s4.data.regs.get64 r = st.data.regs.get64 r := fun h h' h'' ↦ (c34 h h').trans (D1.regs _ h'')
  have h12 : reg s4.data .r12 = off (q.ent 1 b).out 544 := ((c0 (by simp [callCh]) (by simp) (by simp)).trans B.r12).trans (offs _ _ _).symm
  have h13 : reg s4.data .r13 = off (q.ent 0 b).out 544 := ((c0 (by simp [callCh]) (by simp) (by simp)).trans B.r13).trans (offs _ _ _).symm
  have bx4 : reg s4.data .rbx = (q.ent 0 b).vals := (c34 (by simp [callCh]) (by simp)).trans bx1
  have h154 : reg s4.data .r15 = (q.ent 1 b).vals := (c34 (by simp [callCh]) (by simp)).trans h151
  -- the message
  have BM : BkMem x (q.msg b) s4.data.dmem := by
    have gr := fun g hg ↦ M.E.grp g hg
    exact ⟨M.E.oF, M.E.f0, M.E.f8, fun g hg ↦ ⟨(gr g hg).1.1, (gr g hg).1.2, (gr g hg).2.1.1⟩, oLo, oHi, aLo, aHi, oK 0 (by decide), oK 1 (by decide), aK 0 (by decide), aK 1 (by decide), apLH, apKK, apLK 0 (by decide), apLK 1 (by decide), apHK 0 (by decide), apHK 1 (by decide),
      v4', v4, fun g hg ↦ K4 0 (by decide) _ (gr g hg).2.1.2 (gr g hg).2.1.1, fun g hg ↦ K4 1 (by decide) _ (gr g hg).2.1.2 (gr g hg).2.1.1, nl⟩
  have fv4 : ∀ {o : Nat} {v : BitVec 64}, FV x s1.data o v → (offL [(0, 32)] (32 + o) && decide (o ≤ 1880)) = true → (offL [(784, 792)] (32 + o) && decide (o ≤ 1880)) = true → FV x s4.data o v := fun h h1 h2 ↦
    ((h.didL D2 hg hz W0 h1).didL D3 hg hz hFL h2).didL D4 hg hz W1 h1
  have hm : 32 * (q.msg b).m < 2 ^ 64 := by
    show 32 * q.y.s.groups.length < _
    have : 192 * q.w = 192 * (1 + 2 * q.y.s.groups.length) := rfl
    omega
  refine zero_step hlift hpl A4 BM R4 F4.f168 F4.f56 (fv4 g1152 (by decide) (by decide)) (fv4 g992 (by decide) (by decide)) hm fun s5 G5 ↦ ?_
  refine grp_loopX hlift hpl A4 BM R4 h12 h13 bx4 h154 (fun s6 G6 ↦ ?_) (q.msg b).m 0 s5 (Nat.zero_add _) (by
    by_cases h0 : (q.msg b).m = 0
    · rw [ite_eq_left h0] at G5; rw [ite_eq_left h0.symm]; exact G5
    · rw [ite_eq_right h0] at G5; rw [ite_eq_right (fun h ↦ h0 h.symm)]; exact G5)
  have lS : ∀ q' ∈ sumL, q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have lM : ∀ q' ∈ msgL, q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have A6 : AtX x k 641 s6 := A4.next G6.D (by simp)
  have R6 : ∀ a, x.R a → s6.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (G6.D.read hg lS hF ha).trans (R4 a ha)
  have F6 := F4.didL G6.D hg hz hFL (by decide)
  have fv6 : ∀ {o : Nat} {v : BitVec 64}, FV x s4.data o v → (offL sumL (32 + o) && decide (o ≤ 1880)) = true → FV x s6.data o v := fun h h1 ↦ h.didL G6.D hg hz hFL h1
  -- the row of `eqr`
  obtain ⟨hr6, -⟩ := A6.ctl
  have u0 : PSt cx (fr x []) k 641 s6.data vS (fun _ ↦ 0) [] s6 := by
    refine hr6.start hg A6.kept A6.pc ⟨rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) G6.hi (fun _ hm ↦ by cases hm)
    simp only [cx, List.mem_singleton, forall_eq]
    exact A6.rsp.trans (rsp_x x)
  have ev6 : ∀ {o : Nat} {v : BitVec 64}, FV x s6.data o v → o ≤ 1880 → (Sym.load 0 (32 + o) 8).eval (cx.env (fr x []) s6.data) = v := fun h1 h2 ↦ fv_eval A6 hr6 h1 h2
  have e760 := ev6 (o := 760) (fv6 (fv4 g760 (by decide) (by decide)) (by decide)) (by decide)
  have elB := M.elB
  have elL := M.elLt
  have er : rS8.eval (cx.env (fr x []) s6.data) = BitVec.ofNat 64 (8 * (q.t16 + b)) := (ev_shl (j := 3) (ev_add e760 (ev6 (o := 48) F6.f48 (by decide))) (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr6 hg u0 (by simp) k3 ?_ (by simp [cx]) (by simp [cx]) fun s7 D7 r7 m7 h7 _ ↦ ?_
  · intro q' hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [ev_not, eval_ult (ev_add er (ev_lit 7)) (ev6 (o := 160) F6.f160 (by decide)) (by omega) elL, decide_eq_true (by omega)]; decide
  have A7 := A6.next D7 (by simp)
  have R7 : ∀ a, x.R a → s7.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D7.read hg (by simp) hF ha).trans (R6 a ha)
  have F7 := F6.didL D7 hg hz hFL (by decide)
  have mem7 : ∀ {a : BitVec 64}, x.O a → s7.data.dmem.get? a = s4.data.dmem.get? a := fun ha ↦ (D7.own hg (by simp) ha fun h ↦ h).trans (G6.D.own hg lS ha fun h ↦ h)
  have pS : ∀ {o : Nat}, o + 384 ≤ 1184 → 32 ≤ o → WObj x (off q.sl o) 384 := fun h _ ↦ M.oS.part (by decide) h
  have pc4 : ∀ {o : Nat} {u : Nat → F192Unreduced}, 32 ≤ o → o + 384 ≤ 1184 → ProdW st.data.dmem (off q.sl o) u → ProdW s7.data.dmem (off q.sl o) u := fun {o u} h0 h1 h ↦ by
    have o1 := pS h1 h0
    have sb : ∀ v, InRange (off q.sl o) 384 v → InRange q.sl 1184 v := fun v hv ↦ in_sub M.oS.1 (by decide) h1 hv
    have g1 := Did.prodW D1 hg l1 o1 (fun _ _ h ↦ h) h
    have g2 := Did.prodW D2 hg l32 o1 (fun v hv h ↦ h.elim (na M.oS M.oL (apart_symm M.ls) v (sb v hv) |> fun f h' ↦ f (in_sub M.oL.1 (by omega) bl h')) (nlo o1 v hv)) g1
    have g3 := Did.prodW D3 hg l3 o1 (fun _ _ h ↦ h) g2
    have g4 := Did.prodW D4 hg l32 o1 (fun v hv h ↦ h.elim (na M.oS M.oH (apart_symm M.hs) v (sb v hv) |> fun f h' ↦ f (in_sub M.oH.1 (by omega) bl h')) (nlo o1 v hv)) g3
    exact Fold.ProdW.agree g4 fun i hi ↦ mem7 (o1.2.2 i hi)
  have w0 : 192 * 0 + 192 ≤ 192 * q.w := by omega
  have o0 : ∀ a : BitVec 64, off a (192 * 0) = a := fun a ↦ BitVec.add_zero a
  have oL0 : WObj x (q.ent 0 b).out 192 := by have := oLo.part (by decide) w0; rwa [o0] at this
  have oH0 : WObj x (q.ent 1 b).out 192 := by have := oHi.part (by decide) w0; rwa [o0] at this
  have ap0 : Apart (q.ent 0 b).out 192 (q.ent 1 b).out 192 := by have := apart_sub oLo oHi apLH (by decide) (by decide) w0 w0; rwa [o0, o0] at this
  have z0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have as1 : Apart (q.ent 0 b).out 192 q.sl 1184 := by have := apart_sub (o := 192 * (q.w * b)) (m := 192) (o' := 0) (m' := 1184) M.oL M.oS M.ls (by decide) (by decide) (by omega) (by decide); rwa [z0] at this
  have as2 : Apart (q.ent 1 b).out 192 q.sl 1184 := by have := apart_sub (o := 192 * (q.w * b)) (m := 192) (o' := 0) (m' := 1184) M.oH M.oS M.hs (by decide) (by decide) (by omega) (by decide); rwa [z0] at this
  have sm : ∀ {loc : Nat → Nat → Bool → Loc} {u : Nat → F192Unreduced}, (∀ l < 8, ∀ c < 3, ∀ g, frOk 1912 (loc l c g) = true) → (∀ l < 8, ∀ c < 3, ∀ g, locK (loc l c g) = true) → SumF x s6.data loc u → SumF x s7.data loc u := fun {loc u} h1 h2 h l hl c hc g ↦ by
    refine Eq.trans ?_ (h l hl c hc g)
    have f1 := h1 l hl c hc g
    have f2 := h2 l hl c hc g
    generalize loc l c g = z at f1 f2 ⊢
    cases z with
    | vr r j =>
      simp only [locK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at f2
      obtain ⟨⟨r', hr', rfl⟩, hj⟩ := f2
      exact m7 (.vr r' j, .vreg r' j) (List.mem_flatMap.2 ⟨r', hr', List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
    | mem r o =>
      simp only [frOk, Bool.and_eq_true, decide_eq_true_eq] at f1
      have f3 := f1.2
      exact rdF_did D7 hg hF rfl (by omega)
  refine tail_stepX (r := q.t16 + b) hlift hpl A7 M.tb R7 oL0 oH0 M.oS (M.eqO b hb) aLo aHi M.aS ap0 as1 as2 ((r7 (.rdi, rS8) (by simp)).trans er) ((fv6 (fv4 g960 (by decide) (by decide)) (by decide)).didL D7 hg hz hFL (by decide))
    ((fv6 (g752.didL D4 hg hz W1 (by decide)) (by decide)).didL D7 hg hz hFL (by decide)) F7.f40 F7.f720 (f0 := (q.msg b).fa 0) (g0 := (q.msg b).fb 0) (fq := q.eq b) ?_ ?_ (M.eqW b hb) (sm locX_ok.1 (by decide) G6.sP) (sm locX_ok.2.1 (by decide) G6.sR) (sm locX_ok.2.2 (by decide) G6.sS)
    (pc4 (by decide) (by decide) c1) (pc4 (by decide) (by decide) c2) (pc4 (by decide) (by decide) c3) h7 fun s8 D8 p1 p2 p3 ↦ ?_
  · have := v4' 0 wp; rw [o0] at this; exact this.of_agree fun i hi ↦ mem7 (oL0.2.2 i hi)
  · have := v4 0 wp; rw [o0] at this; exact this.of_agree fun i hi ↦ mem7 (oH0.2.2 i hi)
  have A8 := A7.next D8 (by simp)
  have F8 := F7.didL D8 hg hz (fun a h ↦ .inl (W2 a h)) (by decide)
  -- the loop's end
  obtain ⟨hr8, y0⟩ := A8.ctl
  have ev8 : ∀ {o : Nat} {v : BitVec 64}, FV x s8.data o v → o ≤ 1880 → (Sym.load 0 (32 + o) 8).eval (cx.env (fr x []) s8.data) = v := fun h1 h2 ↦ fv_eval A8 hr8 h1 h2
  have c8 : ∀ {r}, r ∉ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbx, .r8, .r9, .r10, .r11] → s8.data.regs.get64 r = s4.data.regs.get64 r := fun h ↦
    (D8.regs _ fun h' ↦ h (mem_ch (by decide) h')).trans ((D7.regs _ fun h' ↦ h (mem_ch (by decide) h')).trans (G6.D.regs _ fun h' ↦ h (mem_ch (by decide) h')))
  have bx8 : reg s8.data .rbx = BitVec.ofNat 64 b := (D8.regs _ (by simp)).trans ((r7 (.rbx, .load 0 792 8) (by simp)).trans e760)
  have ei : incB.eval (cx.env (fr x []) s8.data) = BitVec.ofNat 64 (b + 1) := ev_add (show (Sym.reg .rbx).eval _ = _ from bx8) (ev_lit 1)
  have cz : (SBool.cmp .ult .W64 incB (.load 0 768 8)).eval (cx.env (fr x []) s8.data) = decide (b + 1 < q.nb) := eval_ult ei (ev8 (o := 736) F8.f736 (by decide)) (by omega) (by have := M.nb16; omega)
  have kd : blkD (if b + 1 = q.nb then 1241 else 329) (decide (b + 1 = q.nb)) = true := by
    by_cases h0 : b + 1 = q.nb
    · simp only [h0, ite_true, decide_true]; exact k5
    · simp only [h0, ite_false, decide_false]; exact k4
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr8 hg y0 (by simp) kd ?_ (by simp [cx]) (by simp [cx]) fun s9 D9 r9 _ _ _ ↦ ?_
  · intro q' hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [cz]
    by_cases h0 : b + 1 = q.nb
    · simp [h0]
    · simp [h0, show b + 1 < q.nb by omega]
  have inW : ∀ {a}, InRange (q.ent 0 b).out (192 * q.w) a ∨ Low x a → q.W x b a := fun h ↦ h.elim .inl fun h ↦ .inr (.inr (.inr h))
  have inW' : ∀ {a}, InRange (q.ent 1 b).out (192 * q.w) a ∨ Low x a → q.W x b a := fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr h))
  have mn : ∀ {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {V : BitVec 64 → Prop} {s s' : MachineState}, Did x pc ch L V s s' → (ch.all fun r ↦ blkCh.any (· == r)) = true → (∀ q' ∈ L, ∃ z ∈ blkL, z.1 ≤ q'.1 ∧ q'.2 ≤ z.2) → (∀ a, V a → q.W x b a) →
      Did x pc blkCh blkL (q.W x b) s s' := fun d h1 h2 h3 ↦ d.mono (fun _ h ↦ mem_ch h1 h) h2 h3
  have t2 : ∀ {pc pc' : Int64} {s s' s'' : MachineState}, Did x pc blkCh blkL (q.W x b) s s' → Did x pc' blkCh blkL (q.W x b) s' s'' → Did x pc' blkCh blkL (q.W x b) s s'' := fun h1 h2 ↦
    (h1.trans h2 (W'' := q.W x b) fun _ h ↦ h.elim id id).mono (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  have D := t2 (t2 (t2 (t2 (t2 (t2 (t2 (mn D1 (by decide) (by decide) fun _ h ↦ h.elim) (mn D2 (by decide) (by decide) fun _ h ↦ inW h)) (mn D3 (by decide) (by decide) fun _ h ↦ h.elim)) (mn D4 (by decide) (by decide) fun _ h ↦ inW' h))
    (mn G6.D (by decide) (by decide) fun _ h ↦ h.elim)) (mn D7 (by decide) (by decide) fun _ h ↦ h.elim)) (mn D8 (by decide) (by decide) fun _ h ↦ .inr (.inr (.inl h)))) (mn D9 (by decide) (by decide) fun _ h ↦ h.elim)
  have F9 := F8.didL D9 hg hz hFL (by decide)
  have A9 := A8.next D9 (by simp)
  have adv : ∀ {r : Reg64} {v : BitVec 64}, reg s8.data r = off v (192 * (q.w * b) + 544) → (Sym.bin .add .W64 (.load 0 744 8) (.reg r)).eval (cx.env (fr x []) s8.data) = off v (192 * (q.w * (b + 1)) + 544) := fun h ↦ by
    refine (congrArg₂ (BinOp.apply .add .W64) (ev8 (o := 712) F8.f712 (by decide)) h).trans ?_
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm]
    show off (off _ _) _ = _
    rw [offs]
    exact congrArg (off _) (by rw [Nat.mul_add q.w]; omega)
  have mv : ∀ {a : BitVec 64} {f : Nat → F192}, WObj x a 192 → (∀ u, InRange a 192 u → ¬ InRange (off q.sl 32) 1152 u) → VecW s4.data.dmem a f → VecW s9.data.dmem a f := fun o h hv ↦
    Did.vecW D9 hg (by simp) o (fun _ _ h ↦ h) (Did.vecW D8 hg lM o h (hv.of_agree fun i hi ↦ mem7 (o.2.2 i hi)))
  have pm : ∀ {o : Nat} {u : Nat → F192Unreduced}, 32 ≤ o → o + 384 ≤ 1184 → ProdW s8.data.dmem (off q.sl o) u → ProdW s9.data.dmem (off q.sl o) u := fun h0 h1 h ↦ Did.prodW D9 hg (by simp) (pS h1 h0) (fun _ _ h ↦ h) h
  refine cont s9 D ⟨?_, D.df.trans B.df, (r9 (.rbx, incB) (by simp)).trans ei, (D9.regs .r8 (by simp)).trans ((D8.regs .r8 (by simp)).trans ((D7.regs .r8 (by simp)).trans G6.r8)), (r9 (.r9, .load 0 760 8) (by simp)).trans (ev8 (o := 728) F8.f728 (by decide)),
    (r9 (.r12, .bin .add .W64 (.load 0 744 8) (.reg .r12)) (by simp)).trans (adv ((c8 (by simp)).trans ((c0 (by simp [callCh]) (by simp) (by simp)).trans B.r12))), (r9 (.r13, .bin .add .W64 (.load 0 744 8) (.reg .r13)) (by simp)).trans (adv ((c8 (by simp)).trans ((c0 (by simp [callCh]) (by simp) (by simp)).trans B.r13))), F9⟩
    (fun j hj c hc ↦ ?_) (pm (by decide) (by decide) p1) (pm (by decide) (by decide) p2) (pm (by decide) (by decide) p3)
  · exact A9
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact mv (oLo.part (by decide) (by omega)) (fun u hu h ↦ na M.oL M.oS M.ls u (in_sub M.oL.1 (by omega) bl (in_sub oLo.1 (by decide) (by omega) hu)) (in_sub M.oS.1 (by decide) (by decide) h)) (v4' c hc)
    · exact mv (oHi.part (by decide) (by omega)) (fun u hu h ↦ na M.oH M.oS M.hs u (in_sub M.oH.1 (by omega) bl (in_sub oHi.1 (by decide) (by omega) hu)) (in_sub M.oS.1 (by decide) (by decide) h)) (v4 c hc)

end

end ProverAsm.Bus.X64.Table.Exp
