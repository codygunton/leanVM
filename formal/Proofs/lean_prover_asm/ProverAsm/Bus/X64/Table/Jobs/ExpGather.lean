module

public import ProverAsm.Bus.X64.Table.Jobs.ExpHead
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: the used columns' rows

Before its blocks a task copies the rows of every used column into the worker's scratch: for block `b` the eight rows of the lower half into vector `c` of its row of `2 n`
vectors, those of the upper half into vector `n + c`. `copy_step` is one block of one column, `col_step` a column, `gather` all of them.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (den limb limbN)
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (valTab liftF offs)
open ProverX64V3Clmul.Bus

@[expose] public section

/-- Eight words. -/
def ValW (d : DataMem) (a : BitVec 64) (v : Nat → BitVec 64) : Prop := ∀ l < 8, WAt d a (8 * l) (v l)

/-- What the gathering reads: the columns' slice at `h.colsP`, each column's words `cw c`, and the used columns' numbers. -/
structure ColMem (x : Cx) (h : Xd) (colP : Nat → BitVec 64) (cw : Nat → Nat → BitVec 64) : Prop where
  hc : ∀ c < h.n, Obj x (off h.colsP (16 * c)) 16 ∧ WAt x.m0.dmem (off h.colsP (16 * c)) 0 (colP c) ∧ WAt x.m0.dmem (off h.colsP (16 * c)) 8 (BitVec.ofNat 64 (2 * h.half)) ∧
    Obj x (colP c) (8 * (2 * h.half)) ∧ ∀ r < 2 * h.half, WAt x.m0.dmem (colP c) (8 * r) (cw c r)
  hu : ∀ i < h.used.length, Obj x (off h.usedP (8 * i)) 8 ∧ WAt x.m0.dmem (off h.usedP (8 * i)) 0 (BitVec.ofNat 64 (h.used.getD i 0)) ∧ h.used.getD i 0 < h.n
  half : h.half = 8 * h.blocks
  hLt : 16 * h.half + 128 < 2 ^ 64

/-- Where the scratch at `p` has column `c` of half `j` of the block `b`, `n` columns. -/
def scP (p : BitVec 64) (n b j c : Nat) : BitVec 64 := off p (64 * (2 * n * b + (n * j + c)))

/-- Its eight words: the rows from `8 (16 t + b)` on, or those `half` further. -/
def scV (h : Xd) (cw : Nat → Nat → BitVec 64) (t b j c l : Nat) : BitVec 64 := cw c (h.half * j + (128 * t + 8 * b) + l)

/-- The gathering's regions: `n`'s word, the column's pointer and length, `half`'s word, the two sources, the two targets. -/
def xg : Ph where
  sizes := [1920, 8, 16, 8, 64, 64, 64, 64]
  ro := [1, 2, 3, 4, 5]
  regs := [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0), (.rdi, .ptr 2 0), (.r13, .ptr 3 0)]
  bounds := [alignFact 6 32, alignFact 7 32]
  aliases := [(.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.reg .r12) (.lit 8)), 4, 0), (.bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r12) (.load 3 0 8)) (.lit 8)), 5, 0),
    (.bin .add .W64 (.reg .r14) (.reg .rcx), 6, 32), (.bin .add .W64 (.reg .r14) (.bin .shl .W64 (.bin .add .W64 (.reg .r9) (.load 1 0 8)) (.lit 6)), 7, 32)]
  lim := [(6, 0, 64), (7, 0, 64)]

def gtB (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))
def hiS : Sym := .bin .add .W64 (.reg .r12) (.load 3 0 8)
def i15 : Sym := .bin .add .W64 (.reg .r15) (.lit 1)

def copyOk (j : Nat) (b : Bool) : Bool := goesX Closure6Closure0Closure1.code xg [] [] [] [211, 165, 1285, 1413, 1444] 211 j [.rdx, .r10, .r11, .r12, .r14, .r15]
  [(.r12, .bin .add .W64 (.lit 8) (.reg .r12)), (.r14, .bin .add .W64 (.reg .r8) (.reg .r14)), (.r15, i15)] [] (valTab 4 0 ++ valTab 5 8) (valTab 6 0 ++ valTab 7 8)
  [(.not (.cmp .ult .W64 (.bin .add .W64 (.reg .r12) (.lit 7)) (.load 2 8 8)), true), (gtB hiS (.lit 18446744073709551607), true), (gtB (.bin .add .W64 (.lit 8) hiS) (.load 2 8 8), true),
    (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .r9) (.load 1 0 8)) (.reg .rsi)), true), (.cmp .ult .W64 i15 (.reg .rax), b)]

/-- `n`'s word, and the used column's. -/
def xc : Ph where
  sizes := [1920, 8, 8]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0), (.rdx, .ptr 2 0)]
  lim := [(0, 896, 904)]

def twoN : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 0 8)
def rowS : Sym := .ite (.cmp .ult .W64 (.load 0 864 8) (.reg .rax)) (.load 0 864 8) (.reg .rax)
def nextU : Sym := .bin .add .W64 (.lit 8) (.load 0 896 8)

def colA : Bool := goesX Closure6Closure0Closure1.code xc [] [] [] [178, 1379] 171 178 [.rsi, .r8, .r9] [(.rsi, twoN), (.r8, .load 1 0 8), (.r9, .load 2 0 8)] [(.mem 0 896, .ptr 2 0)] [] [] [(.cmp .eq .W64 twoN (.lit 0), true)]
def colB (e : Nat) : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [165, 211, 1418, 1424] e 211 [.rax, .rcx, .rdi, .r8, .r12, .r14, .r15]
  [(.rax, rowS), (.rcx, .bin .shl .W64 (.reg .r9) (.lit 6)), (.rdi, .bin .add .W64 (.load 0 544 8) (.bin .shl .W64 (.reg .r9) (.lit 4))), (.r8, .bin .shl .W64 (.reg .r8) (.lit 7)), (.r12, .load 0 176 8), (.r14, .load 0 728 8), (.r15, .lit 0)] [] [] []
  [(zeroB rowS, true), (.not (.cmp .ult .W64 (.reg .r9) (.load 0 480 8)), true), (.not (.cmp .ult .W64 (.reg .r9) (.reg .rsi)), true)]
def colC (j : Nat) (b : Bool) : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [171, 245] 165 j [.rdx, .rdi] [(.rdx, nextU), (.rdi, .load 0 184 8)] [] [] [] [(.cmp .eq .W64 nextU (.load 0 576 8), b)]

/-- **The rows of the blocks and columns `S`** are in the scratch. -/
def Filled (h : Xd) (cw : Nat → Nat → BitVec 64) (p : BitVec 64) (t : Nat) (S : Nat → Nat → Prop) (d : DataMem) : Prop :=
  ∀ b < h.nb t, ∀ c < h.n, S b c → ∀ j < 2, ValW d (scP p h.n b j c) (scV h cw t b j c)

def colCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15]

end

public section

theorem col_ok : (colA && colB 185 && colB 191 && colC 171 true && colC 245 false) = true := by decide +kernel
theorem copy_ok : (copyOk 211 false && copyOk 165 true) = true := by decide +kernel

/-! ## Values as tables -/

theorem ValW.agree {d d' : DataMem} {a : BitVec 64} {v : Nat → BitVec 64} (h : ValW d a v) (hd : ∀ i < 64, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : ValW d' a v :=
  fun l hl ↦ (h l hl).of_agree fun t ht ↦ hd _ (by omega)

theorem limbN_lift {el : Nat → F192} {q : Nat} {v : Nat → BitVec 64} (hel : ∀ l < 8, el (q + l) = liftF v l) {l : Nat} (hl : l < 8) : limbN el (3 * (q + l)) = v l := by
  unfold limbN
  rw [show 3 * (q + l) / 3 = q + l by omega, show 3 * (q + l) % 3 = 0 by omega, hel l hl]
  rfl

section
variable [Host] {p : Ph} {bs : List (BitVec 64 × Nat)} {d : MachineData} {r n q : Nat} {a : BitVec 64} {v : Nat → BitVec 64} {el : Nat → F192}

theorem val_tab (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) (hn : 64 ≤ n) (h : ValW d.dmem a v) (hel : ∀ l < 8, el (q + l) = liftF v l) : ∀ e ∈ valTab r q, p.at bs d e.1 = den (limbN el) e.2 := by
  intro e he
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  have hl := List.mem_range.1 hl
  rw [den_nmT, limbN_lift hel hl]
  have h1 : WAt d.dmem (off a 0) (8 * l) (v l) := by rw [show off a 0 = a from BitVec.add_zero a]; exact h l hl
  have h2 := at_of_wAt hwf hb h1 (by omega)
  rwa [Nat.zero_add] at h2

theorem val_of_tab (hwf : (p.env bs d).WFRo) (hb : bs[r]? = some (a, n)) (hn : 64 ≤ n) (hel : ∀ l < 8, el (q + l) = liftF v l) (h : ∀ e ∈ valTab r q, p.at bs d e.1 = den (limbN el) e.2) : ValW d.dmem a v := fun l hl ↦ by
  have h1 := h (.mem r (8 * l), nmT (3 * (q + l))) (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)
  rw [den_nmT, limbN_lift hel hl] at h1
  have h1 : p.at bs d (.mem r (0 + 8 * l)) = v l := by rw [Nat.zero_add]; exact h1
  have h2 := wAt_of_at hwf hb h1 (by omega)
  rwa [show off a 0 = a from BitVec.add_zero a] at h2
end

/-- A number above another, as the compiler asks. -/
theorem gt_false [Kraken.Labels] {env : Env} {s t : Sym} {a b : Nat} (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≤ b) : (gtB s t).eval env = false := by
  have e1 : (SBool.not (.cmp .ult .W64 s t)).eval env = !decide (a < b) := by rw [ev_not, eval_ult hs ht ha hb]
  have e2 : (SBool.not (.cmp .eq .W64 s t)).eval env = !decide (a = b) := by rw [ev_not, ev_eq hs ht ha hb]
  show (SBool.eval env _ && SBool.eval env _) = false
  rw [e1, e2]
  by_cases h1 : a < b
  · simp [h1]
  · simp [show a = b by omega]

/-- The regions of a stretch with several targets. -/
theorem rgs_ap {x : Cx} {F : Nat} (hf : x.fsz = F) {p : Ph} {rest : List (BitVec 64 × Nat)} (h0 : 0 ∉ p.ro)
    (ho : ∀ r a n, rest[r]? = some (a, n) → (r + 1 ∈ p.ro → Obj x a n) ∧ (r + 1 ∉ p.ro → WObj x a n))
    (h1 : ∀ r a n r' a' n', rest[r]? = some (a, n) → rest[r']? = some (a', n') → r ≠ r' → r + 1 ∉ p.ro → r' + 1 ∉ p.ro → Apart a n a' n') : Rgs x p ((rspOf x.m0 - BitVec.ofNat 64 F, F + 8) :: rest) := by
  refine ⟨by rw [hf]; rfl, h0, fun i a n hi hb hro ↦ ?_, fun i a n hi hb hro ↦ ?_, fun i a n i' a' n' hi hi' hne hb hb' hro hro' ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    exact (ho r a n hb).1 hro
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    exact (ho r a n hb).2 hro
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i' ≠ 0 by omega)
    exact h1 r a n r' a' n' hb hb' (fun h ↦ hne (by rw [h])) hro hro'

/-! ## The scratch -/

theorem sc_lt {n b j c : Nat} (hb : b < 16) (hj : j < 2) (hc : c < n) : 64 * (2 * n * b + (n * j + c)) + 64 ≤ 2048 * n := by
  have h1 : 2 * n * b ≤ 2 * n * 15 := Nat.mul_le_mul_left _ (by omega)
  have h2 : n * j ≤ n * 1 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A place of the scratch has one block, half and column. -/
theorem sc_inj {n b j c b' j' c' : Nat} (hj : j < 2) (hc : c < n) (hj' : j' < 2) (hc' : c' < n) (h : 2 * n * b + (n * j + c) = 2 * n * b' + (n * j' + c')) : b = b' ∧ j = j' ∧ c = c' := by
  have e : ∀ b j c, 2 * n * b + (n * j + c) = n * (2 * b + j) + c := fun b j c ↦ by ring
  rw [e, e] at h
  have d : ∀ q c, c < n → (n * q + c) / n = q := fun q c hc ↦ by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
  have h1 : (n * (2 * b + j) + c) / n = (n * (2 * b' + j') + c') / n := congrArg (· / n) h
  rw [d _ _ hc, d _ _ hc'] at h1
  rw [h1] at h
  omega

section
variable {x : Cx} {p : BitVec 64} {n : Nat}

theorem sc_obj (oP : WObj x p (2048 * n)) {b j c : Nat} (hb : b < 16) (hj : j < 2) (hc : c < n) : WObj x (scP p n b j c) 64 := oP.part (by decide) (sc_lt hb hj hc)

theorem sc_nat (oP : WObj x p (2048 * n)) {b j c : Nat} (hb : b < 16) (hj : j < 2) (hc : c < n) : (scP p n b j c).toNat = p.toNat + 64 * (2 * n * b + (n * j + c)) :=
  ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oP.1 (by have := sc_lt hb hj hc; omega)

theorem sc_apart (oP : WObj x p (2048 * n)) {b j c b' j' c' : Nat} (hb : b < 16) (hj : j < 2) (hc : c < n) (hb' : b' < 16) (hj' : j' < 2) (hc' : c' < n) (hne : ¬ (b = b' ∧ j = j' ∧ c = c')) :
    Apart (scP p n b j c) 64 (scP p n b' j' c') 64 := by
  have h : 2 * n * b + (n * j + c) ≠ 2 * n * b' + (n * j' + c') := fun h ↦ hne (sc_inj hj hc hj' hc' h)
  unfold Apart
  rw [sc_nat oP hb hj hc, sc_nat oP hb' hj' hc']
  omega
end

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {h : Xd} {colP : Nat → BitVec 64} {cw : Nat → Nat → BitVec 64}

/-- What the copy of column `c` of block `b` writes. -/
@[expose] def scW (p : BitVec 64) (n b c : Nat) (q : BitVec 64) : Prop := InRange (scP p n b 0 c) 64 q ∨ InRange (scP p n b 1 c) 64 q

@[expose] def copyCh : List Reg64 := [.rdx, .r10, .r11, .r12, .r14, .r15]

/-- **One column of one block.** -/
theorem copy_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (H : XdMem x h) (C : ColMem x h colP cw) (A : AtX x k 211 st)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {p : BitVec 64} (oP : WObj x p (2048 * h.n)) (aP : p.toNat % 32 = 0) {t b c : Nat} (ht : 16 * t < h.blocks) (hb : b < h.nb t) (hc : c < h.n)
    (hbx : reg st.data .rbx = h.nA) (hdi : reg st.data .rdi = off h.colsP (16 * c)) (h13 : reg st.data .r13 = h.hA) (hsi : reg st.data .rsi = BitVec.ofNat 64 (2 * h.n)) (h9 : reg st.data .r9 = BitVec.ofNat 64 c)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (64 * c)) (h8 : reg st.data .r8 = BitVec.ofNat 64 (128 * h.n)) (h12 : reg st.data .r12 = BitVec.ofNat 64 (128 * t + 8 * b)) (h14 : reg st.data .r14 = off p (32 + 128 * h.n * b))
    (h15 : reg st.data .r15 = BitVec.ofNat 64 b) (hax : reg st.data .rax = BitVec.ofNat 64 (h.nb t)) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if b + 1 = h.nb t then 165 else 211)) copyCh [] (scW p h.n b c) st st' → reg st'.data .r12 = BitVec.ofNat 64 (128 * t + 8 * (b + 1)) → reg st'.data .r14 = off p (32 + 128 * h.n * (b + 1)) →
      reg st'.data .r15 = BitVec.ofNat 64 (b + 1) → (∀ j < 2, ValW st'.data.dmem (scP p h.n b j c) (scV h cw t b j c)) → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hnb : h.nb t ≤ 16 ∧ 16 * t + h.nb t ≤ h.blocks := by unfold Xd.nb; omega
  have hh := C.half
  have hl := C.hLt
  have nl := H.nLt
  obtain ⟨oC, wp, wl, oD, wv⟩ := C.hc c hc
  have b16 : b < 16 := by omega
  have row : 128 * t + 8 * b + 8 ≤ h.half := by omega
  have cP := oD.1
  unfold NoWrap at cP
  have oS : ∀ r, r + 8 ≤ 2 * h.half → Obj x (off (colP c) (8 * r)) 64 := fun r hr ↦ by
    have e : (off (colP c) (8 * r)).toNat = (colP c).toNat + 8 * r := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    refine ⟨by unfold NoWrap; omega, by decide, fun i hi ↦ ?_⟩
    have := oD.2.2 (8 * r + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  let rest : List (BitVec 64 × Nat) := [(h.nA, 8), (off h.colsP (16 * c), 16), (h.hA, 8), (off (colP c) (8 * (128 * t + 8 * b)), 64), (off (colP c) (8 * (h.half + (128 * t + 8 * b))), 64), (scP p h.n b 0 c, 64), (scP p h.n b 1 c, 64)]
  have hr : Rgs x xg (fr x rest) := by
    have h5 : ∀ r < 7, r + 1 ∉ xg.ro → r = 5 ∨ r = 6 := by decide
    have ap := sc_apart oP b16 (show 0 < 2 by decide) hc b16 (show 1 < 2 by decide) hc (by simp)
    refine rgs_ap (F := 1912) A.fsz (by decide) (fun r a n hb ↦ ?_) fun r a n r' a' n' hb hb' hne h h' ↦ ?_
    · have hi : r < 7 := (List.getElem?_eq_some_iff.1 hb).1
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · interval_cases r <;> cases hb
        exacts [H.oN, oC, H.oH, oS _ (by omega), oS _ (by omega), absurd h (by decide), absurd h (by decide)]
      · rcases h5 r hi h with rfl | rfl <;> cases hb
        exacts [sc_obj oP b16 (by decide) hc, sc_obj oP b16 (by decide) hc]
    · have hi : r < 7 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : r' < 7 := (List.getElem?_eq_some_iff.1 hb').1
      rcases h5 r hi h with rfl | rfl <;> rcases h5 r' hi' h' with rfl | rfl <;> first | exact absurd rfl hne | (cases hb; cases hb'; first | exact ap | exact ap.symm)
  have hwf := hr.wf hg A.kept
  let env := xg.env (fr x rest) st.data
  have ln : (Sym.load 1 0 8).eval env = BitVec.ofNat 64 h.n := rd_load hwf (r := 1) (n := 8) rfl H.oN hR H.n0 (by decide)
  have lp : (Sym.load 2 0 8).eval env = colP c := rd_load hwf (r := 2) (n := 16) rfl oC hR wp (by decide)
  have ll : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 (2 * h.half) := rd_load hwf (r := 2) (n := 16) rfl oC hR wl (by decide)
  have lh : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 h.half := rd_load hwf (r := 3) (n := 8) rfl H.oH hR H.h0 (by decide)
  have e12 : (Sym.reg .r12).eval env = BitVec.ofNat 64 (128 * t + 8 * b) := h12
  have eh : hiS.eval env = BitVec.ofNat 64 (128 * t + 8 * b + h.half) := ev_add e12 lh
  have e9 : (Sym.bin .add .W64 (.reg .r9) (.load 1 0 8)).eval env = BitVec.ofNat 64 (c + h.n) := ev_add (show (Sym.reg .r9).eval env = _ from h9) ln
  have add0 : ∀ (a : BitVec 64) (o : Nat), off a o = off a o + BitVec.ofInt 64 0 := fun a o ↦ (BitVec.add_zero _).symm
  have bn : ∀ (r : Reg64) (a b : Nat), reg st.data r = BitVec.ofNat 64 a → a = b → reg st.data r = BitVec.ofNat 64 b := fun _ _ _ h1 h2 ↦ h2 ▸ h1
  let fs : List (Nat → F192) := [liftF (scV h cw t b 0 c), liftF (scV h cw t b 1 c)]
  have f0 : ∀ l < 8, elOf fs (0 + l) = liftF (scV h cw t b 0 c) l := fun l hl ↦ by have := elOf_at fs 0 hl; exact this
  have f1 : ∀ l < 8, elOf fs (8 + l) = liftF (scV h cw t b 1 c) l := fun l hl ↦ elOf_at fs 1 hl
  have sv : ∀ j < 2, ∀ r0, r0 = h.half * j + (128 * t + 8 * b) → ValW st.data.dmem (off (colP c) (8 * r0)) (scV h cw t b j c) := fun j hj r0 hr0 l hl' ↦ by
    have hjj : h.half * j ≤ h.half * 1 := Nat.mul_le_mul_left _ (by omega)
    have w := wv (r0 + l) (by omega)
    refine WAt.off.2 ?_
    rw [show 8 * r0 + 8 * l = 8 * (r0 + l) by omega]
    unfold scV
    rw [← hr0]
    exact w.of_agree fun i hi ↦ hR _ (oD.2.2 _ (by omega))
  have hS : PSt xg (fr x rest) k 211 st.data [] (limbN (elOf fs)) (valTab 4 0 ++ valTab 5 8) st := by
    refine hr.start hg A.kept A.pc ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) ?_
    · simp only [xg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_x x), hbx.trans (BitVec.add_zero _).symm, hdi.trans (BitVec.add_zero _).symm, h13.trans (BitVec.add_zero _).symm⟩
    · simp only [xg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl (by rw [sc_nat oP b16 (by decide) hc]; omega), align32 rfl (by rw [sc_nat oP b16 (by decide) hc]; omega)⟩
    · simp only [xg, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have e32 : ∀ a : BitVec 64, a + BitVec.ofInt 64 32 = off a 32 := fun _ ↦ rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ((congrArg₂ (BinOp.apply .add .W64) lp (ev_mul e12 (ev_lit 8))).trans ?_).trans (add0 _ _)
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [Nat.mul_comm (128 * t + 8 * b)]
      · refine ((congrArg₂ (BinOp.apply .add .W64) lp (ev_mul eh (ev_lit 8))).trans ?_).trans (add0 _ _)
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [show (128 * t + 8 * b + h.half) * 8 = 8 * (h.half + (128 * t + 8 * b)) by omega]
      · show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .rcx) = off (scP p h.n b 0 c) 32
        rw [h14, hcx]
        simp only [BinOp.apply, low_W64, ext_W64]
        show off (off p _) _ = _
        rw [scP, offs, offs]
        congr 1
        rw [Nat.mul_zero, Nat.mul_add 64, show 64 * (2 * h.n * b) = 128 * h.n * b by rw [← Nat.mul_assoc, ← Nat.mul_assoc]]
        omega
      · refine (congrArg₂ (BinOp.apply .add .W64) (show (Sym.reg .r14).eval env = _ from h14) (ev_shl (j := 6) e9 (by decide))).trans ?_
        simp only [BinOp.apply, low_W64, ext_W64]
        show off (off p _) _ = off (scP p h.n b 1 c) 32
        rw [scP, offs, offs]
        congr 1
        rw [Nat.mul_one, Nat.mul_add 64, show 64 * (2 * h.n * b) = 128 * h.n * b by rw [← Nat.mul_assoc, ← Nat.mul_assoc]]
        omega
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact val_tab hwf (r := 4) (n := 64) rfl (by decide) (sv 0 (by decide) _ (by rw [Nat.mul_zero, Nat.zero_add])) f0 e he
      · exact val_tab hwf (r := 5) (n := 64) rfl (by decide) (sv 1 (by decide) _ (by rw [Nat.mul_one])) f1 e he
  have e15 : i15.eval env = BitVec.ofNat 64 (b + 1) := ev_add (show (Sym.reg .r15).eval env = _ from h15) (ev_lit 1)
  have cz : (SBool.cmp .ult .W64 i15 (.reg .rax)).eval env = decide (b + 1 < h.nb t) := eval_ult e15 (show (Sym.reg .rax).eval env = _ from hax) (by omega) (by omega)
  have ok : copyOk (if b + 1 = h.nb t then 165 else 211) (decide (b + 1 = h.nb t)) = true := by
    have := copy_ok
    rw [Bool.and_eq_true] at this
    by_cases h0 : b + 1 = h.nb t
    · simp only [h0, ite_true, decide_true]; exact this.2
    · simp only [h0, ite_false, decide_false]; exact this.1
  refine PSt.toX (vc := []) (L := []) (W := scW p h.n b c) hlift hpl hr hg hS (by simp) ok ?_ (by simp [xg]) ?_ fun s1 d1 r1 _ _ t1 ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rw [ev_not, eval_ult (ev_add e12 (ev_lit 7)) ll (by omega) (by omega), decide_eq_true (by omega)]; decide
    · rw [gt_false eh (ev_lit 18446744073709551607) (by omega) (by decide) (by omega)]; decide
    · rw [gt_false (ev_add (ev_lit 8) eh) ll (by omega) (by omega) (by omega)]; decide
    · rw [ev_not, eval_ult e9 (show (Sym.reg .rsi).eval env = _ from hsi) (by omega) (by omega), decide_eq_true (by omega)]; decide
    · rw [cz]
      by_cases h0 : b + 1 = h.nb t
      · simp [h0]
      · simp [h0, show b + 1 < h.nb t by omega]
  · intro q hq h0 a n hb' q' h1 h2
    simp only [xg, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb' <;> dsimp only at h1 h2
    · exact .inl ((Sym.inRange_iff (sc_obj oP b16 (by decide) hc).1).2 (by omega))
    · exact .inr ((Sym.inRange_iff (sc_obj oP b16 (by decide) hc).1).2 (by omega))
  · have wf1 := hr.wf hg (A.kept.trans d1.kept)
    refine cont s1 d1 ((r1 (.r12, .bin .add .W64 (.lit 8) (.reg .r12)) (by simp)).trans ((ev_add (ev_lit 8) e12).trans (congrArg (BitVec.ofNat 64) (by omega)))) ((r1 (.r14, .bin .add .W64 (.reg .r8) (.reg .r14)) (by simp)).trans ?_)
      ((r1 (.r15, i15) (by simp)).trans e15) fun j hj ↦ ?_
    · show BinOp.apply .add .W64 (reg st.data .r8) (reg st.data .r14) = _
      rw [h8, h14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
      show off (off p _) _ = _
      rw [offs, Nat.add_assoc, Nat.mul_add (128 * h.n), Nat.mul_one]
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact val_of_tab wf1 (r := 6) (n := 64) rfl (by decide) f0 fun e he ↦ t1 e (List.mem_append_left _ he)
      · exact val_of_tab wf1 (r := 7) (n := 64) rfl (by decide) f1 fun e he ↦ t1 e (List.mem_append_right _ he)

omit [Host] in
theorem scW_in {p : BitVec 64} (oP : WObj x p (2048 * h.n)) {b c : Nat} (hb : b < 16) (hc : c < h.n) {q : BitVec 64} (hq : scW p h.n b c q) : InRange p (2048 * h.n) q := by
  rcases hq with hq | hq
  · exact in_sub oP.1 (by decide) (sc_lt hb (by decide) hc) hq
  · exact in_sub oP.1 (by decide) (sc_lt hb (by decide) hc) hq

/-- **A column's blocks**, from `b` on. -/
theorem copy_loop (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (H : XdMem x h) (C : ColMem x h colP cw) {p : BitVec 64} (oP : WObj x p (2048 * h.n))
    (aP : p.toNat % 32 = 0) {t c : Nat} (ht : 16 * t < h.blocks) (hc : c < h.n) {S : Nat → Prop} {R : MachineState → Prop} : ∀ (q b : Nat) (st : MachineState), b + q + 1 = h.nb t → AtX x k 211 st →
      (∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) → reg st.data .rbx = h.nA → reg st.data .rdi = off h.colsP (16 * c) → reg st.data .r13 = h.hA → reg st.data .rsi = BitVec.ofNat 64 (2 * h.n) →
      reg st.data .r9 = BitVec.ofNat 64 c → reg st.data .rcx = BitVec.ofNat 64 (64 * c) → reg st.data .r8 = BitVec.ofNat 64 (128 * h.n) → reg st.data .r12 = BitVec.ofNat 64 (128 * t + 8 * b) →
      reg st.data .r14 = off p (32 + 128 * h.n * b) → reg st.data .r15 = BitVec.ofNat 64 b → reg st.data .rax = BitVec.ofNat 64 (h.nb t) → Filled h cw p t (fun b' c' ↦ S c' ∨ c' = c ∧ b' < b) st.data.dmem →
      (∀ st', Did x (Host.addrOf (k + 165)) copyCh [] (InRange p (2048 * h.n)) st st' → Filled h cw p t (fun _ c' ↦ S c' ∨ c' = c) st'.data.dmem → Eventually tr R st') → Eventually tr R st := by
  intro q
  have n16 : h.nb t ≤ 16 := by unfold Xd.nb; omega
  have oW : ∀ a, InRange p (2048 * h.n) a → x.O a := fun a ha ↦ obj_in oP ha
  have fill : ∀ {b : Nat} {s s' : MachineState} {pc : Int64}, b < h.nb t → Good x → Did x pc copyCh [] (scW p h.n b c) s s' → (∀ j < 2, ValW s'.data.dmem (scP p h.n b j c) (scV h cw t b j c)) →
      Filled h cw p t (fun b' c' ↦ S c' ∨ c' = c ∧ b' < b) s.data.dmem → Filled h cw p t (fun b' c' ↦ S c' ∨ c' = c ∧ b' < b + 1) s'.data.dmem := fun {b s s' pc} hb hg d v hF b' hb' c' hc' hS j hj ↦ by
    by_cases he : b' = b ∧ c' = c
    · obtain ⟨rfl, rfl⟩ := he
      exact v j hj
    · have hS' : S c' ∨ c' = c ∧ b' < b := hS.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, by have : b' ≠ b := fun h ↦ he ⟨h, h1⟩; omega⟩
      have oB := sc_obj oP (show b' < 16 by omega) hj hc'
      refine (hF b' hb' c' hc' hS' j hj).agree fun i hi ↦ d.own hg (by simp) (oB.2.2 i hi) fun hq ↦ ?_
      have hi' : InRange (scP p h.n b' j c') 64 (scP p h.n b' j c' + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
      rcases hq with hq | hq
      · exact apart_not (sc_apart oP (by omega) hj hc' (show b < 16 by omega) (show 0 < 2 by decide) hc fun h ↦ he ⟨h.1, h.2.2⟩) hi' hq (sc_obj oP (by omega) (by decide) hc).1 oB.1
      · exact apart_not (sc_apart oP (by omega) hj hc' (show b < 16 by omega) (show 1 < 2 by decide) hc fun h ↦ he ⟨h.1, h.2.2⟩) hi' hq (sc_obj oP (by omega) (by decide) hc).1 oB.1
  induction q with
  | zero =>
    intro b st hb A hR hbx hdi h13 hsi h9 hcx h8 h12 h14 h15 hax hF cont
    refine copy_step hlift hpl H C A hR oP aP ht (b := b) (by omega) hc hbx hdi h13 hsi h9 hcx h8 h12 h14 h15 hax fun s d _ _ _ v ↦ ?_
    have hb1 : b + 1 = h.nb t := by omega
    rw [ite_eq_left hb1] at d
    exact cont s (d.mono (fun _ h ↦ h) (by simp) fun a ha ↦ scW_in oP (by omega) hc ha) fun b' hb' c' hc' hS ↦ fill (by omega) A.good d v hF b' hb' c' hc' (hS.imp_right fun h ↦ ⟨h, by omega⟩)
  | succ q ih =>
    intro b st hb A hR hbx hdi h13 hsi h9 hcx h8 h12 h14 h15 hax hF cont
    refine copy_step hlift hpl H C A hR oP aP ht (b := b) (by omega) hc hbx hdi h13 hsi h9 hcx h8 h12 h14 h15 hax fun s d h12' h14' h15' v ↦ ?_
    rw [ite_eq_right (by omega)] at d
    have d' := d.mono (ch' := copyCh) (L' := []) (W' := InRange p (2048 * h.n)) (fun _ h ↦ h) (by simp) fun a ha ↦ scW_in oP (by omega) hc ha
    have g : ∀ {r}, r ∉ copyCh → s.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ d.regs _ hr
    refine ih (b + 1) s (by omega) (A.next d (by simp [copyCh])) (fun a ha ↦ (d'.read A.good (by simp) oW ha).trans (hR a ha)) ((g (by simp [copyCh])).trans hbx) ((g (by simp [copyCh])).trans hdi) ((g (by simp [copyCh])).trans h13)
      ((g (by simp [copyCh])).trans hsi) ((g (by simp [copyCh])).trans h9) ((g (by simp [copyCh])).trans hcx) ((g (by simp [copyCh])).trans h8) h12' h14' h15' ((g (by simp [copyCh])).trans hax) (fill (by omega) A.good d v hF) fun s2 d2 ↦ cont s2 ?_
    exact (d'.trans d2 (W'' := InRange p (2048 * h.n)) fun _ h ↦ h.elim id id).mono (by simp) (by simp) fun _ h ↦ h

/-- **The frame's words that the gathering reads.** -/
structure GaFr (x : Cx) (h : Xd) (p : BitVec 64) (t : Nat) (d : MachineData) : Prop where
  f832 : FV x d 832 (BitVec.ofNat 64 (h.nb t))
  f448 : FV x d 448 (BitVec.ofNat 64 h.n)
  f512 : FV x d 512 h.colsP
  f696 : FV x d 696 (off p 32)
  f144 : FV x d 144 (BitVec.ofNat 64 (128 * t))
  f152 : FV x d 152 (BitVec.ofNat 64 (32 * h.n))
  f544 : FV x d 544 (off h.usedP (8 * h.used.length))

set_option maxHeartbeats 1000000 in
/-- **The used columns**, from the `i`th on. -/
theorem gather (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (H : XdMem x h) (C : ColMem x h colP cw) {p : BitVec 64} (oP : WObj x p (2048 * h.n))
    (aP : p.toNat % 32 = 0) {t : Nat} (ht : 16 * t < h.blocks) {R : MachineState → Prop} : ∀ (q i : Nat) (st : MachineState), i + q + 1 = h.used.length → AtX x k 171 st →
      (∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) → GaFr x h p t st.data → reg st.data .rbx = h.nA → reg st.data .r13 = h.hA → reg st.data .rdx = off h.usedP (8 * i) → reg st.data .rdi = BitVec.ofNat 64 (32 * h.n) →
      Filled h cw p t (fun _ c ↦ ∃ i' < i, h.used.getD i' 0 = c) st.data.dmem →
      (∀ st', Did x (Host.addrOf (k + 245)) colCh [(896, 904)] (InRange p (2048 * h.n)) st st' → reg st'.data .rdi = BitVec.ofNat 64 (32 * h.n) → Filled h cw p t (fun _ c ↦ c ∈ h.used) st'.data.dmem → Eventually tr R st') →
      Eventually tr R st := by
  have n16 : h.nb t ≤ 16 ∧ 0 < h.nb t := by unfold Xd.nb; omega
  have oW : ∀ a, InRange p (2048 * h.n) a → x.O a := fun a ha ↦ obj_in oP ha
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have np := H.nPos
  have nl := H.nLt
  have ul := H.usedLt
  have ok := col_ok
  have qk := xquots_ok
  simp only [Bool.and_eq_true] at ok qk
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := ok
  obtain ⟨⟨⟨⟨-, q3⟩, -⟩, -⟩, -⟩ := qk
  -- one column, to the choice after it
  have one : ∀ (i : Nat) (st : MachineState), i < h.used.length → AtX x k 171 st → (∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) → GaFr x h p t st.data → reg st.data .rbx = h.nA → reg st.data .r13 = h.hA →
      reg st.data .rdx = off h.usedP (8 * i) → reg st.data .rdi = BitVec.ofNat 64 (32 * h.n) → Filled h cw p t (fun _ c ↦ ∃ i' < i, h.used.getD i' 0 = c) st.data.dmem →
      (∀ st', Did x (Host.addrOf (k + if i + 1 = h.used.length then 245 else 171)) colCh [(896, 904)] (InRange p (2048 * h.n)) st st' → reg st'.data .rdi = BitVec.ofNat 64 (32 * h.n) → reg st'.data .rdx = off h.usedP (8 * (i + 1)) →
        Filled h cw p t (fun _ c ↦ ∃ i' < i + 1, h.used.getD i' 0 = c) st'.data.dmem → Eventually tr R st') → Eventually tr R st := by
    intro i st hi A hR G hbx h13 hdx hdi hS cont
    have hg := A.good
    have hz := A.fsz
    obtain ⟨oU, wU⟩ := C.hu i hi |>.imp_right And.left
    have hc : h.used.getD i 0 < h.n := (C.hu i hi).2.2
    generalize hcd : h.used.getD i 0 = c at wU hc
    let rest : List (BitVec 64 × Nat) := [(h.nA, 8), (off h.usedP (8 * i), 8)]
    have hr : Rgs x xc (fr x rest) := by
      obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xc) (rest := rest) rfl (by simp only [rest, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨H.oN, oU⟩)
      exact A.rgs a b c
    have hwf := hr.wf hg A.kept
    have ln : (Sym.load 1 0 8).eval (xc.env (fr x rest) st.data) = BitVec.ofNat 64 h.n := rd_load hwf (r := 1) (n := 8) rfl H.oN hR H.n0 (by decide)
    have e2 : twoN.eval (xc.env (fr x rest) st.data) = BitVec.ofNat 64 (2 * h.n) := (ev_add ln ln).trans (congrArg (BitVec.ofNat 64) (by omega))
    have s0 := A.start (p := xc) hr ⟨rfl, rfl, rfl, trivial⟩ rfl rfl rfl (by
      simp only [xc, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_x x), hbx.trans (BitVec.add_zero _).symm, hdx.trans (BitVec.add_zero _).symm⟩) (fun _ hm ↦ by cases hm)
    refine PSt.toX (vc := []) (L := [(896, 904)]) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) k1 ?_ (by simp [xc]) (by simp [xc]) fun s1 d1 r1 m1 _ _ ↦ ?_
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [ev_eq e2 (ev_lit 0) (by omega) (by decide), decide_eq_false (by omega)]
      decide
    have A1 := A.next d1 (by simp)
    have hL : ∀ q ∈ [(896, 904)], q.2 ≤ x.fsz + 8 := by rw [hz]; decide
    have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read hg hL hF ha).trans (hR a ha)
    have f864 : FV x s1.data 864 (off h.usedP (8 * i)) := fv_of A1 hr (by decide) ((m1 (.mem 0 896, .ptr 2 0) (by simp)).trans (BitVec.add_zero _))
    have si1 : reg s1.data .rsi = BitVec.ofNat 64 (2 * h.n) := (r1 (.rsi, twoN) (by simp)).trans e2
    have e81 : reg s1.data .r8 = BitVec.ofNat 64 h.n := (r1 (.r8, .load 1 0 8) (by simp)).trans ln
    have e91 : reg s1.data .r9 = BitVec.ofNat 64 c := (r1 (.r9, .load 2 0 8) (by simp)).trans (rd_load hwf (r := 2) (n := 8) rfl oU hR wU (by decide))
    have di1 : reg s1.data .rdi = BitVec.ofNat 64 (32 * h.n) := (d1.regs _ (by simp)).trans hdi
    refine quot_x hlift hpl q3 A1 di1 si1 (by omega) (by omega) (by omega) fun s2 e he d2 ax2 _ ↦ ?_
    rw [show 32 * h.n / (2 * h.n) = 16 by rw [show 32 * h.n = 16 * (2 * h.n) by omega]; exact Nat.mul_div_cancel _ (by omega)] at ax2
    have A2 := A1.next d2 (by simp)
    have R2 : ∀ a, x.R a → s2.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d2.read hg (by simp) hF ha).trans (R1 a ha)
    have kb : colB e = true := by rcases he with rfl | rfl; exacts [k2, k3]
    obtain ⟨hr2, t0⟩ := A2.ctl
    have fa : ∀ {o : Nat} {v : BitVec 64}, FV x st.data o v → (offL [(896, 904)] (32 + o) && decide (o ≤ 1880)) = true → (offL [] (32 + o) && decide (o ≤ 1880)) = true → (Sym.load 0 (32 + o) 8).eval (cx.env (fr x []) s2.data) = v := fun hf h1 h2 ↦
      fv_eval A2 hr2 ((hf.did d1 hg hz hF h1).did d2 hg hz hF h2) (by rw [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2)
    let env := cx.env (fr x []) s2.data
    have e9 : (Sym.reg .r9).eval env = BitVec.ofNat 64 c := (d2.regs .r9 (by simp)).trans e91
    have er : rowS.eval env = BitVec.ofNat 64 (h.nb t) := (ev_min (fa G.f832 (by decide) (by decide)) (show (Sym.reg .rax).eval env = _ from ax2) (by omega) (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))
    refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr2 hg t0 (by simp) kb ?_ (by simp [cx]) (by simp [cx]) fun s3 d3 r3 _ _ _ ↦ ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [ev_zero er n16.2 (by omega)]; decide
      · rw [ev_not, eval_ult e9 (fa G.f448 (by decide) (by decide)) (by omega) (by omega), decide_eq_true hc]; decide
      · rw [ev_not, eval_ult e9 (show (Sym.reg .rsi).eval env = _ from (d2.regs .rsi (by simp)).trans si1) (by omega) (by omega), decide_eq_true (by omega)]; decide
    have A3 := A2.next d3 (by simp)
    have R3 : ∀ a, x.R a → s3.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d3.read hg (by simp) hF ha).trans (R2 a ha)
    have g3 : ∀ {r}, r ∉ [Reg64.rax, .rcx, .rdi, .r8, .r12, .r14, .r15, .rdx, .rsi, .r9] → s3.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ (d3.regs _ fun h ↦ hr (mem_ch (by decide) h)).trans ((d2.regs _ fun h ↦ hr (mem_ch (by decide) h)).trans (d1.regs _ fun h ↦ hr (mem_ch (by decide) h)))
    have mem3 : ∀ a, InRange p (2048 * h.n) a → s3.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ (d3.own hg (by simp) (oW a ha) fun h ↦ h).trans ((d2.own hg (by simp) (oW a ha) fun h ↦ h).trans (d1.own hg hL (oW a ha) fun h ↦ h))
    have S3 : Filled h cw p t (fun b' c' ↦ (∃ i' < i, h.used.getD i' 0 = c') ∨ c' = c ∧ b' < 0) s3.data.dmem := fun b hb c' hc' hs j hj ↦ (hS b hb c' hc' (hs.resolve_right fun h ↦ by omega) j hj).agree fun o ho ↦ mem3 _ (by
      have := in_sub (o := 64 * (2 * h.n * b + (h.n * j + c'))) (m := 64) oP.1 (by decide) (sc_lt (by omega) hj hc') (inRange_ofNat ho (by decide))
      exact this)
    refine copy_loop hlift hpl H C oP aP ht hc (h.nb t - 1) 0 s3 (by omega) A3 R3 ((g3 (by simp)).trans hbx) ((r3 (.rdi, .bin .add .W64 (.load 0 544 8) (.bin .shl .W64 (.reg .r9) (.lit 4))) (by simp)).trans ?_) ((g3 (by simp)).trans h13)
      ((d3.regs .rsi (by simp)).trans ((d2.regs .rsi (by simp)).trans si1)) ((d3.regs .r9 (by simp)).trans e9) ((r3 (.rcx, .bin .shl .W64 (.reg .r9) (.lit 6)) (by simp)).trans ((ev_shl (j := 6) e9 (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))))
      ((r3 (.r8, .bin .shl .W64 (.reg .r8) (.lit 7)) (by simp)).trans ((ev_shl (j := 7) (show (Sym.reg .r8).eval env = _ from (d2.regs .r8 (by simp)).trans e81) (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))))
      ((r3 (.r12, .load 0 176 8) (by simp)).trans ((fa G.f144 (by decide) (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega)))) ((r3 (.r14, .load 0 728 8) (by simp)).trans ((fa G.f696 (by decide) (by decide)).trans (by rw [Nat.mul_zero])))
      (r3 (.r15, .lit 0) (by simp)) ((r3 (.rax, rowS) (by simp)).trans er) S3 fun s4 d4 S4 ↦ ?_
    · refine (congrArg₂ (BinOp.apply .add .W64) (fa G.f512 (by decide) (by decide)) (ev_shl (j := 4) e9 (by decide))).trans ?_
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show c * 2 ^ 4 = 16 * c by omega]
    have A4 := A3.next d4 (by simp [copyCh])
    obtain ⟨hr4, t4⟩ := A4.ctl
    have fb : ∀ {o : Nat} {v : BitVec 64}, FV x s1.data o v → (offL [] (32 + o) && decide (o ≤ 1880)) = true → (Sym.load 0 (32 + o) 8).eval (cx.env (fr x []) s4.data) = v := fun hf h2 ↦
      fv_eval A4 hr4 (((hf.did d2 hg hz hF h2).did d3 hg hz hF h2).did d4 hg hz oW h2) (by rw [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2)
    have en : nextU.eval (cx.env (fr x []) s4.data) = off h.usedP (8 * (i + 1)) := by
      refine (congrArg (BinOp.apply .add .W64 8#64) (fb f864 (by decide))).trans ?_
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
      show off (off _ _) 8 = _
      rw [offs]
      rfl
    have ee := fb (G.f544.did d1 hg hz hF (by decide)) (by decide)
    have cz : (SBool.cmp .eq .W64 nextU (.load 0 576 8)).eval (cx.env (fr x []) s4.data) = decide (i + 1 = h.used.length) := by
      simp only [SBool.eval, CmpOp.apply, low_W64]
      rw [en, ee]
      by_cases h0 : i + 1 = h.used.length
      · rw [h0]; simp
      · rw [decide_eq_false h0]
        refine beq_eq_false_iff_ne.2 fun he ↦ h0 ?_
        have he : h.usedP + BitVec.ofNat 64 (8 * (i + 1)) = h.usedP + BitVec.ofNat 64 (8 * h.used.length) := he
        have := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 he)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ul] at this
        omega
    have kc : colC (if i + 1 = h.used.length then 245 else 171) (!decide (i + 1 = h.used.length)) = true := by
      by_cases h0 : i + 1 = h.used.length
      · simp only [h0, ite_true, decide_true]; exact k5
      · simp only [h0, ite_false, decide_false]; exact k4
    refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr4 hg t4 (by simp) kc ?_ (by simp [cx]) (by simp [cx]) fun s5 d5 r5 _ _ _ ↦ ?_
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      rw [cz]
      cases decide (i + 1 = h.used.length) <;> decide
    have D : Did x (Host.addrOf (k + if i + 1 = h.used.length then 245 else 171)) colCh [(896, 904)] (InRange p (2048 * h.n)) st s5 := by
      have F1 : ∀ a : BitVec 64, False ∨ False → False := fun _ h ↦ h.elim id id
      have F2 : ∀ a : BitVec 64, False ∨ InRange p (2048 * h.n) a → InRange p (2048 * h.n) a := fun _ h ↦ h.elim (fun h ↦ h.elim) id
      have F3 : ∀ a : BitVec 64, InRange p (2048 * h.n) a ∨ False → InRange p (2048 * h.n) a := fun _ h ↦ h.elim id fun h ↦ h.elim
      have e : ∀ {pc : Int64} {ch : List Reg64} {W : BitVec 64 → Prop} {a b : MachineState}, Did x pc ch [] W a b → (ch.all fun r ↦ colCh.any (· == r)) = true → Did x pc colCh [(896, 904)] W a b := fun d h ↦ d.mono (fun _ hr ↦ mem_ch h hr) (by simp) fun _ h ↦ h
      have g1 := d1.mono (ch' := colCh) (L' := [(896, 904)]) (W' := fun _ ↦ False) (fun _ hr ↦ mem_ch (by decide) hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
      have g2 := (g1.trans (e d2 (by decide)) (W'' := fun _ ↦ False) F1).trans (e d3 (by decide)) (W'' := fun _ ↦ False) F1
      have g3 := (g2.trans (e d4 (by decide)) (W'' := InRange p (2048 * h.n)) F2).trans (e d5 (by decide)) (W'' := InRange p (2048 * h.n)) F3
      exact g3.mono (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
    have e152 : (Sym.load 0 184 8).eval (cx.env (fr x []) s4.data) = BitVec.ofNat 64 (32 * h.n) := fb (o := 152) (G.f152.did d1 hg hz hF (by decide)) (by decide)
    refine cont s5 D ((r5 (.rdi, .load 0 184 8) (by simp)).trans e152) ((r5 (.rdx, nextU) (by simp)).trans en) fun b hb c' hc' ⟨i', hi', he⟩ j hj ↦ ?_
    have hs : (∃ i' < i, h.used.getD i' 0 = c') ∨ c' = c := by
      rcases Nat.lt_or_ge i' i with h1 | h1
      · exact .inl ⟨i', h1, he⟩
      · obtain rfl : i' = i := by omega
        exact .inr (he.symm.trans hcd)
    exact (S4 b hb c' hc' hs j hj).agree fun o ho ↦ d5.own hg (by simp) ((sc_obj oP (by omega) hj hc').2.2 o ho) fun h ↦ h
  intro q
  induction q with
  | zero =>
    intro i st hi A hR G hbx h13 hdx hdi hS cont
    refine one i st (by omega) A hR G hbx h13 hdx hdi hS fun s d e1 _ S' ↦ ?_
    rw [ite_eq_left (by omega)] at d
    refine cont s d e1 fun b hb c hc hu ↦ S' b hb c hc ?_
    obtain ⟨i', hi', he⟩ := List.getElem_of_mem hu
    exact ⟨i', by omega, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, he]⟩
  | succ q ih =>
    intro i st hi A hR G hbx h13 hdx hdi hS cont
    refine one i st (by omega) A hR G hbx h13 hdx hdi hS fun s d e1 e2 S' ↦ ?_
    rw [ite_eq_right (by omega)] at d
    have hg := A.good
    have hz := A.fsz
    have hL : ∀ q ∈ [(896, 904)], q.2 ≤ x.fsz + 8 := by rw [hz]; decide
    refine ih (i + 1) s (by omega) (A.next d (by simp [colCh])) (fun a ha ↦ (d.read hg hL oW ha).trans (hR a ha)) ⟨G.f832.did d hg hz oW (by decide), G.f448.did d hg hz oW (by decide), G.f512.did d hg hz oW (by decide), G.f696.did d hg hz oW (by decide),
      G.f144.did d hg hz oW (by decide), G.f152.did d hg hz oW (by decide), G.f544.did d hg hz oW (by decide)⟩ ((d.regs _ (by simp [colCh])).trans hbx) ((d.regs _ (by simp [colCh])).trans h13) e2 e1 S' fun s2 d2 ↦ cont s2 ?_
    exact (d.trans d2 (W'' := InRange p (2048 * h.n)) fun _ h ↦ h.elim id id).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h

end

end ProverAsm.Bus.X64.Table.Exp
