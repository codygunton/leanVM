module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Limb
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
import ProverAsm.Heavy

/-!
# `slot_slices`' task: the sums as `F192`s, and their products with the high weight

- `rows_loop`: 16 passes that interleave the three limbs of the word buffer into 64 sums of 24 bytes (`sumB`).
- `mul_loop`: 64 passes, each adding to one unreduced sum of the slot the product of the high weight and a sum (`prodW`), or a stop if the high
  table has no such entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1 ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- Byte `o` of the 64 sums: byte `o % 8` of limb `o % 24 / 8` of sum `o / 24`. -/
def sumB (nibs : Nat → Nat → Nat → UInt8) (inp : Nat → UInt8) (o : Nat) : UInt8 :=
  wb nibs (colB inp) 32 (512 * (o % 24 / 8) + 8 * (o / 24) + o % 8)

/-- The first `n` bytes of the sums, at `a`. -/
def SumsAt (nibs : Nat → Nat → Nat → UInt8) (inp : Nat → UInt8) (a : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  ∀ o < n, d.get? (a + BitVec.ofNat 64 o) = some (sumB nibs inp o)

def rowS : SState :=
  ((initRo [0] [1056, 96]).withAlias (.reg .rax) 0 1024).withAlias (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 (-1736)

def rowF (q b : Nat) : Bit := (.load 0 (512 * (q % 3) + 8 * (q / 3)) 8, b)

/-- The start of a product's pass: the sum's 24 bytes, the high weight's, the high table's `Vec`, the unreduced sum's 48. -/
def mulS : SState :=
  ((((initRo [0, 1, 2] [24, 24, 24, 48]).withAlias (.reg .rdx) 0 16).withAlias (.reg .rax) 2 0).withAlias (.bin .add .W64 (.reg .r12) (.reg .rdi)) 3 0).withAlias
    (.bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8))) 1 0

/-! ## The product's words -/

/-- The six products of Karatsuba's rule, each a pair of sums of limbs: `mulT q` those of word `q` of the unreduced product. -/
def mulT (q : Nat) : List (List Nat) :=
  match q / 2 with
  | 0 => [[0], [1, 2], [1], [2]]
  | 1 => [[0], [1, 2], [0, 1]]
  | _ => [[0], [1], [0, 2]]

/-- The sum of the limbs `l` of `a`. -/
def limbs (a : Nat → BitVec 64) : List Nat → BitVec 64
  | [] => 0
  | [i] => a i
  | i :: l => a i ^^^ limbs a l

/-- **Word `q < 6` of the unreduced product** of the `F192`s of limbs `a` and `b`: the low or high halves of its products. -/
def prodW (a b : Nat → BitVec 64) (q : Nat) : BitVec 64 :=
  (mulT q).foldr (fun l acc ↦ BinOp.apply (if q % 2 = 0 then .clmul else .clmulhi) .W64 (limbs a l) (limbs b l) ^^^ acc) 0

/-- The terms of a sum. -/
def flat : Sym → List Sym
  | .bin .xor .W64 a b => flat a ++ flat b
  | s => [s]

/-- A sum of two loads, the lower first. -/
def sortX : Sym → Sym
  | .bin .xor .W64 (.load r o n) (.load r' o' n') => if o' < o then .bin .xor .W64 (.load r' o' n') (.load r o n) else .bin .xor .W64 (.load r o n) (.load r' o' n')
  | s => s

def canon : Sym → Sym
  | .bin .clmul .W64 a b => .bin .clmul .W64 (sortX a) (sortX b)
  | .bin .clmulhi .W64 a b => .bin .clmulhi .W64 (sortX a) (sortX b)
  | s => s

/-- The limbs' sum, symbolic. -/
def limbsS (r : Nat) : List Nat → Sym
  | [] => .lit 0
  | [i] => .load r (8 * i) 8
  | i :: l => .bin .xor .W64 (.load r (8 * i) 8) (limbsS r l)

def mulWS (q : Nat) : List Sym := .load 3 (8 * q) 8 :: (mulT q).map fun l ↦ .bin (if q % 2 = 0 then .clmul else .clmulhi) .W64 (limbsS 1 l) (limbsS 0 l)

/-- The check of a pass's stores. -/
def mulOk (ws : List Write) : Bool :=
  ws.all (fun w ↦ w.r != 3 || (w.n == 8 && w.off % 8 == 0)) && (List.range 6).all fun q ↦ match findWrite 3 (8 * q) ws with
    | some (v, 0) => ((flat v).map canon).isPerm (mulWS q)
    | _ => false

/-- The word of the bytes `f`. -/
def wordB (f : Nat → UInt8) : BitVec 64 := BitVec.ofNat 64 ((List.range 8).map fun i ↦ (f i).toNat * 256 ^ i).sum

end

sym_walk w414 := run code jt [414, 437] 414 rowS
sym_walk w454 := run code jt [454, 497, 585] 454 mulS
/-- The start of a pass, up to its bounds check: the high table's `Vec`. -/
@[expose] public def mulP : SState := (initRo [0] [24]).withAlias (.reg .rax) 0 0

sym_walk p454 := run code jt [585, 458] 454 mulP
sym_walk x585 := run code jt [] 585 frS

public section

theorem row_ok : wordsOk w414.S0.mem 1 96 rowF = true := by heavy_decide
theorem mul_ok : mulOk w454.S1.mem = true := by heavy_decide

section
variable [Kraken.Labels] {env : Env}

@[expose] def xsum (env : Env) (l : List Sym) : BitVec 64 := l.foldr (fun s acc ↦ s.eval env ^^^ acc) 0

theorem xsum_append (a b : List Sym) : xsum env (a ++ b) = xsum env a ^^^ xsum env b := by
  induction a with
  | nil => simp [xsum]
  | cons s a ih => simp only [xsum, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, BitVec.xor_assoc]

theorem flat_eval (s : Sym) : xsum env (flat s) = s.eval env := by
  fun_induction flat s with
  | case1 a b iha ihb => rw [xsum_append, iha, ihb]; simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
  | case2 s h => simp [xsum]

theorem sortX_eval (s : Sym) : (sortX s).eval env = s.eval env := by
  unfold sortX
  split
  · split
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; exact BitVec.xor_comm _ _
    · rfl
  · rfl

theorem canon_eval (s : Sym) : (canon s).eval env = s.eval env := by
  unfold canon
  split <;> simp only [Sym.eval, sortX_eval]

theorem xsum_perm {a b : List Sym} (h : a.Perm b) : xsum env a = xsum env b := by
  induction h with
  | nil => rfl
  | cons s _ ih => simp only [xsum, List.foldr_cons] at ih ⊢; rw [ih]
  | swap s t l => simp only [xsum, List.foldr_cons, ← BitVec.xor_assoc, BitVec.xor_comm (s.eval env)]
  | trans _ _ h h' => exact h.trans h'

theorem xsum_canon (l : List Sym) : xsum env (l.map canon) = xsum env l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [xsum, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih, canon_eval]

theorem limbsS_eval {r : Nat} {a : Nat → BitVec 64} (h : ∀ i < 3, env.load r (8 * i) 8 = a i) : ∀ l : List Nat, (∀ i ∈ l, i < 3) → (limbsS r l).eval env = limbs a l
  | [], _ => rfl
  | [i], hl => h i (hl i (List.mem_singleton.2 rfl))
  | i :: j :: l, hl => by
    show (Sym.bin .xor .W64 (.load r (8 * i) 8) (limbsS r (j :: l))).eval env = a i ^^^ limbs a (j :: l)
    rw [← limbsS_eval h (j :: l) fun u hu ↦ hl u (List.mem_cons_of_mem _ hu), ← h i (hl i List.mem_cons_self)]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- **A pass's stores**: word `q` of the unreduced sum, plus the product's. -/
theorem mul_word {ws : List Write} (h : mulOk ws = true) {a b : Nat → BitVec 64} (ha : ∀ i < 3, env.load 1 (8 * i) 8 = a i)
    (hb : ∀ i < 3, env.load 0 (8 * i) 8 = b i) {q : Nat} (hq : q < 6) : ∃ v, findWrite 3 (8 * q) ws = some (v, 0) ∧
      v.eval env = env.load 3 (8 * q) 8 ^^^ prodW a b q := by
  unfold mulOk at h
  rw [Bool.and_eq_true] at h
  have hq' := List.all_eq_true.1 h.2 q (List.mem_range.2 hq)
  split at hq'
  · next v hv =>
    refine ⟨v, hv, ?_⟩
    rw [← flat_eval, ← xsum_canon, xsum_perm (List.isPerm_iff.1 hq')]
    show env.load 3 (8 * q) 8 ^^^ xsum env _ = _
    congr 1
    have hT : ∀ l ∈ mulT q, ∀ i ∈ l, i < 3 := by
      have : ∀ q < 6, ∀ l ∈ mulT q, ∀ i ∈ l, i < 3 := by decide
      exact this q hq
    unfold prodW
    generalize mulT q = T at hT
    induction T with
    | nil => rfl
    | cons l T ih =>
      simp only [xsum, List.map_cons, List.foldr_cons] at ih ⊢
      rw [ih fun l hl ↦ hT l (List.mem_cons_of_mem _ hl)]
      simp only [Sym.eval, limbsS_eval ha l (hT l List.mem_cons_self), limbsS_eval hb l (hT l List.mem_cons_self)]
  · cases hq'

theorem load_wordB {r o : Nat} {a : BitVec 64} (hb : env.base r = a) {f : Nat → UInt8} (hm : ∀ j < 8, env.mem0.get? (a + BitVec.ofNat 64 (o + j)) = some (f j)) :
    env.load r o 8 = wordB f := by
  refine ld hb ⟨fun i hi ↦ by rw [add_off, hm i hi]; rfl, ?_⟩
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [add_off, hm i (List.mem_range.1 hi)]; rfl

omit [Kraken.Labels] in
theorem byteOf_xor (u v : BitVec 64) (i : Nat) : Sym.byteOf (u ^^^ v) i = Sym.byteOf u i ^^^ Sym.byteOf v i := by
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro b
  rw [UInt8.toNat_xor, Nat.testBit_xor]
  simp only [Sym.byteOf, UInt8.toNat_ofNat', BitVec.toNat_xor, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
  cases decide (b < 8) <;> simp

end

section
variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-! ## The rows -/

structure RowIn (x : Ctx) (bs : List (BitVec 64 × Nat)) (nibs : Nat → Nat → Nat → UInt8) (inp : Nat → UInt8) (st : MachineState) : Prop where
  rsp : rspOf st.data = x.B + 8#64
  fr : WinOk x bs st.data.dmem (x.B, 5384)
  wr : ∀ i < 5384, x.wr bs (x.B + BitVec.ofNat 64 i)
  words : WordsAt x nibs inp 1536 st.data.dmem

/-- The rows' loop after `j` passes, at directive `i`, from `s0`. -/
structure RowAt (x : Ctx) (k : Nat) (nibs : Nat → Nat → Nat → UInt8) (inp : Nat → UInt8) (s0 : MachineState) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  stp : Stp [.rax, .rcx] (InRange (x.B + BitVec.ofNat 64 1744) 1536) s0 st
  rax : reg st.data .rax = x.B + BitVec.ofNat 64 (1184 + 32 * j)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (12 * j)
  sums : SumsAt nibs inp (x.B + BitVec.ofNat 64 1744) (96 * j) st.data.dmem

omit [Host] in
theorem row_addr0 (b : BitVec 64) (j : Nat) : b + BitVec.ofNat 64 (1184 + 32 * j) = b + BitVec.ofNat 64 (160 + 32 * j) + BitVec.ofInt 64 1024 := by
  rw [show BitVec.ofInt 64 1024 = BitVec.ofNat 64 1024 by decide, add_off, show 160 + 32 * j + 1024 = 1184 + 32 * j by omega]

omit [Host] in
theorem row_addr1 (b : BitVec 64) (j : Nat) : b + 8#64 + BitVec.ofNat 64 (12 * j) * BitVec.ofNat 64 8 = b + BitVec.ofNat 64 (1744 + 96 * j) + BitVec.ofInt 64 (-1736) := by
  have e : BitVec.ofNat 64 (12 * j) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (96 * j) := by
    rw [← BitVec.ofNat_mul]; congr 1; omega
  rw [e, BitVec.ofNat_add, show BitVec.ofInt 64 (-1736) = 8#64 - BitVec.ofNat 64 1744 by decide]
  generalize BitVec.ofNat 64 1744 = y
  generalize BitVec.ofNat 64 (96 * j) = z
  bv_omega

theorem rows_step (hp : Placed code k) {nibs : Nat → Nat → Nat → UInt8} {inp : Nat → UInt8} {s0 : MachineState} (h0 : RowIn x bs nibs inp s0)
    {j : Nat} {st : MachineState} (hj : j < 16) (h : RowAt x k nibs inp s0 414 j st) :
    Eventually (x.tr bs) (fun st' ↦ if j + 1 = 16 then RowAt x k nibs inp s0 437 16 st' else RowAt x k nibs inp s0 414 (j + 1) st') st := by
  have hBn := h0.fr.noWrap
  unfold NoWrap at hBn
  simp only at hBn
  have hB := h0.fr.kept h.stp.kept
  have hW : Wins x bs st.data.dmem [(x.B + BitVec.ofNat 64 (160 + 32 * j), 1056), (x.B + BitVec.ofNat 64 (1744 + 96 * j), 96)] [0] := by
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hB.sub (by omega) (by decide)
      · exact hB.sub (by omega) (by decide)
    · match i, hi with
      | 0, _ => exact .inl (by decide)
      | 1, hi =>
        cases Option.some.inj hi
        refine .inr ⟨fun i hi ↦ by rw [add_off]; exact h0.wr _ (by have : i < 96 := hi; omega), fun u r' hu hr' ↦ ?_⟩
        match u, hr' with
        | 0, hr' =>
          cases Option.some.inj hr'
          refine .inr ?_
          rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]
          simp only
          omega
        | 1, _ => exact absurd rfl hu
        | u + 2, hr' => simp at hr'
  have hm : Match (wenv st.data [(x.B + BitVec.ofNat 64 (160 + 32 * j), 1056), (x.B + BitVec.ofNat 64 (1744 + 96 * j), 96)] [0]) rowS st.data := by
    have m0 : Match (wenv st.data [(x.B + BitVec.ofNat 64 (160 + 32 * j), 1056), (x.B + BitVec.ofNat 64 (1744 + 96 * j), 96)] [0]) (initRo [0] [1056, 96]) st.data :=
      match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (m0.withAlias (x := .reg .rax) (r := 0) (o := 1024) (h.rax.trans (row_addr0 _ _))).withAlias
      (x := .bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .rcx) (.lit 8))) (r := 1) (o := -1736) ?_
    show reg st.data .rsp + reg st.data .rcx * BitVec.ofNat 64 8 = _
    rw [show reg st.data .rsp = x.B + 8#64 from (h.stp.regs .rsp rfl).trans h0.rsp, h.rcx]
    exact row_addr1 _ _
  have fin : ∀ s' i, Match (wenv st.data [(x.B + BitVec.ofNat 64 (160 + 32 * j), 1056), (x.B + BitVec.ofNat 64 (1744 + 96 * j), 96)] [0]) w414.S0 s'.data →
      s'.pc = Host.addrOf (k + i) → RowAt x k nibs inp s0 i (j + 1) s' := fun s' i h1 h3 ↦ by
    have hs := hW.stp h1 (L := [.rax, .rcx]) (by decide +kernel) (r := 1) rfl (by decide +kernel)
    have hn := (hW.each (x.B + BitVec.ofNat 64 (1744 + 96 * j), 96) (by simp)).noWrap
    refine ⟨h3, h.stp.trans hs (by regs_sub) fun q hq ↦ hq.elim id fun hq ↦ ?_, ?_, ?_, fun o ho ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hn).1 hq).1 ((Sym.inRange_iff hn).1 hq).2
      have hu : u < 96 := hu
      rw [add_off, fr_in h0.fr.noWrap (by decide) (by omega)]
      omega
    · refine (h1.regs .rax (.bin .add .W64 (.lit 32) (.reg .rax)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 32 + reg st.data .rax = _
      rw [h.rax, BitVec.add_comm, add_off, show 1184 + 32 * j + 32 = 1184 + 32 * (j + 1) by omega]
    · refine (h1.regs .rcx (.bin .add .W64 (.lit 12) (.reg .rcx)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 12 + reg st.data .rcx = _
      rw [h.rcx, cnt_eq (n := 12 * (j + 1)) (by omega)]
    · by_cases hoj : o < 96 * j
      · rw [hs.same _ fun hq ↦ ?_]
        · exact h.sums o hoj
        · rw [add_off, fr_in h0.fr.noWrap (by omega) (by omega)] at hq
          omega
      · obtain ⟨y, hy, hb⟩ := written_bits h1 (r := 1) (a := x.B + BitVec.ofNat 64 (1744 + 96 * j)) (n := 96) rfl (by decide) row_ok (o := o - 96 * j) (by omega)
        rw [add_off, show 1744 + 96 * j + (o - 96 * j) = 1744 + o by omega, ← add_off] at hy
        rw [hy]
        refine congrArg some (u8_ext fun b hb' ↦ ?_)
        rw [hb b hb', rowF, load_bit (a := x.B + BitVec.ofNat 64 (160 + 32 * j)) rfl
          (f := fun u ↦ wb nibs (colB inp) 32 (32 * j + (512 * ((o - 96 * j) / 8 % 3) + 8 * ((o - 96 * j) / 8 / 3) + u))) (fun u hu ↦ ?_) (by omega),
          show (8 * ((o - 96 * j) % 8) + b) % 8 = b by omega, sumB,
          show 32 * j + (512 * ((o - 96 * j) / 8 % 3) + 8 * ((o - 96 * j) / 8 / 3) + (8 * ((o - 96 * j) % 8) + b) / 8) = 512 * (o % 24 / 8) + 8 * (o / 24) + o % 8 by omega]
        show st.data.dmem.get? _ = _
        rw [add_off, h.stp.same _ fun hq ↦ ?_, show 160 + 32 * j + (512 * ((o - 96 * j) / 8 % 3) + 8 * ((o - 96 * j) / 8 / 3) + u) =
          160 + (32 * j + (512 * ((o - 96 * j) / 8 % 3) + 8 * ((o - 96 * j) / 8 / 3) + u)) by omega]
        · exact h0.words _ (by omega)
        · rw [fr_in h0.fr.noWrap (by decide) (by omega)] at hq
          omega
  have cnd : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 12) (.reg .rcx)) (.lit 192))).eval
      (wenv st.data [(x.B + BitVec.ofNat 64 (160 + 32 * j), 1056), (x.B + BitVec.ofNat 64 (1744 + 96 * j), 96)] [0]) = b → (b = false ↔ j + 1 = 16) := fun b hb ↦ by
    have e : (Sym.bin .add .W64 (.lit 12) (.reg .rcx)).eval (wenv st.data [(x.B + BitVec.ofNat 64 (160 + 32 * j), 1056), (x.B + BitVec.ofNat 64 (1744 + 96 * j), 96)] [0]) =
        BitVec.ofNat 64 (12 * (j + 1)) := by
      show BitVec.ofNat 64 12 + reg st.data .rcx = _
      rw [h.rcx, cnt_eq (n := 12 * (j + 1)) (by omega)]
    rw [← hb]
    simp only [SBool.eval, CmpOp.apply, e, low_W64, Bool.not_eq_false', beq_iff_eq]
    exact ⟨fun h ↦ by have := ofNat_inj (by omega) (by decide) h; omega, fun h ↦ by rw [h]; rfl⟩
  refine hW.walk hp w414 (ret := 0) h.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun s' ⟨h1, c, h3⟩ ↦ .done _ ?_, fun s' ⟨h1, c, h3⟩ ↦ .done _ ?_, trivial⟩
  · have : ¬ j + 1 = 16 := fun e ↦ absurd ((cnd _ c.1).2 e) (by decide)
    rw [ite_eq_right this]
    exact fin s' _ h1 h3
  · have e := (cnd _ c.1).1 rfl
    rw [ite_eq_left e]
    exact e ▸ fin s' _ h1 h3

/-- **The 64 sums**, from the rows' loop's first head. -/
theorem rows_loop (hp : Placed code k) {nibs : Nat → Nat → Nat → UInt8} {inp : Nat → UInt8} {s0 : MachineState} (h0 : RowIn x bs nibs inp s0)
    (hpc : s0.pc = Host.addrOf (k + 414)) (hrax : reg s0.data .rax = x.B + BitVec.ofNat 64 1184) (hrcx : reg s0.data .rcx = 0) :
    Eventually (x.tr bs) (RowAt x k nibs inp s0 437 16) s0 :=
  iter (N := 16) (fun _ _ hj h ↦ rows_step hp h0 hj h) 15 0 s0 rfl ⟨hpc, .refl _, hrax, hrcx, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-! ## The products -/

/-- Limb `i` of entry `c` of a table of 24-byte elements of bytes `f`. -/
@[expose] def limbW (f : Nat → UInt8) (c i : Nat) : BitVec 64 := wordB fun u ↦ f (24 * c + 8 * i + u)

/-- **Byte `i` of what a task adds to its slot's 64 unreduced sums**: the products of the entry `c` of the high table and the sums. -/
@[expose] def prodB (hb : Nat → UInt8) (c : Nat) (sums : Nat → UInt8) (i : Nat) : UInt8 :=
  Sym.byteOf (prodW (limbW hb c) (limbW sums (i / 48)) (i % 48 / 8)) (i % 8)

/-- **What the products' loop reads and writes**: the sums in the frame; the high table, a `Vec` at `hv` of `hl` elements at `ha`; the slot's
64 unreduced sums at `ap`, the bytes `old`. -/
structure MulIn (x : Ctx) (bs : List (BitVec 64 × Nat)) (sums hb old : Nat → UInt8) (hv ha ap : BitVec 64) (hl c : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = x.B + 8#64
  fr : WinOk x bs st.data.dmem (x.B, 5384)
  rax : reg st.data .rax = hv
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  r12 : reg st.data .r12 = ap
  lt : c < 2 ^ 64
  hlt : hl < 2 ^ 64
  vec : WinOk x bs st.data.dmem (hv, 24)
  ptr : WordAt st.data.dmem (hv + BitVec.ofNat 64 8) 8 ha.toNat
  len : WordAt st.data.dmem (hv + BitVec.ofNat 64 16) 8 hl
  high : c < hl → WinOk x bs st.data.dmem (ha + BitVec.ofNat 64 (24 * c), 24) ∧ ∀ i < 24, st.data.dmem.get? (ha + BitVec.ofNat 64 (24 * c) + BitVec.ofNat 64 i) = some (hb (24 * c + i))
  sums : ∀ o < 1536, st.data.dmem.get? (x.B + BitVec.ofNat 64 (192 + o)) = some (sums o)
  acc : WinOk x bs st.data.dmem (ap, 3072)
  wr : ∀ i < 3072, x.wr bs (ap + BitVec.ofNat 64 i)
  val : ∀ i < 3072, st.data.dmem.get? (ap + BitVec.ofNat 64 i) = some (old i)
  off0 : ∀ i < 3072, ¬ InRange x.B 5384 (ap + BitVec.ofNat 64 i)
  off1 : ∀ i < 3072, ¬ InRange hv 24 (ap + BitVec.ofNat 64 i)
  off2 : c < hl → ∀ i < 3072, ¬ InRange (ha + BitVec.ofNat 64 (24 * c)) 24 (ap + BitVec.ofNat 64 i)

/-- The products' loop after `j` passes, at directive `i`, from `s0`. -/
structure MulAt (x : Ctx) (k : Nat) (sums hb old : Nat → UInt8) (ap : BitVec 64) (c : Nat) (s0 : MachineState) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  stp : Stp [.rcx, .rdx, .rsi, .rdi, .r8, .r9] (InRange ap 3072) s0 st
  rcx : reg st.data .rcx = BitVec.ofNat 64 (3072 - 48 * j)
  rdx : reg st.data .rdx = x.B + BitVec.ofNat 64 (208 + 24 * j)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (48 * j)
  acc : ∀ i < 3072, st.data.dmem.get? (ap + BitVec.ofNat 64 i) = some (old i ^^^ if i < 48 * j then prodB hb c sums i else 0)

omit [Host] in
theorem mul_addr (h c : BitVec 64) : h + (c + c * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = h + c * BitVec.ofNat 64 24 := by
  congr 1
  rw [show c + c * BitVec.ofNat 64 2 = c * BitVec.ofNat 64 3 by
    rw [show BitVec.ofNat 64 3 = 1#64 + BitVec.ofNat 64 2 by decide, BitVec.mul_add, BitVec.mul_one], BitVec.mul_assoc]
  rfl

omit [Host] in
/-- A word that the products' loop does not write. -/
theorem MulAt.word {n v o : Nat} {ap b : BitVec 64} {s0 st : MachineState} {L : List Reg64} (h : Stp L (InRange ap 3072) s0 st) (hap : NoWrap ap 3072)
    (hoff : ∀ i < 3072, ¬ InRange b n (ap + BitVec.ofNat 64 i)) (ho : o + 8 ≤ n) (hn : n < 2 ^ 64) (hw : WordAt s0.data.dmem (b + BitVec.ofNat 64 o) 8 v) :
    WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v := hw.of_agree fun i hi ↦ by
  rw [add_off]
  refine h.same _ fun hq ↦ ?_
  obtain ⟨u, hu, e⟩ := addr_of_range ((Sym.inRange_iff hap).1 hq).1 ((Sym.inRange_iff hap).1 hq).2
  exact hoff u hu (by rw [← e]; exact inRange_ofNat (by omega) (by omega))

/-- **A pass past the end of the high table** stops the run. -/
theorem mul_panic (hx : x.Ok) (hp : Placed code k) {sums hb old : Nat → UInt8} {hv ha ap : BitVec 64} {hl c : Nat} {s0 st : MachineState}
    (h0 : MulIn x bs sums hb old hv ha ap hl c s0) {j : Nat} (h : MulAt x k sums hb old ap c s0 454 j st) (hc : ¬ c < hl) : Eventually (x.tr bs) x.stp st := by
  have hW : Wins x bs st.data.dmem [(hv, 24)] [0] := ⟨fun r hr ↦ by cases List.mem_singleton.1 hr; exact h0.vec.kept h.stp.kept, fun i r hi ↦ .inl (by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp only [List.length_cons, List.length_nil] at this
    simp; omega)⟩
  have m0 : Match (wenv st.data [(hv, 24)] [0]) (initRo [0] [24]) st.data := match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial trivial
  have len := MulAt.word h.stp h0.acc.noWrap h0.off1 (o := 16) (by decide) (by decide) h0.len
  refine hW.walk hp p454 (ret := 0) h.pc (m0.withAlias (x := .reg .rax) (r := 0) (o := 0) (((h.stp.regs .rax rfl).trans h0.rax).trans (ptr0 _).symm))
    ⟨trivial, trivial, trivial⟩ ⟨fun s' ⟨h1, _, h3⟩ ↦ ?_, fun s' ⟨_, c1, _⟩ ↦ ?_, trivial⟩
  · exact hx.panic hp x585 (by simp [stopEntries]) h3 ((h1.regs .rsp (.reg .rsp) (by decide +kernel)).trans ((h.stp.regs .rsp rfl).trans h0.rsp))
      fun i hi ↦ h1.kept_ro hW.wf _ (h.stp.kept _ (h0.fr.mapped i hi))
  · exfalso
    have e2 : (Sym.load 0 16 8).eval (wenv st.data [(hv, 24)] [0]) = BitVec.ofNat 64 hl := ld rfl len
    have e1 : (Sym.reg .rbx).eval (wenv st.data [(hv, 24)] [0]) = BitVec.ofNat 64 c := (h.stp.regs .rbx rfl).trans h0.rbx
    have := c1.1
    simp only [SBool.eval, e1, e2, CmpOp.apply, low_W64, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0.lt, Nat.mod_eq_of_lt h0.hlt] at this
    simp at this
    omega

/-- **A pass of the products' loop.** -/
theorem mul_step (hp : Placed code k) {sums hb old : Nat → UInt8} {hv ha ap : BitVec 64} {hl c : Nat} {s0 st : MachineState}
    (h0 : MulIn x bs sums hb old hv ha ap hl c s0) (hc : c < hl) {j : Nat} (hj : j < 64) (h : MulAt x k sums hb old ap c s0 454 j st) :
    Eventually (x.tr bs) (fun st' ↦ if j + 1 = 64 then MulAt x k sums hb old ap c s0 497 64 st' else MulAt x k sums hb old ap c s0 454 (j + 1) st') st := by
  have hBn := h0.fr.noWrap
  have hAn := h0.acc.noWrap
  unfold NoWrap at hBn hAn
  simp only at hBn hAn
  have hB := h0.fr.kept h.stp.kept
  obtain ⟨hhw, hhv⟩ := h0.high hc
  have hHn := hhw.noWrap
  have acOff : ∀ {b : BitVec 64} {n : Nat}, (∀ i < 3072, ¬ InRange b n (ap + BitVec.ofNat 64 i)) → n < 2 ^ 64 → ∀ i < n, ¬ InRange ap 3072 (b + BitVec.ofNat 64 i) :=
    fun ho hn i hi hq ↦ by
      obtain ⟨u, hu, e⟩ := addr_of_range ((Sym.inRange_iff h0.acc.noWrap).1 hq).1 ((Sym.inRange_iff h0.acc.noWrap).1 hq).2
      exact ho u hu (by rw [← e]; exact inRange_ofNat hi (by omega))
  have ap48 : ∀ {b : BitVec 64} {n : Nat}, 0 < n → NoWrap b n → (∀ i < 3072, ¬ InRange b n (ap + BitVec.ofNat 64 i)) → Apart (ap + BitVec.ofNat 64 (48 * j)) 48 b n :=
    fun hn hb ho ↦ apart_of_off (by decide) hn (fun i hi ↦ by rw [add_off]; exact ho _ (by omega)) hb
  have hsn : NoWrap (x.B + BitVec.ofNat 64 (192 + 24 * j)) 24 := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have offS : ∀ i < 3072, ¬ InRange (x.B + BitVec.ofNat 64 (192 + 24 * j)) 24 (ap + BitVec.ofNat 64 i) := fun i hi hq ↦ by
    obtain ⟨u, hu, e⟩ := addr_of_range ((Sym.inRange_iff hsn).1 hq).1 ((Sym.inRange_iff hsn).1 hq).2
    exact h0.off0 i hi (by rw [e, add_off]; exact inRange_ofNat (by omega) (by decide))
  let rs : List (BitVec 64 × Nat) := [(x.B + BitVec.ofNat 64 (192 + 24 * j), 24), (ha + BitVec.ofNat 64 (24 * c), 24), (hv, 24), (ap + BitVec.ofNat 64 (48 * j), 48)]
  have hW : Wins x bs st.data.dmem rs [0, 1, 2] := by
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ ?_⟩
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hB.sub (by omega) (by decide)
      · exact hhw.kept h.stp.kept
      · exact h0.vec.kept h.stp.kept
      · exact (h0.acc.kept h.stp.kept).sub (by omega) (by decide)
    · match i, hi with
      | 0, _ => exact .inl (by decide)
      | 1, _ => exact .inl (by decide)
      | 2, _ => exact .inl (by decide)
      | 3, hi =>
        cases Option.some.inj hi
        refine .inr ⟨fun i hi ↦ by rw [add_off]; exact h0.wr _ (by have : i < 48 := hi; omega), fun u r' hu hr' ↦ ?_⟩
        match u, hr' with
        | 0, hr' => cases Option.some.inj hr'; exact ap48 (Nat.succ_pos _) hsn offS
        | 1, hr' => cases Option.some.inj hr'; exact ap48 (Nat.succ_pos _) hHn (h0.off2 hc)
        | 2, hr' => cases Option.some.inj hr'; exact ap48 (Nat.succ_pos _) h0.vec.noWrap h0.off1
        | 3, _ => exact absurd rfl hu
        | u + 4, hr' => simp [rs] at hr'
  have ptr := MulAt.word h.stp h0.acc.noWrap h0.off1 (o := 8) (by decide) (by decide) h0.ptr
  have len := MulAt.word h.stp h0.acc.noWrap h0.off1 (o := 16) (by decide) (by decide) h0.len
  have hm : Match (wenv st.data rs [0, 1, 2]) mulS st.data := by
    have m0 : Match (wenv st.data rs [0, 1, 2]) (initRo [0, 1, 2] [24, 24, 24, 48]) st.data :=
      match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial trivial trivial trivial
    have a0 : reg st.data .rdx = x.B + BitVec.ofNat 64 (192 + 24 * j) + BitVec.ofInt 64 16 := by
      rw [h.rdx, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide, add_off, show 192 + 24 * j + 16 = 208 + 24 * j by omega]
    have a1 : reg st.data .rax = hv + BitVec.ofInt 64 0 := ((h.stp.regs .rax rfl).trans h0.rax).trans (ptr0 _).symm
    have a2 : reg st.data .r12 + reg st.data .rdi = ap + BitVec.ofNat 64 (48 * j) + BitVec.ofInt 64 0 := by
      rw [h.rdi, (h.stp.regs .r12 rfl).trans h0.r12, ptr0]
    have a3 : (Sym.bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8))).eval
        (wenv st.data rs [0, 1, 2]) = ha + BitVec.ofNat 64 (24 * c) + BitVec.ofInt 64 0 := by
      have e1 : (Sym.load 2 8 8).eval (wenv st.data rs [0, 1, 2]) = ha := ldW rfl ptr
      have e2 : (Sym.reg .rbx).eval (wenv st.data rs [0, 1, 2]) = BitVec.ofNat 64 c := (h.stp.regs .rbx rfl).trans h0.rbx
      have e3 : ∀ a b : Sym, (Sym.bin .add .W64 a b).eval (wenv st.data rs [0, 1, 2]) = a.eval (wenv st.data rs [0, 1, 2]) + b.eval (wenv st.data rs [0, 1, 2]) :=
        fun _ _ ↦ by simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
      have e4 : ∀ a : Sym, ∀ n, (Sym.bin .mul .W64 a (.lit n)).eval (wenv st.data rs [0, 1, 2]) = a.eval (wenv st.data rs [0, 1, 2]) * BitVec.ofNat 64 n :=
        fun _ _ ↦ by simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [e3, e4, e3, e4, e1, e2, mul_addr, ptr0, ← BitVec.ofNat_mul, Nat.mul_comm c 24]
    exact (((m0.withAlias (x := .reg .rdx) (r := 0) (o := 16) a0).withAlias (x := .reg .rax) (r := 2) (o := 0) a1).withAlias
      (x := .bin .add .W64 (.reg .r12) (.reg .rdi)) (r := 3) (o := 0) a2).withAlias (r := 1) (o := 0) a3
  have la : ∀ i < 3, (wenv st.data rs [0, 1, 2]).load 1 (8 * i) 8 = limbW hb c i := fun i hi ↦ load_wordB (a := ha + BitVec.ofNat 64 (24 * c)) rfl fun u hu ↦ by
    show st.data.dmem.get? _ = _
    rw [h.stp.same _ (acOff (h0.off2 hc) (by decide) _ (by omega)), hhv _ (by omega), Nat.add_assoc]
  have lb : ∀ i < 3, (wenv st.data rs [0, 1, 2]).load 0 (8 * i) 8 = limbW sums j i := fun i hi ↦
    load_wordB (a := x.B + BitVec.ofNat 64 (192 + 24 * j)) rfl fun u hu ↦ by
      show st.data.dmem.get? _ = _
      rw [h.stp.same _ (acOff offS (by decide) _ (by omega)), add_off, show 192 + 24 * j + (8 * i + u) = 192 + (24 * j + 8 * i + u) by omega]
      exact h0.sums _ (by omega)
  have fin : ∀ s' i, Match (wenv st.data rs [0, 1, 2]) w454.S1 s'.data → s'.pc = Host.addrOf (k + i) → MulAt x k sums hb old ap c s0 i (j + 1) s' := fun s' i h1 h3 ↦ by
    have hs := hW.stp h1 (L := [.rcx, .rdx, .rsi, .rdi, .r8, .r9]) (by decide +kernel) (r := 3) rfl (by decide +kernel)
    have hn : NoWrap (ap + BitVec.ofNat 64 (48 * j)) 48 := (hW.each (ap + BitVec.ofNat 64 (48 * j), 48) (by simp [rs])).noWrap
    refine ⟨h3, h.stp.trans hs (by regs_sub) fun q hq ↦ hq.elim id fun hq ↦ ?_, ?_, ?_, ?_, fun i hi ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hn).1 hq).1 ((Sym.inRange_iff hn).1 hq).2
      rw [add_off]
      exact inRange_ofNat (by omega) (by decide)
    · refine (h1.regs .rcx (.bin .add .W64 (.lit 18446744073709551568) (.reg .rcx)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 18446744073709551568 + reg st.data .rcx = _
      rw [h.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · refine (h1.regs .rdx (.bin .add .W64 (.lit 24) (.reg .rdx)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 24 + reg st.data .rdx = _
      rw [h.rdx, BitVec.add_comm, add_off, show 208 + 24 * j + 24 = 208 + 24 * (j + 1) by omega]
    · refine (h1.regs .rdi (.bin .add .W64 (.lit 48) (.reg .rdi)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 48 + reg st.data .rdi = _
      rw [h.rdi, cnt_eq (n := 48 * (j + 1)) (by omega)]
    · by_cases hin : 48 * j ≤ i ∧ i < 48 * (j + 1)
      · obtain ⟨u, rfl⟩ : ∃ u, i = 48 * j + u := ⟨i - 48 * j, by omega⟩
        have hu : u < 48 := by omega
        obtain ⟨v, hv, he⟩ := mul_word mul_ok la lb (q := u / 8) (by omega)
        have hw : ∀ w ∈ w454.S1.mem, w.r = 3 → w.n = 8 ∧ w.off % 8 = 0 := fun w hw e ↦ by
          have := mul_ok
          unfold mulOk at this
          rw [Bool.and_eq_true] at this
          have := List.all_eq_true.1 this.1 w hw
          simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at this
          exact this.resolve_left fun h ↦ h e
        have hb1 := h1.mem 3 (ap + BitVec.ofNat 64 (48 * j)) 48 rfl u hu
        rw [memByte, show u = 8 * (u / 8) + u % 8 by omega, findWrite_word (Nat.mod_lt _ (by decide)) hw, hv, ← show u = 8 * (u / 8) + u % 8 by omega, add_off] at hb1
        simp only [Option.map_some, Nat.zero_add] at hb1
        rw [hb1, he, byteOf_xor]
        have old' := h.acc (48 * j + u) hi
        rw [ite_eq_right (by omega)] at old'
        have hl := byteOf_load (env := wenv st.data rs [0, 1, 2]) (r := 3) (off := 8 * (u / 8)) (n := 8) (t := u % 8) (by omega) (by decide)
        have hb0 : (wenv st.data rs [0, 1, 2]).mem0.get? ((wenv st.data rs [0, 1, 2]).base 3 + BitVec.ofNat 64 (8 * (u / 8) + u % 8)) = some (old (48 * j + u)) := by
          show st.data.dmem.get? (ap + BitVec.ofNat 64 (48 * j) + _) = _
          rw [show 8 * (u / 8) + u % 8 = u by omega, add_off, old']
          simp
        rw [hb0, Option.getD_some] at hl
        rw [hl, ite_eq_left (by omega), prodB, show (48 * j + u) / 48 = j by omega, show (48 * j + u) % 48 / 8 = u / 8 by omega, show (48 * j + u) % 8 = u % 8 by omega]
      · rw [hs.same _ fun hq ↦ ?_, h.acc i hi]
        · by_cases h2 : i < 48 * j
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]
        · have := (Sym.inRange_iff hn).1 hq
          rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at this
          omega
  have cnd : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551568) (.reg .rcx)) (.lit 0))).eval (wenv st.data rs [0, 1, 2]) = b →
      (b = false ↔ j + 1 = 64) := fun b hb ↦ by
    have e : (Sym.bin .add .W64 (.lit 18446744073709551568) (.reg .rcx)).eval (wenv st.data rs [0, 1, 2]) = BitVec.ofNat 64 (3072 - 48 * (j + 1)) := by
      show BitVec.ofNat 64 18446744073709551568 + reg st.data .rcx = _
      rw [h.rcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [← hb]
    simp only [SBool.eval, CmpOp.apply, e, low_W64, Bool.not_eq_false', beq_iff_eq]
    exact ⟨fun h ↦ by have := ofNat_inj (by omega) (by decide) h; omega, fun h ↦ by rw [h]; rfl⟩
  refine hW.walk hp w454 (ret := 0) h.pc hm ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s' ⟨_, c1, _⟩ ↦ ?_, fun s' ⟨h1, c, h3⟩ ↦ .done _ ?_, fun s' ⟨h1, c, h3⟩ ↦ .done _ ?_, trivial⟩
  · exfalso
    have e2 : (Sym.load 2 16 8).eval (wenv st.data rs [0, 1, 2]) = BitVec.ofNat 64 hl := ld rfl len
    have e1 : (Sym.reg .rbx).eval (wenv st.data rs [0, 1, 2]) = BitVec.ofNat 64 c := (h.stp.regs .rbx rfl).trans h0.rbx
    have := c1.1
    simp only [SBool.eval, e1, e2, CmpOp.apply, low_W64, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0.lt, Nat.mod_eq_of_lt h0.hlt] at this
    simp at this
    omega
  · have : ¬ j + 1 = 64 := fun e ↦ absurd ((cnd _ c.1).2 e) (by decide)
    rw [ite_eq_right this]
    exact fin s' _ h1 h3
  · have e := (cnd _ c.1).1 rfl
    rw [ite_eq_left e]
    exact e ▸ fin s' _ h1 h3

/-- **The products' loop**, or a stop. -/
theorem mul_loop (hx : x.Ok) (hp : Placed code k) {sums hb old : Nat → UInt8} {hv ha ap : BitVec 64} {hl c : Nat} {s0 : MachineState}
    (h0 : MulIn x bs sums hb old hv ha ap hl c s0) (hpc : s0.pc = Host.addrOf (k + 454)) (hrcx : reg s0.data .rcx = BitVec.ofNat 64 3072)
    (hrdx : reg s0.data .rdx = x.B + BitVec.ofNat 64 208) (hrdi : reg s0.data .rdi = 0) :
    Eventually (x.tr bs) (fun st ↦ x.stp st ∨ MulAt x k sums hb old ap c s0 497 64 st) s0 := by
  have h1 : MulAt x k sums hb old ap c s0 454 0 s0 := ⟨hpc, .refl _, hrcx, hrdx, hrdi, fun i hi ↦ by rw [h0.val i hi]; simp⟩
  by_cases hc : c < hl
  · exact Eventually.monoR (iter (N := 64) (fun _ _ hj h ↦ mul_step hp h0 hc hj h) 63 0 s0 rfl h1) fun _ h ↦ .inr h
  · exact Eventually.monoR (mul_panic hx hp h0 h1 hc) fun _ h ↦ .inl h

end

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
