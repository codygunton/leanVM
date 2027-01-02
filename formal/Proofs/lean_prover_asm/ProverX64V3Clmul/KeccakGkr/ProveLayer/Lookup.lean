module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Eval
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
import ProverAsm.Heavy

/-!
# `skip_sums`' evaluation of the totals (x86-64)

`look_turn`: one mixed point's turn (`2863` to `2863` or `2911`): the `56` bytes of the point's seven words looked up
in the tables of `PolyEval::new(s, 56)` and added, the element written at the point's ternary index.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers ProverAsm.FieldE
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.Trace (writesIn eval_load)

set_option Elab.async false

@[expose] public section

/-- The loop's cuts. -/
abbrev lkCuts : List Nat := [2863, 2911] ++ coldCuts

/-- Byte `j` of a sum's words, as the code reads it; three times it, the table's index. -/
def lkZ (j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (.load 2 (8 * (j / 8)) 8) (.lit (256 * (j / 32) + 8 * (j % 8))))
def lkI (j : Nat) : Sym := .bin .add .W64 (lkZ j) (.bin .mul .W64 (lkZ j) (.lit 2))
/-- Three times the point's ternary index. -/
def lkP : Sym := .bin .add .W64 (.load 3 0 8) (.bin .mul .W64 (.load 3 0 8) (.lit 2))
/-- Limb `t` of table `j`'s entry, and the sum of the first `n`. -/
def lkL (t j : Nat) : Sym := .loadx 1 (6144 * j + 8 * t) (.bin .mul .W64 (lkI j) (.lit 8)) 8
def lkS (t : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (lkS t j) (lkL t j)

/-- A turn's regions past the frame: the tables, the sum's words, the point's index, the element. -/
def lkB : SState := gS "free" [74480, 344064, 56, 8, 24] [0, 1, 2, 3] [fr16, (.rdx, .lit 56), (.rsi, .lit 344064)] []
  [(.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .r9) (.lit 8)), 3, -11472),
   (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r9) (.lit 56)), 2, 0),
   (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 lkP (.lit 8)), 4, 0)]
def lkA : SState := ((List.range 56).foldl (fun S j ↦ S.withBound (lkI j) 766) lkB).withKnownBytes 0 48 8 (.ptr 1 16)

/-- The index is one of the `81` ternary points; the loop goes on. -/
abbrev lkIn : SBool := .or (.cmp .ult .W64 (.load 3 0 8) (.lit 80)) (.cmp .eq .W64 (.load 3 0 8) (.lit 80))
abbrev lkGo : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .r9) (.lit 1)) (.lit 65))

def okLK (lf : Leaf) : Bool :=
  decide ((lkIn, false) ∈ lf.conds) && decide (lf.stop = .at 10448) ||
    (writesIn [4] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR [.rbp, .rbx, .r13] lf.S &&
      decide (lf.S.reg .r9 = some (.bin .add .W64 (.reg .r9) (.lit 1))) && decide (lf.S.reg .rdx = some (.lit 56)) &&
      decide (lf.S.reg .rsi = some (.lit 344064)) && (List.range 3).all (fun t ↦ wroteAt 4 (8 * t) 8 (lkS t 56) lf.S.mem) &&
      ((decide (lf.stop = .at 2863) && decide ((lkGo, true) ∈ lf.conds)) ||
        (decide (lf.stop = .at 2911) && decide ((lkGo, false) ∈ lf.conds))))

end

public section

sym_walk kmLK := run code jumpTargets lkCuts 2863 lkA

theorem okLK_run : ∃ lv, run code jumpTargets lkCuts 2863 lkA = some lv ∧ lv.all okLK = true :=
  ⟨_, kmLK, by heavy_decide⟩

/-! ## The values -/

theorem toE_zero : (⟨0, 0, 0⟩ : F192).toE = 0 := by
  have h := toE_add ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
  exact left_eq_add.mp h

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem zext8_toNat (x : BitVec 64) : ((UnOp.zext .W8).apply .W32 x).toNat = x.toNat % 256 := by
  simp only [UnOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  simp [BitVec.toNat_setWidth]
  omega

omit [Kraken.Labels] in
theorem shr_lit (x : BitVec 64) {j : Nat} (hj : j < 56) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 (256 * (j / 32) + 8 * (j % 8))) = x >>> (8 * (j % 8)) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 (256 * (j / 32) + 8 * (j % 8))) = 8 * (j % 8) :=
    (by decide : ∀ j < 56, shiftCount .W64 (BitVec.ofNat 64 (256 * (j / 32) + 8 * (j % 8))) = 8 * (j % 8)) j hj
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, hc]
  rfl

omit [Kraken.Labels] in
/-- Three times a byte, as the code computes it. -/
theorem tri_toNat {a : BitVec 64} (h : a.toNat < 256) :
    (BinOp.apply .add .W64 a (BinOp.apply .mul .W64 a (BitVec.ofNat 64 2))).toNat = 3 * a.toNat ∧
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 a (BinOp.apply .mul .W64 a (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)).toNat =
      24 * a.toNat := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The byte `j` of the words `v`. -/
theorem lkZ_val {env : Env} {v : ℕ → BitVec 64} (hv : ∀ t < 7, env.load 2 (8 * t) 8 = v t) {j : Nat} (hj : j < 56) :
    ((lkZ j).eval env).toNat = (v (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff := by
  show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 (env.load 2 (8 * (j / 8)) 8) _)).toNat = _
  rw [zext8_toNat, hv _ (by omega), show (Sym.lit (256 * (j / 32) + 8 * (j % 8))).eval env = BitVec.ofNat 64 _ from rfl, shr_lit _ hj]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

/-- **The sum of the first `n` entries** is the model's. -/
theorem lkS_val {env : Env} {v : ℕ → BitVec 64} {s : F192} (hv : ∀ t < 7, env.load 2 (8 * t) 8 = v t)
    (ht : TabAt env.mem0 (env.base 1) s) : ∀ n ≤ 56, ∃ e : F192, (lkS 0 n).eval env = e.c0 ∧ (lkS 1 n).eval env = e.c1 ∧
      (lkS 2 n).eval env = e.c2 ∧ e.toE = (List.range n).foldl (fun acc k ↦
        acc + ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new s.toE 56 k ((v (k / 8) >>> (8 * (k % 8))).toNat &&& 0xff)) 0 := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨⟨0, 0, 0⟩, rfl, rfl, rfl, toE_zero⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, h0, h1, h2, he⟩ := ih (by omega)
    have hz := lkZ_val hv (j := n) (by omega)
    set b := (v (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff with hb
    have hb256 : b < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have hidx : ((Sym.bin .mul .W64 (lkI n) (.lit 8)).eval env).toNat = 24 * b := by
      rw [← hz]; exact (tri_toNat (by rw [hz]; exact hb256)).2
    obtain ⟨x, ⟨x0, x1, x2⟩, hx⟩ := ht n (by omega) b hb256
    have hl : ∀ {t : Nat} {w : BitVec 64}, KeccakF.WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 (6144 * n + 24 * b + 8 * t)) w →
        (lkL t n).eval env = w := fun {t w} h ↦ by
      show env.load 1 (6144 * n + 8 * t + ((Sym.bin .mul .W64 (lkI n) (.lit 8)).eval env).toNat) 8 = w
      rw [hidx, show 6144 * n + 8 * t + 24 * b = 6144 * n + 24 * b + 8 * t by omega]
      exact KeccakF.load_of_wordAt h
    have hxor : ∀ a b : BitVec 64, BinOp.apply .xor .W64 a b = a ^^^ b := fun a b ↦ by
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat] at x1
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat] at x2
    refine ⟨e.add x, ?_, ?_, ?_, ?_⟩
    · show BinOp.apply .xor .W64 ((lkS 0 n).eval env) ((lkL 0 n).eval env) = _
      rw [hxor, h0, hl (t := 0) x0]; rfl
    · show BinOp.apply .xor .W64 ((lkS 1 n).eval env) ((lkL 1 n).eval env) = _
      rw [hxor, h1, hl (t := 1) x1]; rfl
    · show BinOp.apply .xor .W64 ((lkS 2 n).eval env) ((lkL 2 n).eval env) = _
      rw [hxor, h2, hl (t := 2) x2]; rfl
    · rw [toE_add, he, hx, List.range_succ, List.foldl_append]; rfl

/-- The bounds of the table's indices. -/
theorem lk_bounds {env : Env} {v : ℕ → BitVec 64} {m : MachineData} (hv : ∀ t < 7, env.load 2 (8 * t) 8 = v t)
    {S : SState} (h : Match env S m) : ∀ {l : List Nat}, (∀ j ∈ l, j < 56) →
    Match env (l.foldl (fun S j ↦ S.withBound (lkI j) 766) S) m := by
  intro l
  induction l generalizing S with
  | nil => exact fun _ ↦ h
  | cons j l ih =>
    refine fun hl ↦ ih (h.withBound ?_) fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    have hz := lkZ_val hv (hl j List.mem_cons_self)
    have hb : (v (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have := (tri_toNat (a := (lkZ j).eval env) (by rw [hz]; exact hb)).1
    show (BinOp.apply .add .W64 ((lkZ j).eval env) (BinOp.apply .mul .W64 ((lkZ j).eval env) (BitVec.ofNat 64 2))).toNat < 766
    rw [this, hz]; omega

omit [Kraken.Labels] in
/-- An environment with one writable region, apart from the others. -/
theorem wf_one {env : Env} (w : Nat) (hall : ∀ e ∈ env.regions, Mapped env.mem0 e.1 e.2 ∧ NoWrap e.1 e.2)
    (hro : ∀ i < env.regions.length, i ≠ w → i ∈ env.roRegions) {W : BitVec 64 × Nat} (hw : env.regions[w]? = some W)
    (hap : ∀ i b n, i ≠ w → env.regions[i]? = some (b, n) → Apart W.1 W.2 b n) : env.WFRo := by
  refine ⟨fun r b n h ↦ (hall _ (List.mem_of_getElem? h)).2, fun r b n h ↦ (hall _ (List.mem_of_getElem? h)).1,
    fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  obtain rfl : r = w := by
    by_contra h0
    exact hr (hro r (List.getElem?_eq_some_iff.mp h).1 h0)
  rw [hw] at h; cases h
  exact hap r' b' n' (Ne.symm hne) h'

end

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 : MachineData} {σ : RtState}

/-- **One point's turn**: the tables `B` and the totals `Q` among the caller's bytes, the point's index `p` in the
frame, the sums' buffer `Z` a live block off them. -/
theorem look_turn (hp : Placed code k) {B Q Z : BitVec 64} {s : F192} {v : ℕ → ℕ → BitVec 64} {i p : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 2863)) (L : LSt c 16 X dr m0 σ st.data)
    (hBX : ∀ q, InRange B 344064 q → X q) (hBN : NoWrap B 344064) (hB : TabAt st.data.dmem B s)
    (hQX : ∀ q, InRange Q 3640 q → X q) (hQN : NoWrap Q 3640) (hQ : QAt st.data.dmem Q v)
    (hZl : (Z, 1944) ∈ σ.live) (hZo : ∀ q, InRange Z 1944 q → ¬ X q ∧ ¬ skipK.Stk c q) (hi : i < 65) (hp81 : p < 81)
    (hw : WordAt st.data.dmem (c.base + BitVec.ofNat 64 (11488 + 8 * i)) 8 p)
    (h48 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 48) 8 (B + BitVec.ofNat 64 16).toNat)
    (h9 : reg st.data .r9 = BitVec.ofNat 64 i) (hdx : reg st.data .rdx = 56#64) (hsi : reg st.data .rsi = 344064#64)
    (h13 : reg st.data .r13 = Q) (hbx : reg st.data .rbx = Z) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = if i + 1 = 65 then Host.addrOf (k + 2911) else Host.addrOf (k + 2863)) ∧ LSt c 16 X dr m0 σ st'.data ∧
      (∃ e, F192At st'.data.dmem (Z + BitVec.ofNat 64 (24 * p)) e ∧
        e.toE = ProverAsm.Model.KeccakGkr.Clmul.PolyEval.eval (ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new s.toE 56) 56 (v i)) ∧
      (∀ q, ¬ InRange (Z + BitVec.ofNat 64 (24 * p)) 24 q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      reg st'.data .r9 = BitVec.ofNat 64 (i + 1) ∧ reg st'.data .rdx = 56#64 ∧ reg st'.data .rsi = 344064#64 ∧
      reg st'.data .r13 = Q ∧ reg st'.data .rbx = Z) st := by
  obtain ⟨hZM, hZN, -, -⟩ := L.live hZl
  have hZN' : Z.toNat + 1944 ≤ 2 ^ 64 := hZN
  have hQN' : Q.toNat + 3640 ≤ 2 ^ 64 := hQN
  have hf := L.fr
  have hfN : c.base.toNat + 74480 ≤ 2 ^ 64 := hf.frame_nw
  have hfG : "free" ∈ runtimeSyms := by decide
  obtain ⟨⟨-, hgM, hgN, hgO⟩, hgW⟩ := L.regGot hfG
  have hZin : ∀ q, InRange (Z + BitVec.ofNat 64 (24 * p)) 24 q → InRange Z 1944 q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hq
    rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
  have hQin : ∀ q, InRange (Q + BitVec.ofNat 64 (56 * i)) 56 q → InRange Q 3640 q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hq
    rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
  let rs : List (BitVec 64 × Nat) := [(B, 344064), (Q + BitVec.ofNat 64 (56 * i), 56), (c.base + BitVec.ofNat 64 (11488 + 8 * i), 8),
    (Z + BitVec.ofNat 64 (24 * p), 24)]
  let env : Env := LEnv st.data c (rs ++ [(gotAddr "free", 8)]) [5, 0, 1, 2, 3] 0
  have hZpN : NoWrap (Z + BitVec.ofNat 64 (24 * p)) 24 := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hQpN : NoWrap (Q + BitVec.ofNat 64 (56 * i)) 56 := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hwN : NoWrap (c.base + BitVec.ofNat 64 (11488 + 8 * i)) 8 := by
    unfold NoWrap; rw [hf.base_add (show _ < 74480 by omega)]; omega
  have hregs : env.regions = [(c.base, 74480), (B, 344064), (Q + BitVec.ofNat 64 (56 * i), 56),
    (c.base + BitVec.ofNat 64 (11488 + 8 * i), 8), (Z + BitVec.ofNat 64 (24 * p), 24), (gotAddr "free", 8)] := rfl
  have hwf : env.WFRo := by
    refine wf_one 4 (W := (Z + BitVec.ofNat 64 (24 * p), 24)) (fun e he ↦ ?_) (fun j hj h4 ↦ ?_) rfl fun j b n h4 hj ↦ ?_
    · rw [hregs] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun j hj ↦ (L.frameAt hj).1, hfN⟩
      · exact ⟨fun j hj ↦ (L.keep _ (hBX _ (inRange_of_lt _ hj))).2.1, hBN⟩
      · exact ⟨fun j hj ↦ (L.keep _ (hQX _ (hQin _ (inRange_of_lt _ hj)))).2.1, hQpN⟩
      · exact ⟨hw.1, hwN⟩
      · exact ⟨fun j hj ↦ (L.live_byte hZl (hZin _ (inRange_of_lt _ hj))).1, hZpN⟩
      · exact ⟨hgM, hgN⟩
    · have : j < 6 := hj
      show j ∈ [5, 0, 1, 2, 3]
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · have hj6 : j < 6 := (List.getElem?_eq_some_iff.mp hj).1
      have hoff : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n → (∀ q, InRange a n q → X q ∨ skipK.Stk c q ∨ ¬ GotApart q 1) →
          Apart (Z + BitVec.ofNat 64 (24 * p)) 24 a n := fun ha hn h ↦
        apart_of_off ha hZpN hn (by decide) fun q hq hin ↦ by
          have hz := hZin q hin
          rcases h q hq with h | h | h
          · exact (hZo q hz).1 h
          · exact (hZo q hz).2 h
          · exact h (L.live_byte hZl hz).2.2
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl <;> cases hj
      · exact hoff hfN (by decide) fun q hq ↦ .inr (.inl (hf.frame_stk hq))
      · exact hoff hBN (by decide) fun q hq ↦ .inl (hBX q hq)
      · exact hoff hQpN (by decide) fun q hq ↦ .inl (hQX q (hQin q hq))
      · exact hoff hwN (by decide) fun q hq ↦ .inr (.inl (by
          obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hq
          rw [add_add_ofNat]; exact hf.frame_stack (show _ < 74480 by omega)))
      · exact hoff hgN (by decide) fun q hq ↦ .inr (.inr fun h ↦ by
          obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hq
          exact gotApart_ne h hfG hj rfl)
  have hadd : ∀ a b : BitVec 64, BinOp.apply .add .W64 a b = a + b := fun a b ↦ by
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
  have hmul : ∀ a b : BitVec 64, BinOp.apply .mul .W64 a b = a * b := fun a b ↦ by
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
  have hl3 : env.load 3 0 8 = BitVec.ofNat 64 p := by
    refine (eval_load (r := 3) (v := p) ?_).trans ?_
    · show WordAt _ (c.base + BitVec.ofNat 64 (11488 + 8 * i) + BitVec.ofNat 64 0) 8 p
      rw [add_add_ofNat]; exact hw
    · rfl
  have hrow : ∀ t < 7, env.load 2 (8 * t) 8 = v i t := fun t ht ↦
    eval_load64 (r := 2) (show WordAt st.data.dmem (Q + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 (8 * t)) 8 _ by
      rw [add_add_ofNat]; exact hQ i hi t ht)
  have hm0 : Match env lkB st.data := by
    refine gS_match (rs := rs) (ss := [344064, 56, 8, 24]) (ro := [0, 1, 2, 3]) ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl
      ⟨L.rsp, hdx, hsi, trivial⟩ trivial ⟨?_, ?_, ?_, trivial⟩ hgW
    · show BinOp.apply .add .W64 (c.base + BitVec.ofInt 64 16) (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 8)) =
        c.base + BitVec.ofNat 64 (11488 + 8 * i) + BitVec.ofInt 64 (-11472)
      rw [hadd, hmul, h9]
      bv_omega
    · show BinOp.apply .add .W64 (reg st.data .r13) (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 56)) =
        Q + BitVec.ofNat 64 (56 * i) + BitVec.ofInt 64 0
      rw [hadd, hmul, h9, h13]
      bv_omega
    · show BinOp.apply .add .W64 (reg st.data .rbx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.load 3 0 8)
        (BinOp.apply .mul .W64 (env.load 3 0 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
        Z + BitVec.ofNat 64 (24 * p) + BitVec.ofInt 64 0
      rw [hl3, hadd, hmul, hadd, hmul, hbx]
      bv_omega
  have hm : Match env lkA st.data := by
    refine (lk_bounds hrow hm0 fun j hj ↦ List.mem_range.mp hj).withKnownBytes (r := 0) (off := 48) (n := 8) (v := .ptr 1 16) fun j hj ↦ ?_
    have h := WordAt.byte h48 hj
    rw [add_add_ofNat] at h
    exact h.trans (by rw [Sym.byteOf, Nat.pow_mul]; rfl)
  obtain ⟨lv, hwk, hall⟩ := okLK_run
  refine walk_cases hp hwk hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okLK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | ⟨-, h | h⟩
    · rw [h.2]; trivial
    · rw [h.1]; trivial
    · rw [h.1]; trivial
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okLK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  have hin : lkIn.eval env = true := by
    show (CmpOp.apply .ult .W64 (env.load 3 0 8) (BitVec.ofNat 64 80) || CmpOp.apply .eq .W64 (env.load 3 0 8) (BitVec.ofNat 64 80)) = true
    rw [hl3, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp only [CmpOp.apply, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat, Bool.or_eq_true,
      decide_eq_true_eq]
    omega
  rcases hl with ⟨hc, -⟩ | ⟨⟨⟨⟨⟨⟨⟨hwi, hsp⟩, hkr⟩, hr9⟩, hrdx⟩, hrsi⟩, hws⟩, hst⟩
  · exact absurd (hin.symm.trans (mem_of_allOf hcs hc)) (by decide)
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  have hout : ∀ q, ¬ InRange (Z + BitVec.ofNat 64 (24 * p)) 24 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    ProverX64V3Clmul.Trace.get?_of_unwritten hm1 hwf hwi fun r hr b sz hb' h ↦ by
      rw [List.mem_singleton] at hr; subst hr
      cases (show some (Z + BitVec.ofNat 64 (24 * p), 24) = some (b, sz) from hb'); exact hq h
  have L1 : LSt c 16 X dr m0 σ st1.data :=
    L.writesD (D := InRange Z 1944) (fun _ h ↦ h) (hm1.regs .rsp _ hsp) (hm1.df.trans L.df) (kr .rbp (by simp)) (hm1.kept_ro hwf)
      (fun q hq ↦ hout q fun h ↦ hq (.inr (hZin q h)))
      (fun q hq ↦ ⟨(hZo q hq).1, (hZo q hq).2, (L.live_byte hZl hq).2.1, (L.live_byte hZl hq).2.2, (L.live_byte hZl hq).1⟩)
      fun j hj _ ↦ hout _ fun h ↦ (hZo _ (hZin _ h)).2 (hf.frame_stack hj)
  obtain ⟨e, e0, e1, e2, he⟩ := lkS_val hrow (show TabAt env.mem0 (env.base 1) s from hB) 56 (Nat.le_refl _)
  have hW : ∀ t < 3, KeccakF.WordAt st1.data.dmem (Z + BitVec.ofNat 64 (24 * p) + BitVec.ofNat 64 (8 * t)) ((lkS t 56).eval env) :=
    fun t ht ↦ hm1.bytesAt_write (r := 4) (o := 8 * t) (n := 8) rfl (by omega)
      (wroteAt_get (List.all_eq_true.mp hws t (List.mem_range.mpr ht)))
  have hr9' : reg st1.data .r9 = BitVec.ofNat 64 (i + 1) := (hm1.regs .r9 _ hr9).trans (by
    show BinOp.apply .add .W64 (reg st.data .r9) (BitVec.ofNat 64 1) = _
    rw [h9, ProverX64V3Clmul.Trace.add_ofNat_apply])
  have hgo : lkGo.eval env = !decide (i + 1 = 65) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .r9) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 65)) = _
    rw [h9, ProverX64V3Clmul.Trace.add_ofNat_apply, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  refine .done _ ⟨?_, L1, ⟨e, ⟨?_, ?_, ?_⟩, he⟩, hout, hr9', hm1.regs .rdx _ hrdx, hm1.regs .rsi _ hrsi,
    (kr .r13 (by simp)).trans h13, (kr .rbx (by simp)).trans hbx⟩
  · rcases hst with ⟨hs1, hc⟩ | ⟨hs1, hc⟩ <;> rw [hs1] at hpc1 <;> have h := hgo.symm.trans (mem_of_allOf hcs hc)
    · rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
      rw [ite_eq_right h]; exact hpc1
    · rw [Bool.not_eq_false', decide_eq_true_eq] at h
      rw [ite_eq_left h]; exact hpc1
  · have := hW 0 (by decide)
    rw [e0, add_add_ofNat] at this; exact this
  · have := hW 1 (by decide)
    rw [e1] at this; exact this
  · have := hW 2 (by decide)
    rw [e2] at this; exact this

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
