module

public import ProverAsm.Bus.X64.LayoutTables.Clmul.Rev
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Fuse
public import ProverAsm.Bus.X64.Sret.Prod
public import ProverAsm.Model.KeccakGkr.Open.Lemmas
import ProverAsm.Heavy

/-!
# `verifier::keccak::weights_of`: what its words compute

- `revN`: the lanes of a reversal of each byte by two lookups of its nibbles, without the swap of the bytes before it (`eval_revN`); its first lookup alone has the same high nibbles (`eval_revHi`).
- `checkN`: two words compared by `Lin.check`, with their variables and the loads from one region numbered from `0` (`eval_checkN`).
- `limb_step`: a scalar plus another times a power of `x`, limb by limb.
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Bus.X64.LayoutTables.Clmul
open NativeRustcVm.Field (kmul clmulLow clmul)

set_option Elab.async false

@[expose] public section

/-- The low nibbles of the bytes of `a` and `b`. -/
def loN (a b : Sym) : List Sym := zipL 2 (mkBin .and .W64) [a, b] [.lit nib, .lit nib]

/-- Their high nibbles. -/
def hiN (a b : Sym) : List Sym :=
  zipL 2 (mkBin .and .W64) (mapL 2 (fun x ↦ mkBin .and .W64 (mkBin .shr .W64 x (.lit 4)) (.lit (wordMaskR 4))) [a, b]) [.lit nib, .lit nib]

/-- The first lookup. -/
def revHi (a b : Sym) : List Sym := mkLanes 2 (shufLaneSym tblHi (loN a b))

/-- **Each byte of `a` and `b` reversed**, by the two lookups. -/
def revN (a b : Sym) : List Sym := zipL 2 (mkBin .or .W64) (revHi a b) (mkLanes 2 (shufLaneSym tblLo (hiN a b)))

/-- The high nibble of each byte. -/
def hnib : Nat := 0xf0f0f0f0f0f0f0f0

/-- The position of `j` in the list. -/
def posOf (j : Nat) : List Nat → Option Nat
  | [] => none
  | x :: l => if x = j then some 0 else (posOf j l).map (· + 1)

/-- `s` with the variables `l` numbered by their positions, and its loads of 8 bytes from region `r` as the variables after them; `none` on a term that reads anything else. -/
def normS (l : List Nat) (r : Nat) : Sym → Option Sym
  | .lit n => some (.lit n)
  | .var j => (posOf j l).map .var
  | .load r' o n => if r' = r ∧ n = 8 ∧ o % 8 = 0 then some (.var (l.length + o / 8)) else none
  | .bin op w a b => match normS l r a, normS l r b with
    | some a', some b' => some (.bin op w a' b')
    | _, _ => none
  | .un op w a => (normS l r a).map (.un op w)
  | _ => none

/-- The values of those variables. -/
def normEnv (env : Env) (l : List Nat) (r : Nat) : Env :=
  { env with vars := fun i ↦ if i < l.length then env.vars (l.getD i 0) else env.load r (8 * (i - l.length)) 8 }

/-- Whether the words `s` and `t` over the variables `l` and the loads from region `r` are the same, by `Lin.check`, which knows few variables. -/
def checkN (l : List Nat) (r : Nat) (s t : Sym) : Bool := match normS l r (fuse s), normS l r t with
  | some s', some t' => Lin.check 64 s' t'
  | _, _ => false

/-- The word `s` with the variables of `σ` replaced. -/
def σS (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .bin op w a b => .bin op w (σS σ a) (σS σ b)
  | .un op w a => .un op w (σS σ a)
  | s => s

/-- Whether `s` reads variables only. -/
def onlyVars : Sym → Bool
  | .var _ | .lit _ => true
  | .bin _ _ a b => onlyVars a && onlyVars b
  | .un _ _ a => onlyVars a
  | _ => false

end

public section

/-! ## The reversal -/

/-- The swap of a word's bytes, twice. -/
theorem swap_swap (x : BitVec AvxWidth.W128.bits) : BitVec.shuffleBytes (w := .W128) (BitVec.shuffleBytes (w := .W128) x tSwap) tSwap = x := by
  refine ProverAsm.Lanes.eq_of_lane_eq 8 16 fun p hp ↦ ?_
  have h1 := swap_byte p hp
  have h2 := swap_byte (8 * (p / 8) + 7 - p % 8) (by omega)
  rw [shuffle_lane _ _ hp, h1.1, h1.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [shuffle_lane _ _ (by omega), h2.1, h2.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  omega

theorem hi_byte : ∀ y : BitVec 8, tHi.lane 8 (y &&& 15#8).toNat = y.reverse &&& 0xf0#8 := by decide

/-- The bytes of `x` in the other order. -/
@[expose] def bsw (x : BitVec 64) : BitVec 64 := UnOp.apply .bswap .W64 x

theorem bit_bsw (x : BitVec 64) {i : Nat} (hi : i < 64) : (bsw x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  unfold bsw
  rw [Lin.bswap_apply, Lin.getLsbD_bswap64 x hi]
  rfl

/-- The swap of a word's bytes, twice, lane by lane. -/
theorem lane_swap1 (x : BitVec AvxWidth.W128.bits) {j : Nat} (hj : j < 2) : lane64 (BitVec.shuffleBytes (w := .W128) x tSwap) j = bsw (lane64 x j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun v : BitVec 8 ↦ v.getLsbD (i % 8)) (shuffle_lane x tSwap (p := 8 * j + i / 8) (by omega))
  rw [(swap_byte _ (by omega)).1, (swap_byte _ (by omega)).2] at h
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.lane, BitVec.getLsbD_extractLsb', Nat.mod_lt i (show 0 < 8 by decide), decide_true, Bool.true_and,
    show 8 * (8 * j + i / 8) + i % 8 = 64 * j + i by omega] at h
  rw [bit_bsw _ hi, getLsbD_lane64, getLsbD_lane64, decide_eq_true hi, decide_eq_true (show 8 * (7 - i / 8) + i % 8 < 64 by omega), Bool.true_and, Bool.true_and, h]
  congr 1
  omega

/-- A mask with equal bytes, across the swap. -/
theorem bsw_mask (a b : BitVec 64) : bsw a ||| bsw b &&& BitVec.ofNat 64 0x8888888888888888 = bsw (a ||| b &&& BitVec.ofNat 64 0x8888888888888888) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : ∀ i < 64, (BitVec.ofNat 64 0x8888888888888888).getLsbD (8 * (7 - i / 8) + i % 8) = (BitVec.ofNat 64 0x8888888888888888).getLsbD i := by decide
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, bit_bsw _ hi, bit_bsw _ hi, bit_bsw _ hi, BitVec.getLsbD_or, BitVec.getLsbD_and, hm i hi]

theorem bsw_bsw (x : BitVec 64) : bsw (bsw x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bit_bsw _ hi, bit_bsw _ (by omega)]
  congr 1
  omega

/-- The lanes of a vector with its bytes swapped. -/
theorem lane_swap (u v : BitVec 64) : lane64 (BitVec.shuffleBytes (w := .W128) (two (bsw u) (bsw v)) tSwap) 0 = u ∧
    lane64 (BitVec.shuffleBytes (w := .W128) (two (bsw u) (bsw v)) tSwap) 1 = v := by
  rw [lane_swap1 _ (by decide), lane_swap1 _ (by decide), (lane64_two _ _).1, (lane64_two _ _).2, bsw_bsw, bsw_bsw]
  exact ⟨rfl, rfl⟩

/-- A byte of the first lookup. -/
theorem revHi_lane8 (X : BitVec AvxWidth.W128.bits) {p : Nat} (hp : p < 16) :
    (BitVec.shuffleBytes (w := .W128) tHi (X &&& tNib)).lane 8 p = (X.lane 8 p).reverse &&& 0xf0#8 := by
  have hlo : (X &&& tNib).lane 8 p = X.lane 8 p &&& 15#8 := by
    rw [lane8_lane64, lane8_lane64 (v := X), lane64_and, lane64_tNib _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    have hn : (BitVec.ofNat 64 nib).getLsbD (8 * (p % 8) + r) = decide (r < 4) := by
      have : ∀ i < 64, (BitVec.ofNat 64 nib).getLsbD i = decide (i % 8 < 4) := by decide
      rw [this _ (by omega), show (8 * (p % 8) + r) % 8 = r by omega]
    have h15 : (15#8).getLsbD r = decide (r < 4) := by
      have : ∀ r < 8, (15#8).getLsbD r = decide (r < 4) := by decide
      exact this r hr
    simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, BitVec.getLsbD_and, hn, h15]
  have hlt : ∀ y : BitVec 8, (y &&& 15#8).msb = false ∧ (y &&& 15#8).toNat % 16 = (y &&& 15#8).toNat := by decide
  rw [shuffle_lane _ _ hp, hlo, (hlt _).1, (hlt _).2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact hi_byte _

/-- **The first lookup's lanes are the whole reversal's high nibbles.** -/
theorem revHi_lane (x : BitVec AvxWidth.W128.bits) {j : Nat} (hj : j < 2) :
    lane64 (BitVec.shuffleBytes (w := .W128) tHi (BitVec.shuffleBytes (w := .W128) x tSwap &&& tNib)) j = (lane64 x j).reverse &&& BitVec.ofNat 64 hnib := by
  rw [← rev_lane x hj]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v : BitVec 8 ↦ v.getLsbD (i % 8)) (revHi_lane8 (BitVec.shuffleBytes (w := .W128) x tSwap) (p := 8 * j + i / 8) (by omega))
  have h2 := congrArg (fun v : BitVec 8 ↦ v.getLsbD (i % 8)) (rev_lane8 x (p := 8 * j + i / 8) (by omega))
  have hX : (BitVec.shuffleBytes (w := .W128) x tSwap).lane 8 (8 * j + i / 8) = x.lane 8 (8 * ((8 * j + i / 8) / 8) + 7 - (8 * j + i / 8) % 8) := by
    rw [shuffle_lane _ _ (by omega), (swap_byte _ (by omega)).1, (swap_byte _ (by omega)).2]
    rfl
  rw [← hX] at h2
  have e1 : 8 * (8 * j + i / 8) + i % 8 = 64 * j + i := by omega
  have hn : (BitVec.ofNat 64 hnib).getLsbD i = (0xf0#8).getLsbD (i % 8) := by
    have : ∀ i < 64, (BitVec.ofNat 64 hnib).getLsbD i = (0xf0#8).getLsbD (i % 8) := by decide
    exact this i hi
  simp only [BitVec.getLsbD_and, ← h2] at h1
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', e1, Nat.mod_lt i (show 0 < 8 by decide), decide_true, Bool.true_and] at h1
  rw [BitVec.getLsbD_and, hn, getLsbD_lane64, getLsbD_lane64, decide_eq_true hi, Bool.true_and, Bool.true_and]
  exact h1

section
variable [Kraken.Labels] {env : Env}

/-- **The executor's swapped bytes.** -/
theorem eval_swapL (a b : Sym) : (vlaneAt (swapL a b) 0).eval env = bsw (a.eval env) ∧ (vlaneAt (swapL a b) 1).eval env = bsw (b.eval env) := by
  have eS : two (BitVec.ofNat 64 0x0001020304050607) (BitVec.ofNat 64 0x08090a0b0c0d0e0f) = tSwap := by decide
  have hX : VecOk env (swapL a b) (BitVec.shuffleBytes (w := .W128) (two (a.eval env) (b.eval env)) tSwap) := by
    have := vecOk_shuffleBytes (w := .W128) (vecOk_two (env := env) a b)
      (vecOk_two (env := env) (.lit 0x0001020304050607) (.lit 0x08090a0b0c0d0e0f)) (ms := swapMask) rfl
    rwa [show (Sym.lit 0x0001020304050607).eval env = BitVec.ofNat 64 0x0001020304050607 from rfl,
      show (Sym.lit 0x08090a0b0c0d0e0f).eval env = BitVec.ofNat 64 0x08090a0b0c0d0e0f from rfl, eS] at this
  exact ⟨by rw [← hX 0 (by decide), lane_swap1 _ (by decide), (lane64_two _ _).1], by rw [← hX 1 (by decide), lane_swap1 _ (by decide), (lane64_two _ _).2]⟩

/-- **The reversal of two words whose bytes are swapped**, and its first lookup. -/
theorem eval_revN {a b : Sym} {u v : BitVec 64} (ha : a.eval env = bsw u) (hb : b.eval env = bsw v) :
    (vlaneAt (revN a b) 0).eval env = u.reverse ∧ (vlaneAt (revN a b) 1).eval env = v.reverse ∧
      (vlaneAt (revHi a b) 0).eval env = u.reverse &&& BitVec.ofNat 64 hnib ∧ (vlaneAt (revHi a b) 1).eval env = v.reverse &&& BitVec.ofNat 64 hnib := by
  have hk : AvxWidth.W128.bits = 64 * 2 := rfl
  have eN : two (BitVec.ofNat 64 nib) (BitVec.ofNat 64 nib) = tNib := by decide
  have eH : two (BitVec.ofNat 64 0xe060a020c0408000) (BitVec.ofNat 64 0xf070b030d0509010) = tHi := by decide
  have eL : two (BitVec.ofNat 64 0x0e060a020c040800) (BitVec.ofNat 64 0x0f070b030d050901) = tLo := by decide
  let x := BitVec.shuffleBytes (w := .W128) (two (bsw u) (bsw v)) tSwap
  let X := BitVec.shuffleBytes (w := .W128) x tSwap
  have hX : VecOk env [a, b] X := by
    have := vecOk_two (env := env) a b
    rw [ha, hb] at this
    rwa [show X = two (bsw u) (bsw v) from swap_swap _]
  have hN : VecOk env [.lit nib, .lit nib] tNib := eN ▸ vecOk_two (env := env) (.lit nib) (.lit nib)
  have hlo : VecOk env (loN a b) (X &&& tNib) :=
    VecOk.zipL 2 hk (mkBin .and .W64) (· &&& ·) (fun u v ↦ by rw [eval_mkBin, Lin.and_apply]) (fun j _ ↦ lane64_and _ _ j) hX hN
  let g : BitVec 64 → BitVec 64 := fun y ↦ y >>> 4 &&& BitVec.ofNat 64 (wordMaskR 4)
  have hY : VecOk env (mapL 2 (fun x ↦ mkBin .and .W64 (mkBin .shr .W64 x (.lit 4)) (.lit (wordMaskR 4))) [a, b]) (two (g (lane64 X 0)) (g (lane64 X 1))) :=
    VecOk.mapL 2 hk _ g (fun u ↦ by
        rw [eval_mkBin, eval_mkBin]
        exact congrArg (· &&& _) (Lin.shr_apply _ (show 4 < 64 by decide)))
      (fun j hj ↦ by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact (lane64_two _ _).1
        · exact (lane64_two _ _).2) hX
  have hhi : VecOk env (hiN a b) (two (g (lane64 X 0)) (g (lane64 X 1)) &&& tNib) :=
    VecOk.zipL 2 hk (mkBin .and .W64) (· &&& ·) (fun u v ↦ by rw [eval_mkBin, Lin.and_apply]) (fun j _ ↦ lane64_and _ _ j) hY hN
  have hTH : VecOk env tblHi tHi := eH ▸ vecOk_two (env := env) (.lit _) (.lit _)
  have hTL : VecOk env tblLo tLo := eL ▸ vecOk_two (env := env) (.lit _) (.lit _)
  have hH : VecOk env (revHi a b) (BitVec.shuffleBytes (w := .W128) tHi (X &&& tNib)) := vecOk_shuffleBytesSym hTH hlo
  have hR : VecOk env (revN a b) (BitVec.shuffleBytes (w := .W128) tHi (X &&& tNib) |||
      BitVec.shuffleBytes (w := .W128) tLo (two (g (lane64 X 0)) (g (lane64 X 1)) &&& tNib)) :=
    VecOk.zipL 2 hk (mkBin .or .W64) (· ||| ·) (fun u v ↦ by rw [eval_mkBin, Lin.or_apply]) (fun j _ ↦ lane64_or _ _ j) hH (vecOk_shuffleBytesSym hTL hhi)
  have hx := lane_swap u v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hR 0 (by decide), rev_lane x (j := 0) (by decide)]
    exact congrArg _ hx.1
  · rw [← hR 1 (by decide), rev_lane x (j := 1) (by decide)]
    exact congrArg _ hx.2
  · rw [← hH 0 (by decide), revHi_lane x (j := 0) (by decide)]
    exact congrArg (·.reverse &&& _) hx.1
  · rw [← hH 1 (by decide), revHi_lane x (j := 1) (by decide)]
    exact congrArg (·.reverse &&& _) hx.2

/-! ## Words for `Lin.check` -/

omit [Kraken.Labels] in
theorem posOf_spec {j : Nat} : ∀ {l : List Nat} {k : Nat}, posOf j l = some k → k < l.length ∧ l.getD k 0 = j
  | [], _, h => by simp [posOf] at h
  | x :: l, k, h => by
    simp only [posOf] at h
    split at h
    · cases h
      exact ⟨Nat.succ_pos _, by assumption⟩
    · obtain ⟨k', h', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := posOf_spec h'
      exact ⟨Nat.succ_lt_succ h1, by simpa using h2⟩

/-- **A word with its variables numbered** keeps the value. -/
theorem eval_normS {l : List Nat} {r : Nat} : ∀ {s t : Sym}, normS l r s = some t → t.eval (normEnv env l r) = s.eval env
  | .lit n, t, h => by simp only [normS, Option.some.injEq] at h; subst h; rfl
  | .var j, t, h => by
    simp only [normS] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := posOf_spec hk
    show (if k < l.length then _ else _) = _
    rw [ite_eq_left h1, h2]
    rfl
  | .load r' o n, t, h => by
    simp only [normS] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, ho⟩ := hc
      cases h
      show (if l.length + o / 8 < l.length then _ else env.load r' (8 * (l.length + o / 8 - l.length)) 8) = env.load r' o 8
      rw [ite_eq_right (by omega), show 8 * (l.length + o / 8 - l.length) = o by omega]
    · cases h
  | .bin op w a b, t, h => by
    simp only [normS] at h
    split at h
    · rename_i a' b' ha hb
      cases h
      simp only [Sym.eval, eval_normS ha, eval_normS hb]
    · cases h
  | .un op w a, t, h => by
    simp only [normS, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Sym.eval, eval_normS ha]
  | .tern _ _ _ _ _, _, h | .reg _, _, h | .ptr _ _, _, h | .label _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h
  | .vreg _ _, _, h | .ite _ _ _, _, h => by simp only [normS] at h; cases h

theorem eval_checkN {l : List Nat} {r : Nat} {s t : Sym} (h : checkN l r s t = true) : s.eval env = t.eval env := by
  unfold checkN at h
  split at h
  · rename_i s' t' hs ht
    rw [← eval_fuse env s, ← eval_normS hs, ← eval_normS ht]
    exact Lin.eval_eq_of_check h _
  · cases h

/-- **Variables replaced**: in the environment `env'` whose variables are the values of `σ` in `env`. -/
theorem eval_σS {σ : List (Nat × Sym)} {env' : Env} (hv : ∀ j, env'.vars j = ((σ.lookup j).getD (.var j)).eval env) :
    ∀ {s : Sym}, onlyVars s = true → (σS σ s).eval env = s.eval env'
  | .lit _, _ => rfl
  | .var j, _ => (hv j).symm
  | .bin op w a b, h => by
    simp only [onlyVars, Bool.and_eq_true] at h
    simp only [σS, Sym.eval, eval_σS hv h.1, eval_σS hv h.2]
  | .un op w a, h => by
    simp only [onlyVars] at h
    simp only [σS, Sym.eval, eval_σS hv h]
  | .tern _ _ _ _ _, h | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h
  | .vreg _ _, h | .ite _ _ _, h => by simp [onlyVars] at h

/-- **Variables replaced by equal words.** -/
theorem eval_σS_same {σ : List (Nat × Sym)} (hv : ∀ j, ((σ.lookup j).getD (.var j)).eval env = env.vars j) : ∀ s : Sym, (σS σ s).eval env = s.eval env
  | .var j => hv j
  | .bin op w a b => by simp only [σS, Sym.eval, eval_σS_same hv a, eval_σS_same hv b]
  | .un op w a => by simp only [σS, Sym.eval, eval_σS_same hv a]
  | .lit _ | .tern _ _ _ _ _ | .reg _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _ | .ite _ _ _ => rfl

end

/-! ## The scalar -/

/-- **A scalar plus another times an element of `K`**, limb by limb. -/
theorem limb_step (a y : E) (u : K) (j : Fin 3) :
    ((a + y * ofK u).limb j).lane.toBitVec = (a.limb j).lane.toBitVec ^^^ kmul (y.limb j).lane.toBitVec u.lane.toBitVec := by
  have hadd : ∀ p q : K, (p + q).lane.toBitVec = p.lane.toBitVec ^^^ q.lane.toBitVec := fun p q ↦ UInt64.toBitVec_xor p.lane q.lane
  have h0 : (y * ofK u).c0 = y.c0 * u + (y.c1 * 0 + y.c2 * 0) := rfl
  have h1 : (y * ofK u).c1 = y.c0 * 0 + y.c1 * u + (y.c1 * 0 + y.c2 * 0) + y.c2 * 0 := rfl
  have h2 : (y * ofK u).c2 = y.c0 * 0 + y.c1 * 0 + y.c2 * u + y.c2 * 0 := rfl
  have hl : (y * ofK u).limb j = y.limb j * u := by
    match j with
    | 0 => exact h0.trans (by simp only [mul_zero, add_zero]; rfl)
    | 1 => exact h1.trans (by simp only [mul_zero, add_zero, zero_add]; rfl)
    | 2 => exact h2.trans (by simp only [mul_zero, add_zero, zero_add]; rfl)
  have ha : (a + y * ofK u).limb j = a.limb j + (y * ofK u).limb j := by
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  rw [ha, hl, hadd, NativeRustcVm.Field.kmul_lane]

end

#guard_axioms eval_revN
#guard_axioms eval_checkN
#guard_axioms limb_step

end ProverAsm.Verifier.X64.WeightsOf
