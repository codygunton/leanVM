module

public import ProverAsm.Bus.X64.Balance.ShapeLoop

/-!
# `leaf::prove_balance`: `check_bus_shape`'s vector loops

Side `l`'s loops read its blocks from block `s` on (`Start`: block 1 of the push side, whose block 0 `c93` folds into
the widest; the pull side's from RCX, ghost 139), `k = N - s` of them: `⌊40 k / 40⌋` by a multiply-high
(`div40S_eval`, `40 · ⌈2^69 / 40⌉ = 2^69 + 8`). The sixteen lanes' loop (`cV l`, `EV`) takes sixteen blocks a round
until `rN 16 k` are left (`remKS_eval`), the four lanes' loop (`cF l`, `EF`) four until `rN 4 k`, the scalar loop the
rest (`ES`). Each lane's widest is a max tree of the counts (`wide_take`) through blends whose sign flips, ghosts 156
to 159, hold `.LCPI332_0`'s word `2^63` (`Flips`, `lcpi_load`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Statement.Bus (balanceRodata wordsLE)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## Arithmetic -/

/-- `⌈2^69 / 40⌉ · 40 m >> 64 = 32 m` (`40 · ⌈2^69 / 40⌉ = 2^69 + 8`). -/
theorem div40_nat {m : Nat} (h : 40 * m < 2 ^ 64) : 14757395258967641293 * (40 * m) / 2 ^ 64 = 32 * m := by
  rw [← Nat.mul_assoc, show 14757395258967641293 * 40 = 2 ^ 64 * 32 + 8 from rfl, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (by decide : 8 ≤ 40)) h),
    Nat.add_zero]

/-- **`div40S` divides by 40** a multiple of 40. -/
theorem div40S_eval [Kraken.Labels] {env : Env} {x : Sym} {m : Nat} (hx : x.eval env = BitVec.ofNat 64 (40 * m))
    (h : 40 * m < 2 ^ 64) : (div40S x).eval env = BitVec.ofNat 64 m := by
  simp only [div40S, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, hx, shiftCount]
  rw [show (BitVec.setWidth 8 (5#64)).toNat &&& shiftMask Width.W64 = 5 from rfl]
  have hm : m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left m (by decide)) h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.unsigned,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hm]
  rw [show (14757395258967641293 : Nat) % 2 ^ 64 = 14757395258967641293 from rfl, ← Int.natCast_mul,
    ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, div40_nat h, ← Int.natCast_emod,
    Int.toNat_natCast, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (by decide : 32 ≤ 40)) h)]
  exact Nat.mul_div_cancel_left m (by decide)

/-- `remOf m k`: `k mod m`, but `m` for a multiple of `m`. -/
def rN (m k : Nat) : Nat := if k % m = 0 then m else k % m

theorem rN_pos {m k : Nat} (hm : 0 < m) : 0 < rN m k := by
  unfold rN; split <;> omega

theorem rN_le {m k : Nat} (hm : 0 < m) : rN m k ≤ m := by
  unfold rN; split
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (Nat.mod_lt _ hm)

theorem rN_mod {m k : Nat} : rN m k % m = k % m := by
  unfold rN; split
  · rename_i h; rw [Nat.mod_self, h]
  · exact Nat.mod_mod _ _

/-- `rN m k` is at most `k`, for `k` positive. -/
theorem rN_le_self {m k : Nat} (hk : 0 < k) : rN m k ≤ k := by
  unfold rN; split
  · rename_i h; exact Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero h)
  · exact Nat.mod_le _ _

/-- **`remKS (2^j)`'s value** (`and` of the low 32 bits, `cmovne`). -/
theorem remKS_eval [Kraken.Labels] {env : Env} {x : Sym} {k : Nat} (hx : x.eval env = BitVec.ofNat 64 k)
    {j : Nat} (hj : j ≤ 5) : (remKS (2 ^ j) x).eval env = BitVec.ofNat 64 (rN (2 ^ j) k) := by
  have hp : 2 ^ j ≤ 32 := Nat.pow_le_pow_right (by decide) hj
  have hp0 : 0 < 2 ^ j := Nat.two_pow_pos j
  simp only [remKS, Sym.eval, SBool.eval, BinOp.apply, UnOp.apply, CmpOp.apply, low, ext, Width.bits, hx]
  generalize hW : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k))) &&&
    BitVec.setWidth 32 (BitVec.ofNat 64 (2 ^ j - 1)) = W
  have hw : W.toNat = k % 2 ^ j := by
    rw [← hW]
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 2 ^ j - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 ^ j - 1 < 2 ^ 32 by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 32 ≤ 64 by decide)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 32 ≤ 64 by decide))]
    rw [Nat.mod_mod]; exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show j ≤ 32 by omega))
  have e1 : BitVec.setWidth 32 (BitVec.setWidth 64 W) = W := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (Nat.lt_trans W.isLt (by decide)), Nat.mod_eq_of_lt W.isLt])
  rw [e1]
  unfold rN
  by_cases hz : k % 2 ^ j = 0
  · have : W = BitVec.setWidth 32 0#64 := BitVec.eq_of_toNat_eq (by rw [hw, hz]; rfl)
    simp [this, hz]
  · have : (W == BitVec.setWidth 32 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro he; rw [he] at hw; exact hz (hw.symm.trans rfl)
    rw [this]
    simp only [hz, ↓reduceIte, Bool.not_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hw, BitVec.toNat_ofNat]

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) :
    x = y := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem ofNat_sub {x y : Nat} (h : y ≤ x) : BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  rw [show BitVec.ofNat 64 x = BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h], BitVec.add_sub_cancel]

/-- Adding the literal `2^64 - c` subtracts `c`. -/
theorem lit_sub {c x : Nat} (h : c ≤ x) (hc : c ≤ 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ 64 - c) + BitVec.ofNat 64 x = BitVec.ofNat 64 (x - c) := by
  rw [show BitVec.ofNat 64 x = BitVec.ofNat 64 (x - c) + BitVec.ofNat 64 c by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel h],
    BitVec.add_comm (BitVec.ofNat 64 (x - c)), ← BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel hc,
    show BitVec.ofNat 64 (2 ^ 64) = 0#64 from rfl, BitVec.zero_add]

/-- `x - y + z = 0` when `x + z = y`. -/
theorem sub_add_zero {x y z : BitVec 64} (h : x + z = y) : x - y + z = 0#64 := by
  subst h
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_cancel]
  rfl

theorem toNat_lt64 {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem mul40_bv (x : BitVec 64) : (x + x * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 = x * BitVec.ofNat 64 40 := by
  rw [BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add]
  rfl

theorem ofNat_mul40 (j : Nat) : BitVec.ofNat 64 j * BitVec.ofNat 64 40 = BitVec.ofNat 64 (40 * j) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

theorem off_add (x : BitVec 64) (a b : Nat) : x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b)
    := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `(c + o) + x - c`. -/
theorem lit_add_sub (x : BitVec 64) (o c : Nat) :
    BitVec.ofNat 64 (o + c) + x - BitVec.ofNat 64 c = BitVec.ofNat 64 o + x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 c), ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

/-- `x + (o + c) - c`. -/
theorem add_lit_sub (x : BitVec 64) (o c : Nat) :
    x + BitVec.ofNat 64 (o + c) - BitVec.ofNat 64 c = x + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- `o + (x + c) - c`, a window's base from its alias. -/
theorem lit_win (x : BitVec 64) (o c : Nat) :
    BitVec.ofNat 64 o + (x + BitVec.ofNat 64 c) - BitVec.ofNat 64 c = x + BitVec.ofNat 64 o := by
  rw [← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_comm]

theorem len40 {rt : Runtime} {S : Nat} {σ0 : RtState}
    {a : BalanceArgs} {m0 : MachineData} [Kraken.Labels] (h : BalanceInputs rt S σ0 a m0) {l : Nat}
    (hl : l < 2) : 40 * (sideBs a l).length < 2 ^ 64 := by
  have hnw := side_nw h (show l < 3 by omega)
  unfold NoWrap at hnw
  exact bytes40_lt hnw

/-! ## The sign flips -/

/-- The sign flips hold `2^63`. -/
def Flips (g : Nat → BitVec 64) : Prop := ∀ c ∈ flips, g c = BitVec.ofNat 64 (2 ^ 63)

/-- What `maxOk` checks of the sign flips: `A`'s, or `.LCPI332_0`'s word. -/
theorem flips_step [Kraken.Labels] {A B : Cut2} {σ : List (Nat × Sym)} {os : List Nat} {env : Env}
    (h : maxOk A B σ os = true) (hB : flOf B.i = true) (hA : flOf A.i = true → Flips env.vars)
    (h7 : (Sym.load 7 0 8).eval env = BitVec.ofNat 64 (2 ^ 63)) : Flips (gOf σ env) := by
  unfold maxOk at h
  simp only [hB, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  intro c hc
  show (sv σ c).eval env = _
  rcases h.2 c hc with ⟨h1, h2⟩ | h1
  · rw [h1]; exact hA h2 c hc
  · rw [h1]; exact h7

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **A word of a table**, in a cut's region at its label: the table's. -/
theorem lcpi_load (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {rest : List (Nat × Nat)}
    (hrs : A.rs = rsF ++ rest) (hlab : A.labels = labsF) (hd : A.dirty = dirtyE) {t : Label × List UInt8}
    (ht : t ∈ balanceRodata) {ws : List Nat} (hws : t.2 = wordsLE ws) (hlt : ∀ w ∈ ws, w < 2 ^ 64) {r m : Nat}
    (hr : (A.regions g)[r]? = some ((Kraken.Labels.label! t.1).toBitVec, m)) {i : Nat} (hi : i < ws.length) :
    (A.envAt k g st.data).load r (8 * i) 8 = BitVec.ofNat 64 ws[i] := by
  obtain ⟨⟨hb, -⟩, hbuf⟩ := h.tables t ht
  have hb' : BytesAt st.data.dmem (Kraken.Labels.label! t.1).toBitVec (wordsLE ws) := fun j hj => by
    have hj' : j < t.2.length := by rw [hws]; exact hj
    rw [table_kept h hS hA hrs hlab (by rw [hd]; exact dirtyE_ok) ht hj', hb j hj']
    simp only [hws]
  have hnw : NoWrap (Kraken.Labels.label! t.1).toBitVec (8 * ws.length) := by
    have := hbuf.2.1; rwa [hws, length_wordsLE] at this
  exact ProverAsm.Bus.X64.Coarsen.load_usize hr ((usizesAt_of_wordsLE hb' hnw hlt).2 i hi)

/-- **The constants' words** at a cut that carries them: `2^63` each. -/
theorem lcpi_words (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {w : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} (hrs : A.rs = rsL ++ w) (hal : A.aliases = aliL ++ al) (hlab : A.labels = labsF)
    (hd : A.dirty = dirtyE) :
    (Sym.load 7 0 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ 63) ∧
      (Sym.load 8 0 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ 63) ∧
      (Sym.load 8 8 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ 63) := by
  obtain ⟨g131, g132⟩ := lab_ghosts hA.m hrs hal rfl
  have hrs' : A.rs = rsF ++ ([(131, 8), (132, 16)] ++ w) := by rw [hrs]; rfl
  have h7 : (A.regions g)[7]? = some ((Kraken.Labels.label! (".LCPI332_0", wordsLE [2 ^ 63]).1).toBitVec, 8) := by
    rw [Cut.regions_get, hrs]; simp only [rsL, rsF_eq]; simp; exact g131
  have h8 : (A.regions g)[8]? =
      some ((Kraken.Labels.label! (".LCPI332_1", wordsLE [2 ^ 63, 2 ^ 63]).1).toBitVec, 16) := by
    rw [Cut.regions_get, hrs]; simp only [rsL, rsF_eq]; simp; exact g132
  refine ⟨?_, ?_, ?_⟩
  · exact lcpi_load h hS hA hrs' hlab hd (by decide) rfl (by decide) h7 (i := 0) (by decide)
  · exact lcpi_load h hS hA hrs' hlab hd (by decide) rfl (by decide) h8 (i := 0) (by decide)
  · exact lcpi_load h hS hA hrs' hlab hd (by decide) rfl (by decide) h8 (i := 1) (by decide)

/-- **The blends' sign flips** at a vector loop's cut: the ghosts and `.LCPI332_1`'s words, `2^63` each. -/
theorem flipT_eval (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {w : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} (hrs : A.rs = rsL ++ w) (hal : A.aliases = aliL ++ al) (hlab : A.labels = labsF)
    (hd : A.dirty = dirtyE) (hf : Flips g) : ∀ t ∈ flipT, t.eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ 63) := by
  obtain ⟨-, h80, h88⟩ := lcpi_words h hS hA hrs hal hlab hd
  intro t ht
  simp only [flipT, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨c, hc, rfl⟩ | rfl | rfl
  · exact hf c hc
  · exact h80
  · exact h88

end

/-! ## The loops' facts -/

/-- **Where side `l`'s loops start**: block 1 of the push side, block `s` of the pull side at RCX (ghost 139). -/
def Start (m0 : MachineData) (l s : Nat) (g : Nat → BitVec 64) : Prop :=
  l = 0 ∧ s = 1 ∨ l = 1 ∧ g 139 = sideP m0 1 + BitVec.ofNat 64 (40 * s)

/-- **At the sixteen lanes' loop's head** (`cV l`): from block `s`, `k` blocks in all (ghost 137), `rN 16 k` left
after the loop (135), `k - rN 16 k` it takes (136); block `i0` next (region 9 from its count), `N - i0` blocks left
(134), sixteen a round; the sign flips; each lane no narrower than the blocks before `i0`. -/
def EV (m0 : MachineData) (a : BalanceArgs) (l : Nat) (g : Nat → BitVec 64) : Prop :=
  ∃ s i0, Start m0 l s g ∧ s ≤ i0 ∧ rN 16 ((sideBs a l).length - s) + 16 ≤ (sideBs a l).length - i0 ∧
    ((sideBs a l).length - i0 - rN 16 ((sideBs a l).length - s)) % 16 = 0 ∧ g 137 = BitVec.ofNat 64
      ((sideBs a l).length - s) ∧
    g 135 = BitVec.ofNat 64 (rN 16 ((sideBs a l).length - s)) ∧ g 136 = BitVec.ofNat 64 ((sideBs a l).length - s - rN
        16 ((sideBs a l).length - s)) ∧
    g 134 = BitVec.ofNat 64 ((sideBs a l).length - i0) ∧ g 133 = sideP m0 l + BitVec.ofNat 64 (40 * i0 + 16) ∧ Flips g ∧
    Wide a (List.range' 140 16) (doneP a l i0).1 (doneP a l i0).2 g

/-- **At the four lanes' loop's head** (`cF l`): from block `s`, `k` blocks in all (137), `k - rN 4 k` the loops
take (136); block `i0` next, `d` blocks to go in this loop, four a round, the counter (134) `-d`; the sign flips; each
lane no narrower than the blocks before `i0`. -/
def EF (m0 : MachineData) (a : BalanceArgs) (l : Nat) (g : Nat → BitVec 64) : Prop :=
  ∃ s i0, Start m0 l s g ∧ s ≤ i0 ∧ rN 4 ((sideBs a l).length - s) + 4 ≤ (sideBs a l).length - i0 ∧
    ((sideBs a l).length - i0 - rN 4 ((sideBs a l).length - s)) % 4 = 0 ∧ g 137 = BitVec.ofNat 64 ((sideBs a l).length
      - s) ∧
    g 136 = BitVec.ofNat 64 ((sideBs a l).length - s - rN 4 ((sideBs a l).length - s)) ∧
    g 134 + BitVec.ofNat 64 ((sideBs a l).length - i0 - rN 4 ((sideBs a l).length - s)) = 0#64 ∧
    g 133 = sideP m0 l + BitVec.ofNat 64 (40 * i0 + 16) ∧ Flips g ∧
    Wide a (List.range' 140 4) (doneP a l i0).1 (doneP a l i0).2 g

/-- The shape of the vector loops' cuts. -/
theorem cV_facts {l : Nat} (hl : l < 2) :
    (cV l).rs = rsL ++ [(133, 608)] ∧ (cV l).aliases = aliL ++ [(.var 160, 9, 600)] ∧ (cV l).labels = labsF ∧
      (cV l).dirty = dirtyE ∧ (cV l).bounds = [alignFact 8 16] ∧ (cV l).ro = roF ++ [7, 8, 9] ∧ (cV l).born = [] ∧
      jOf (cV l).i = List.range' 140 16 ∧ flOf (cV l).i = true ∧ tabOf (cV l).i = true := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem cF_facts {l : Nat} (hl : l < 2) :
    (cF l).rs = rsL ++ [(133, 128)] ∧ (cF l).aliases = aliL ++ [(.var 160, 9, 120)] ∧ (cF l).labels = labsF ∧
      (cF l).dirty = dirtyE ∧ (cF l).bounds = [alignFact 8 16] ∧ (cF l).ro = roF ++ [7, 8, 9] ∧ (cF l).born = [] ∧
      jOf (cF l).i = List.range' 140 4 ∧ flOf (cF l).i = true ∧ tabOf (cF l).i = true := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

theorem cS1_facts {l : Nat} (hl : l < 2) :
    (cS1 l).rs = rsL ++ [(133, 8)] ∧ (cS1 l).aliases = aliL ++ [] ∧ (cS1 l).labels = labsF ∧
      (cS1 l).dirty = dirtyE ∧ (cS1 l).bounds = [alignFact 8 16] ∧ (cS1 l).ro = roF ++ [7, 8, 9] ∧
      (cS1 l).born = [] := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A block's count from the loops' start**: `oS l` bytes past `stS l` is block `s`'s, `40 j` more block
`s + j`'s. -/
theorem st_eval [Kraken.Labels] {m0 : MachineData} {env : Env} {l s : Nat} (hst : Start m0 l s env.vars)
    (h4 : env.vars 4 = sideP m0 0) (j : Nat) :
    BitVec.ofNat 64 (oS l) + ((stS l).eval env + BitVec.ofNat 64 (40 * j)) =
      sideP m0 l + BitVec.ofNat 64 (40 * (s + j) + 16) := by
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, h139⟩
  · show BitVec.ofNat 64 56 + (env.vars 4 + _) = _
    rw [h4, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · show BitVec.ofNat 64 16 + (env.vars 139 + _) = _
    rw [h139, BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega

/-- A loop's exit to the next: `oS l` bytes past block `j` from `stS l` (`40 j` from `mul40S`). -/
theorem exit_eval [Kraken.Labels] {m0 : MachineData} {env : Env} {l s j : Nat} (hst : Start m0 l s env.vars)
    (h4 : env.vars 4 = sideP m0 0) (h136 : env.vars 136 = BitVec.ofNat 64 j) :
    (addS (.lit (oS l)) (addS (stS l) (mul40S (.var 136)))).eval env =
      sideP m0 l + BitVec.ofNat 64 (40 * (s + j) + 16) := by
  simp only [addS, mul40S, mulS, Sym.eval, add_apply, mul_apply]
  rw [h136, mul40_bv, ofNat_mul40]
  exact st_eval hst h4 j

/-! ## The tests -/

/-- The sixteen lanes' test, `ghost 135 ≠ ghost 134 - 16`. -/
abbrev vC : SBool := .not (.cmp .eq .W64 (.var 135) (addS (.lit 18446744073709551600) (.var 134)))

/-- The four lanes' test, `ghost 134 + 4 ≠ 0`. -/
abbrev fC : SBool := .not (.cmp .eq .W64 (addS (.lit 4) (.var 134)) (.lit 0))

/-- Fewer than five blocks left after the sixteen lanes' loop. -/
abbrev r5C : SBool := .cmp .ult .W32 (.var 135) (.lit 5)

theorem vC_eval [Kraken.Labels] {env : Env} {b : Bool} (h : vC.eval env = b) :
    (env.vars 135 = BitVec.ofNat 64 (2 ^ 64 - 16) + env.vars 134) = (b = false) := by
  simp only [addS, SBool.eval, Sym.eval, CmpOp.apply, add_apply, low, Width.bits, BitVec.setWidth_eq] at h
  subst h
  simp

theorem fC_eval [Kraken.Labels] {env : Env} {b : Bool} (h : fC.eval env = b) :
    (BitVec.ofNat 64 4 + env.vars 134 = 0#64) = (b = false) := by
  simp only [addS, SBool.eval, Sym.eval, CmpOp.apply, add_apply, low, Width.bits, BitVec.setWidth_eq] at h
  subst h
  simp

theorem r5C_eval [Kraken.Labels] {env : Env} {b : Bool} {r : Nat} (h : r5C.eval env = b)
    (hv : env.vars 135 = BitVec.ofNat 64 r) (hr : r ≤ 16) : (r < 5) = (b = true) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, hv] at h
  subst h
  simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- Side `l`'s counts fit a word. -/
theorem fits (h : BalanceInputs rt S σ0 a m0) {l : Nat} (hl : l < 2) :
    ∀ x, x ≤ (sideBs a l).length → x < 2 ^ 64 := fun x hx =>
  Nat.lt_of_le_of_lt hx (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) (len40 h hl))

/-- The window's base at a vector loop's cut: ghost 160 less `o` (its alias). -/
theorem win160 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {w o : Nat}
    (hrs : A.rs = rsL ++ [(133, w)]) (hal : A.aliases = aliL ++ [(.var 160, 9, (o : Int))]) :
    g 160 = g 133 + BitVec.ofNat 64 o := by
  have e9 : (A.envAt k g st.data).base 9 = g 133 :=
    Env.base_eq (n := w) (by show (A.regions g)[9]? = _; rw [Cut.regions_get, hrs]; simp [rsL, rsF_eq])
  have := hA.m.aliases (.var 160) 9 o (by show A.aliases.lookup _ = _; rw [hal]; rfl)
  simp only [Sym.eval] at this
  show (A.envAt k g st.data).vars 160 = _
  rw [this, e9]
  rfl

/-- **A sixteen lanes' round**: back at `cV l` with sixteen more blocks taken, the counter (ghost 134) down. -/
theorem v_round (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g st (rtRel σ0.own))
    {lf : Leaf} {gs : List (Nat × Sym)} (hok : edgeSh (cV l) (cV l) 9 gs os16 lf = true)
    (hg : ∀ q ∈ gsVV ++ kept [135, 136, 137], q ∈ gs) (hk : l = 1 → (139, Sym.var 139) ∈ gs)
    (hl' : lf.Holds ((cV l).envAt k g st.data) k st')
    (hc : ¬g 135 = BitVec.ofNat 64 (2 ^ 64 - 16) + g 134) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l))
      (gOf (sigmaOf (cV l) (cV l) lf.S) ((cV l).envAt k g st.data)) st' (rtRel σ0.own) ∧
      (gOf (sigmaOf (cV l) (cV l) lf.S) ((cV l).envAt k g st.data) 134).toNat < (g 134).toNat := by
  set env := (cV l).envAt k g st.data
  set g' := gOf (sigmaOf (cV l) (cV l) lf.S) env
  obtain ⟨hrs, hal, hlab, hd, hb, hro, hborn, hj, hf, ht⟩ := cV_facts hl
  obtain ⟨-, -, s, i0, hst, hsi, hge, hmod, h137, h135, h136, h134, h133, hfl, hW⟩ := hA.p
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have k135 : g' 135 = g 135 := gv 135 (.var 135) (hg _ (by decide))
  have k136 : g' 136 = g 136 := gv 136 (.var 136) (hg _ (by decide))
  have k137 : g' 137 = g 137 := gv 137 (.var 137) (hg _ (by decide))
  have g160 := win160 hA hrs hal
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * (i0 + 16) + 16) := by
    rw [gv 133 (subS (addS (.lit 640) (.var 160)) (.lit 600)) (hg _ (by decide))]
    simp only [subS, addS, Sym.eval, add_apply, sub_apply]
    rw [show env.vars 160 = g 160 from rfl, g160, lit_win, h133, off_add]
    congr 2
  have e134 : g' 134 = BitVec.ofNat 64 ((sideBs a l).length - i0 - 16) := by
    rw [gv 134 (addS (.lit 18446744073709551600) (.var 134)) (hg _ (by decide))]
    simp only [addS, Sym.eval, add_apply]
    rw [show env.vars 134 = g 134 from rfl, h134, show (18446744073709551600 : Nat) = 2 ^ 64 - 16 from rfl,
      lit_sub (by omega) (by decide)]
  have hne : rN 16 ((sideBs a l).length - s) ≠ (sideBs a l).length - i0 - 16 := fun he =>
    hc (by rw [h135, h134, lit_sub (by omega) (by decide), he])
  have hW' := wide_take h hS hl hA (rest := [(131, 8), (132, 16), (133, 608)]) (by rw [hrs]; rfl) hlab hd
    (w := 608) (b9 := 40 * i0 + 16) (i0 := i0) (by rw [Cut.regions_get, hrs]; simp [rsL, rsF_eq, h133]) (c := 16)
      (by omega)
    (fun m hm => ⟨40 * m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, by omega⟩)
    (fun o ho => by obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho; exact ⟨m, List.mem_range.mp hm, by omega⟩) (edgeSh_max hok)
    (by rw [hj]; decide) (fun _ => flipT_eval h hS hA hrs hal hlab hd hfl) (by rw [hj]; exact hW)
  rw [hj] at hW'
  have hfl' : Flips g' := flips_step (edgeSh_max hok) hf (fun _ => hfl) (lcpi_words h hS hA hrs hal hlab hd).1
  have hst' : Start m0 l s g' := by
    rcases hst with ⟨h0, h1⟩ | ⟨h1, h139⟩
    · exact .inl ⟨h0, h1⟩
    · exact .inr ⟨h1, by rw [gv 139 _ (hk h1)]; exact h139⟩
  refine ⟨sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) ht hrs hal hb hro hborn
    (.inr ⟨133, 608, l, _, rfl, by decide, hl, e133, by omega, fun q hq => .inl ?_⟩)
    ⟨s, i0 + 16, hst', by omega, by omega, by omega, k137.trans h137, k135.trans h135, k136.trans h136,
      e134.trans (by congr 1), e133, hfl', hW'⟩, ?_⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, rfl, by decide, rfl⟩
  · rw [e134, h134, toNat_lt64 (hN _ (by omega)), toNat_lt64 (hN _ (by omega))]
    omega

/-- **Out of the sixteen lanes' loop to the scalar loop**, fewer than five blocks left. -/
theorem v_exitS (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g st (rtRel σ0.own))
    {lf : Leaf} {gs : List (Nat × Sym)} (hok : edgeSh (cV l) (cS1 l) 9 gs os16 lf = true)
    (hg : ∀ q ∈ gsVS l, q ∈ gs) (hl' : lf.Holds ((cV l).envAt k g st.data) k st')
    (hc : g 135 = BitVec.ofNat 64 (2 ^ 64 - 16) + g 134) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l))
      (gOf (sigmaOf (cV l) (cS1 l) lf.S) ((cV l).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (cV l).envAt k g st.data
  set g' := gOf (sigmaOf (cV l) (cS1 l) lf.S) env
  obtain ⟨hrs, hal, hlab, hd, -, -, -, hj, -, -⟩ := cV_facts hl
  obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB⟩ := cS1_facts hl
  obtain ⟨hjB, -, htB⟩ := cS1_i hl
  obtain ⟨-, -, s, i0, hst, hsi, hge, hmod, h137, h135, h136, h134, h133, hfl, hW⟩ := hA.p
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have hr : rN 16 ((sideBs a l).length - s) = (sideBs a l).length - i0 - 16 := by
    rw [h135, h134, lit_sub (by omega) (by decide)] at hc
    exact ofNat_inj (hN _ (by omega)) (hN _ (by omega)) hc
  have hr1 := rN_pos (m := 16) (k := (sideBs a l).length - s) (by decide)
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * (i0 + 16) + 16) := by
    rw [gv 133 (addS (.lit (oS l)) (addS (stS l) (mul40S (.var 136)))) (hg _ List.mem_cons_self), exit_eval hst
        (hA.fixed.regs .rsi) h136]
    congr 2
    omega
  have e134 : g' 134 = BitVec.ofNat 64 ((sideBs a l).length - (i0 + 16)) := by
    rw [gv 134 (subS (.var 137) (.var 136)) (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))]
    simp only [subS, Sym.eval, sub_apply]
    rw [show env.vars 137 = g 137 from rfl, show env.vars 136 = g 136 from rfl, h137, h136, ofNat_sub (by omega)]
    congr 1
    omega
  have hW' := wide_take h hS hl hA (rest := [(131, 8), (132, 16), (133, 608)]) (by rw [hrs]; rfl) hlab hd
    (w := 608) (b9 := 40 * i0 + 16) (i0 := i0) (by rw [Cut.regions_get, hrs]; simp [rsL, rsF_eq, h133]) (c := 16)
      (by omega)
    (fun m hm => ⟨40 * m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, by omega⟩)
    (fun o ho => by obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho; exact ⟨m, List.mem_range.mp hm, by omega⟩) (edgeSh_max hok)
    (by rw [hjB]; rfl) (fun _ => flipT_eval h hS hA hrs hal hlab hd hfl) (by rw [hj]; exact hW)
  rw [hjB] at hW'
  exact sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) htB hrsB halB hbB hroB hbornB
    (.inr ⟨133, 8, l, _, rfl, by decide, hl, e133, by omega, fun q hq => by cases hq⟩)
    ⟨i0 + 16, by omega, e133, (congrArg BitVec.toNat e134).trans (toNat_lt64 (hN _ (by omega))), hW'⟩

/-- **Out of the sixteen lanes' loop to the four lanes'**, at least five blocks left. -/
theorem v_exitF (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g st (rtRel σ0.own))
    {lf : Leaf} {gs : List (Nat × Sym)} (hok : edgeSh (cV l) (cF l) 9 gs os16 lf = true)
    (hg : ∀ q ∈ gsVF l ++ kept [137], q ∈ gs) (hk : l = 1 → (139, Sym.var 139) ∈ gs)
    (hl' : lf.Holds ((cV l).envAt k g st.data) k st')
    (hc : g 135 = BitVec.ofNat 64 (2 ^ 64 - 16) + g 134)
    (h5 : ∀ r, g 135 = BitVec.ofNat 64 r → r ≤ 16 → ¬r < 5) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l))
      (gOf (sigmaOf (cV l) (cF l) lf.S) ((cV l).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (cV l).envAt k g st.data
  set g' := gOf (sigmaOf (cV l) (cF l) lf.S) env
  obtain ⟨hrs, hal, hlab, hd, -, -, -, hj, hf, -⟩ := cV_facts hl
  obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB, hjB, hfB, htB⟩ := cF_facts hl
  obtain ⟨-, -, s, i0, hst, hsi, hge, hmod, h137, h135, h136, h134, h133, hfl, hW⟩ := hA.p
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have hr : rN 16 ((sideBs a l).length - s) = (sideBs a l).length - i0 - 16 := by
    rw [h135, h134, lit_sub (by omega) (by decide)] at hc
    exact ofNat_inj (hN _ (by omega)) (hN _ (by omega)) hc
  have hr5 := h5 _ h135 (rN_le (by decide))
  have m16 := rN_mod (m := 16) (k := (sideBs a l).length - s)
  have m4 := rN_mod (m := 4) (k := (sideBs a l).length - s)
  have r4 := rN_le (m := 4) (k := (sideBs a l).length - s) (by decide)
  have r41 := rN_pos (m := 4) (k := (sideBs a l).length - s) (by decide)
  have k137 : g' 137 = g 137 := gv 137 (.var 137) (hg _ (List.mem_append_right _ List.mem_cons_self))
  have r4e : (remKS 4 (.var 137)).eval env = BitVec.ofNat 64 (rN 4 ((sideBs a l).length - s)) :=
    remKS_eval (env := env) (x := .var 137) (j := 2) h137 (by decide)
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * (i0 + 16) + 16) := by
    rw [gv 133 (subS (addS (.lit (oS l + 120)) (addS (stS l) (mul40S (.var 136)))) (.lit 120))
      (hg _ (List.mem_append_left _ List.mem_cons_self)),
      show ∀ x : Sym, (subS (addS (.lit (oS l + 120)) x) (.lit 120)).eval env = (addS (.lit (oS l)) x).eval env from
        fun x => by simp only [subS, addS, Sym.eval, add_apply, sub_apply]; exact lit_add_sub _ _ _,
      exit_eval hst (hA.fixed.regs .rsi) h136]
    congr 2
    omega
  have e136 : g' 136 = BitVec.ofNat 64 ((sideBs a l).length - s - rN 4 ((sideBs a l).length - s)) := by
    rw [gv 136 (subS (.var 137) (remKS 4 (.var 137)))
      (hg _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))]
    simp only [subS, Sym.eval, sub_apply]
    rw [r4e, show env.vars 137 = g 137 from rfl, h137,
      ofNat_sub (by omega)]
  have e134 : g' 134 + BitVec.ofNat 64 ((sideBs a l).length - (i0 + 16) - rN 4 ((sideBs a l).length - s)) = 0#64 := by
    rw [gv 134 (subS (addS (.var 136) (remKS 4 (.var 137))) (.var 137))
      (hg _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))]
    simp only [subS, addS, Sym.eval, sub_apply, add_apply]
    rw [r4e, show env.vars 137 = g 137 from rfl,
      show env.vars 136 = g 136 from rfl, h137, h136]
    refine sub_add_zero ?_
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1
    omega
  have hW' := wide_take h hS hl hA (rest := [(131, 8), (132, 16), (133, 608)]) (by rw [hrs]; rfl) hlab hd
    (w := 608) (b9 := 40 * i0 + 16) (i0 := i0) (by rw [Cut.regions_get, hrs]; simp [rsL, rsF_eq, h133]) (c := 16)
      (by omega)
    (fun m hm => ⟨40 * m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, by omega⟩)
    (fun o ho => by obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho; exact ⟨m, List.mem_range.mp hm, by omega⟩) (edgeSh_max hok)
    (by rw [hjB]; decide) (fun _ => flipT_eval h hS hA hrs hal hlab hd hfl) (by rw [hj]; exact hW)
  rw [hjB] at hW'
  have hfl' : Flips g' := flips_step (edgeSh_max hok) hfB (fun _ => hfl) (lcpi_words h hS hA hrs hal hlab hd).1
  have hst' : Start m0 l s g' := by
    rcases hst with ⟨h0, h1⟩ | ⟨h1, h139⟩
    · exact .inl ⟨h0, h1⟩
    · exact .inr ⟨h1, by rw [gv 139 _ (hk h1)]; exact h139⟩
  refine sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) htB hrsB halB hbB hroB hbornB
    (.inr ⟨133, 128, l, _, rfl, by decide, hl, e133, by omega, fun q hq => .inl ?_⟩)
    ⟨s, i0 + 16, hst', by omega, by omega, by omega, k137.trans h137, e136, e134, e133, hfl', hW'⟩
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨rfl, rfl, by decide, rfl⟩

omit [Host] in
/-- `-x` from `x + y = 0`. -/
theorem neg_of_add {x y : BitVec 64} (h : x + y = 0#64) : -x = y := neg_eq_of_add_eq_zero_right h

/-- **A four lanes' round**: back at `cF l` with four more blocks taken, the counter's negation down. -/
theorem f_round (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g st (rtRel σ0.own))
    {lf : Leaf} {gs : List (Nat × Sym)} (hok : edgeSh (cF l) (cF l) 9 gs os4 lf = true)
    (hg : ∀ q ∈ gsFF ++ kept [136, 137], q ∈ gs) (hk : l = 1 → (139, Sym.var 139) ∈ gs)
    (hl' : lf.Holds ((cF l).envAt k g st.data) k st') (hc : ¬BitVec.ofNat 64 4 + g 134 = 0#64) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l))
      (gOf (sigmaOf (cF l) (cF l) lf.S) ((cF l).envAt k g st.data)) st' (rtRel σ0.own) ∧
      (-gOf (sigmaOf (cF l) (cF l) lf.S) ((cF l).envAt k g st.data) 134).toNat < (-g 134).toNat := by
  set env := (cF l).envAt k g st.data
  set g' := gOf (sigmaOf (cF l) (cF l) lf.S) env
  obtain ⟨hrs, hal, hlab, hd, hb, hro, hborn, hj, hf, ht⟩ := cF_facts hl
  obtain ⟨-, -, s, i0, hst, hsi, hge, hmod, h137, h136, h134, h133, hfl, hW⟩ := hA.p
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have k136 : g' 136 = g 136 := gv 136 (.var 136) (hg _ (by decide))
  have k137 : g' 137 = g 137 := gv 137 (.var 137) (hg _ (by decide))
  have g160 := win160 hA hrs hal
  have hd4 : (sideBs a l).length - i0 - rN 4 ((sideBs a l).length - s) ≠ 4 := fun he => hc (by
    rw [BitVec.add_comm, ← h134, he])
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * (i0 + 4) + 16) := by
    rw [gv 133 (subS (addS (.lit 160) (.var 160)) (.lit 120)) (hg _ (by decide))]
    simp only [subS, addS, Sym.eval, add_apply, sub_apply]
    rw [show env.vars 160 = g 160 from rfl, g160, lit_win, h133, off_add]
    congr 2
  have e134 : g' 134 = BitVec.ofNat 64 4 + g 134 := by
    rw [gv 134 (addS (.lit 4) (.var 134)) (hg _ (by decide))]
    simp only [addS, Sym.eval, add_apply]
    rfl
  have e134' : g' 134 + BitVec.ofNat 64 ((sideBs a l).length - (i0 + 4) - rN 4 ((sideBs a l).length - s)) = 0#64 := by
    rw [e134, BitVec.add_comm (BitVec.ofNat 64 4), BitVec.add_assoc, ← BitVec.ofNat_add, ← h134]
    congr 2
    omega
  have hW' := wide_take h hS hl hA (rest := [(131, 8), (132, 16), (133, 128)]) (by rw [hrs]; rfl) hlab hd
    (w := 128) (b9 := 40 * i0 + 16) (i0 := i0) (by rw [Cut.regions_get, hrs]; simp [rsL, rsF_eq, h133]) (c := 4)
      (by omega)
    (fun m hm => ⟨40 * m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, by omega⟩)
    (fun o ho => by obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho; exact ⟨m, List.mem_range.mp hm, by omega⟩) (edgeSh_max hok)
    (by rw [hj]; decide) (fun _ => flipT_eval h hS hA hrs hal hlab hd hfl) (by rw [hj]; exact hW)
  rw [hj] at hW'
  have hfl' : Flips g' := flips_step (edgeSh_max hok) hf (fun _ => hfl) (lcpi_words h hS hA hrs hal hlab hd).1
  have hst' : Start m0 l s g' := by
    rcases hst with ⟨h0, h1⟩ | ⟨h1, h139⟩
    · exact .inl ⟨h0, h1⟩
    · exact .inr ⟨h1, by rw [gv 139 _ (hk h1)]; exact h139⟩
  refine ⟨sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) ht hrs hal hb hro hborn
    (.inr ⟨133, 128, l, _, rfl, by decide, hl, e133, by omega, fun q hq => .inl ?_⟩)
    ⟨s, i0 + 4, hst', by omega, by omega, by omega, k137.trans h137, k136.trans h136, e134', e133, hfl', hW'⟩, ?_⟩
  · simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, rfl, by decide, rfl⟩
  · rw [neg_of_add e134', neg_of_add h134, toNat_lt64 (hN _ (by omega)), toNat_lt64 (hN _ (by omega))]
    omega

/-- **Out of the four lanes' loop to the scalar loop.** -/
theorem f_exitS (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g st (rtRel σ0.own))
    {lf : Leaf} {gs : List (Nat × Sym)} (hok : edgeSh (cF l) (cS1 l) 9 gs os4 lf = true)
    (hg : ∀ q ∈ gsVS l, q ∈ gs) (hl' : lf.Holds ((cF l).envAt k g st.data) k st')
    (hc : BitVec.ofNat 64 4 + g 134 = 0#64) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l))
      (gOf (sigmaOf (cF l) (cS1 l) lf.S) ((cF l).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (cF l).envAt k g st.data
  set g' := gOf (sigmaOf (cF l) (cS1 l) lf.S) env
  obtain ⟨hrs, hal, hlab, hd, -, -, -, hj, -, -⟩ := cF_facts hl
  obtain ⟨hrsB, halB, -, -, hbB, hroB, hbornB⟩ := cS1_facts hl
  obtain ⟨hjB, -, htB⟩ := cS1_i hl
  obtain ⟨-, -, s, i0, hst, hsi, hge, hmod, h137, h136, h134, h133, hfl, hW⟩ := hA.p
  have hN := fits h hl
  have gv : ∀ j v, (j, v) ∈ gs → g' j = v.eval env := fun j v hq => edgeSh_g hok hq env
  have hd4 : (sideBs a l).length - i0 - rN 4 ((sideBs a l).length - s) = 4 := by
    have e := (neg_of_add h134).symm.trans (neg_of_add (by rw [BitVec.add_comm]; exact hc))
    exact ofNat_inj (hN _ (by omega)) (hN _ (by omega)) e
  have hr1 := rN_pos (m := 4) (k := (sideBs a l).length - s) (by decide)
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * (i0 + 4) + 16) := by
    rw [gv 133 (addS (.lit (oS l)) (addS (stS l) (mul40S (.var 136)))) (hg _ List.mem_cons_self), exit_eval hst
        (hA.fixed.regs .rsi) h136]
    congr 2
    omega
  have e134 : g' 134 = BitVec.ofNat 64 ((sideBs a l).length - (i0 + 4)) := by
    rw [gv 134 (subS (.var 137) (.var 136)) (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))]
    simp only [subS, Sym.eval, sub_apply]
    rw [show env.vars 137 = g 137 from rfl, show env.vars 136 = g 136 from rfl, h137, h136, ofNat_sub (by omega)]
    congr 1
    omega
  have hW' := wide_take h hS hl hA (rest := [(131, 8), (132, 16), (133, 128)]) (by rw [hrs]; rfl) hlab hd
    (w := 128) (b9 := 40 * i0 + 16) (i0 := i0) (by rw [Cut.regions_get, hrs]; simp [rsL, rsF_eq, h133]) (c := 4)
      (by omega)
    (fun m hm => ⟨40 * m, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, by omega⟩)
    (fun o ho => by obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho; exact ⟨m, List.mem_range.mp hm, by omega⟩) (edgeSh_max hok)
    (by rw [hjB]; rfl) (fun _ => flipT_eval h hS hA hrs hal hlab hd hfl) (by rw [hj]; exact hW)
  rw [hjB] at hW'
  exact sh_edge h hS hA (fun _ => lab_ghosts hA.m hrs hal rfl) hok hl' (by decide) htB hrsB halB hbB hroB hbornB
    (.inr ⟨133, 8, l, _, rfl, by decide, hl, e133, by omega, fun q hq => by cases hq⟩)
    ⟨i0 + 4, by omega, e133, (congrArg BitVec.toNat e134).trans (toNat_lt64 (hN _ (by omega))), hW'⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- A leaf at a cut returns nowhere. -/
theorem retOk_at {env : Env} {lf : Leaf} (h : ∃ j, lf.stop = .at j) :
    lf.stop.RetOk env k := by
  obtain ⟨j, hj⟩ := h
  rw [hj]
  trivial

/-- **The sixteen lanes' loop, one step**, from its walk's three leaves: a round, or out to the scalar loop or the
four lanes'. -/
theorem v_step (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat}
    (hl : l < 2) {lf0 lf1 lf2 : Leaf} (hw : run code jumpTargets cutsSh (cV l).i (cV l).S = some [lf0, lf1, lf2])
    (t0 : ∃ j, lf0.stop = .at j) (t1 : ∃ j, lf1.stop = .at j) (t2 : ∃ j, lf2.stop = .at j)
    (c0 : lf0.conds = [(vC, true)]) (c1 : lf1.conds = [(r5C, true), (vC, false)])
    (c2 : lf2.conds = [(r5C, false), (vC, false)]) {gs0 gs1 gs2 : List (Nat × Sym)}
    (e0 : edgeSh (cV l) (cV l) 9 gs0 os16 lf0 = true) (e1 : edgeSh (cV l) (cS1 l) 9 gs1 os16 lf1 = true)
    (e2 : edgeSh (cV l) (cF l) 9 gs2 os16 lf2 = true) (g0 : ∀ q ∈ gsVV ++ kept [135, 136, 137], q ∈ gs0)
    (g1 : ∀ q ∈ gsVS l, q ∈ gs1) (g2 : ∀ q ∈ gsVF l ++ kept [137], q ∈ gs2)
    (k0 : l = 1 → (139, Sym.var 139) ∈ gs0) (k2 : l = 1 → (139, Sym.var 139) ∈ gs2) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g' st' (rtRel σ0.own) ∧
        (g' 134).toNat < (g 134).toNat) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g' st' (rtRel σ0.own)) st
          := by
  obtain ⟨-, -, s, i0, -, -, -, -, -, h135, -⟩ := hA.p
  have hr16 := rN_le (m := 16) (k := (sideBs a l).length - s) (by decide)
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) hw
    ⟨retOk_at t0, retOk_at t1, retOk_at t2, trivial⟩ ⟨fun st' hl' => ?_, fun st' hl' => ?_, fun st' hl' => ?_, trivial⟩
  · have hc := hl'.2.1
    rw [c0] at hc
    have := vC_eval hc.1
    simp only [Bool.true_eq_false, eq_iff_iff, iff_false] at this
    exact .done _ (.inl ⟨_, v_round h hS hl hA e0 g0 k0 hl' this⟩)
  · have hc := hl'.2.1
    rw [c1] at hc
    have := vC_eval hc.2.1
    simp only [eq_iff_iff, iff_true] at this
    exact .done _ (.inr (.inl ⟨_, v_exitS h hS hl hA e1 g1 hl' this⟩))
  · have hc := hl'.2.1
    rw [c2] at hc
    have := vC_eval hc.2.1
    simp only [eq_iff_iff, iff_true] at this
    refine .done _ (.inr (.inr ⟨_, v_exitF h hS hl hA e2 g2 k2 hl' this fun r hv hr => ?_⟩))
    have := r5C_eval hc.1 hv hr
    simpa using this

/-- **The sixteen lanes' loop, one step**, both sides. -/
theorem v_stepL (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat}
    (hl : l < 2) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g' st' (rtRel σ0.own) ∧
        (g' 134).toNat < (g 134).toNat) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g' st' (rtRel σ0.own)) st
          := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
  · have hw := wV0_ok
    rw [wV0] at hw
    simp only [Option.all] at hw
    obtain ⟨e0, hw⟩ := walkSh_some hw
    obtain ⟨e1, hw⟩ := walkSh_some hw
    obtain ⟨e2, -⟩ := walkSh_some hw
    exact v_step hp h hS hl wV0 ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ rfl rfl rfl e0 e1 e2 (fun _ h => h) (fun _ h => h)
        (fun _ h => h)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hA
  · have hw := wV1_ok
    rw [wV1] at hw
    simp only [Option.all] at hw
    obtain ⟨e0, hw⟩ := walkSh_some hw
    obtain ⟨e1, hw⟩ := walkSh_some hw
    obtain ⟨e2, -⟩ := walkSh_some hw
    exact v_step hp h hS hl wV1 ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ rfl rfl rfl e0 e1 e2 (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
      (fun _ => List.mem_append_right _ List.mem_cons_self) (fun _ => List.mem_append_right _ List.mem_cons_self) hA

/-- **The four lanes' loop, one step**, from its walk's two leaves: a round, or out to the scalar loop. -/
theorem f_step (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat}
    (hl : l < 2) {lf0 lf1 : Leaf} (hw : run code jumpTargets cutsSh (cF l).i (cF l).S = some [lf0, lf1])
    (t0 : ∃ j, lf0.stop = .at j) (t1 : ∃ j, lf1.stop = .at j) (c0 : lf0.conds = [(fC, true)]) (c1 : lf1.conds =
      [(fC, false)]) {gs0 gs1 : List (Nat × Sym)}
    (e0 : edgeSh (cF l) (cF l) 9 gs0 os4 lf0 = true) (e1 : edgeSh (cF l) (cS1 l) 9 gs1 os4 lf1 = true)
    (g0 : ∀ q ∈ gsFF ++ kept [136, 137], q ∈ gs0) (g1 : ∀ q ∈ gsVS l, q ∈ gs1)
    (k0 : l = 1 → (139, Sym.var 139) ∈ gs0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g' st' (rtRel σ0.own) ∧
        (-g' 134).toNat < (-g 134).toNat) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g' st' (rtRel σ0.own)) st
          := by
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) hw ⟨retOk_at t0, retOk_at t1, trivial⟩
    ⟨fun st' hl' => ?_, fun st' hl' => ?_, trivial⟩
  · have hc := hl'.2.1
    rw [c0] at hc
    have := fC_eval hc.1
    simp only [Bool.true_eq_false, eq_iff_iff, iff_false] at this
    exact .done _ (.inl ⟨_, f_round h hS hl hA e0 g0 k0 hl' this⟩)
  · have hc := hl'.2.1
    rw [c1] at hc
    have := fC_eval hc.1
    simp only [eq_iff_iff, iff_true] at this
    exact .done _ (.inr ⟨_, f_exitS h hS hl hA e1 g1 hl' this⟩)

/-- **The four lanes' loop, one step**, both sides. -/
theorem f_stepL (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat}
    (hl : l < 2) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g' st' (rtRel σ0.own) ∧
        (-g' 134).toNat < (-g 134).toNat) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g' st' (rtRel σ0.own)) st
          := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
  · have hw := wF0_ok
    rw [wF0] at hw
    simp only [Option.all] at hw
    obtain ⟨e0, hw⟩ := walkSh_some hw
    obtain ⟨e1, -⟩ := walkSh_some hw
    exact f_step hp h hS hl wF0 ⟨_, rfl⟩ ⟨_, rfl⟩ rfl rfl e0 e1 (fun _ h => h) (fun _ h => h) (fun h => absurd h
        (by decide)) hA
  · have hw := wF1_ok
    rw [wF1] at hw
    simp only [Option.all] at hw
    obtain ⟨e0, hw⟩ := walkSh_some hw
    obtain ⟨e1, -⟩ := walkSh_some hw
    exact f_step hp h hS hl wF1 ⟨_, rfl⟩ ⟨_, rfl⟩ rfl rfl e0 e1 (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_left _ h) (fun _ => List.mem_append_right _ List.mem_cons_self) hA

/-- **The four lanes' loop**: from its head, at the scalar loop's. -/
theorem f_loop (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat}
    (hl : l < 2) : ∀ j g st, (-g 134).toNat = j →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cF l) (PSh rt σ0 m0 a n (EF m0 a l)) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g',
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g' st' (rtRel σ0.own)) st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hj hA
    refine Eventually.bind (f_stepL hp h hS hl hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hlt⟩ | h1
    · exact ih _ (hj ▸ hlt) g1 st1 rfl hA1
    · exact .done _ h1

/-- **The vector loops**: from the sixteen lanes' head, at the scalar loop's (through the four lanes' or not). -/
theorem v_loop (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat}
    (hl : l < 2) : ∀ j g st, (g 134).toNat = j →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cV l) (PSh rt σ0 m0 a n (EV m0 a l)) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g',
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g' st' (rtRel σ0.own)) st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hj hA
    refine Eventually.bind (v_stepL hp h hS hl hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hlt⟩ | h1 | ⟨g1, hA1⟩
    · exact ih _ (hj ▸ hlt) g1 st1 rfl hA1
    · exact .done _ h1
    · exact f_loop hp h hS hl _ g1 st1 rfl hA1

end

end

end ProverAsm.Bus.X64.Balance
