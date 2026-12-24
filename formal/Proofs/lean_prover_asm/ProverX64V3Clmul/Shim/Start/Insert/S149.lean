module

public import ProverX64V3Clmul.Shim.Start.Insert.S116

/-!
# The hint map's `insert`: the slot

- `step149`: the search's slot (`c149`), its control byte read: special, `find_insert_slot`'s slot
  (`c153`); full (a small table, through the trailing bytes), the fix-up (`c198`).
- `step198`: the fix-up: the first special byte of the group at 0 (`Rep.fixup_full`), to `c202`.
- `step202`: the fix-up's slot, its control byte read (`c153`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)
open ProverX64V3Clmul.Pool.Fixups (byteV)

public section

variable [Host] {k : Nat} {c : Ctx}

/-! ## A control byte -/

/-- A byte's load. -/
theorem load1 {env : Env} {b : UInt8} (h : env.mem0.get? (env.base 5) = some b) :
    env.load 5 0 1 = BitVec.ofNat 64 b.toNat := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  unfold ProverAsm.Runtime.wordOf
  simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    BitVec.add_zero, h, Option.getD_some, Nat.pow_zero, Nat.mul_one, Nat.add_zero]

/-- The slot's control byte, zero-extended (`movzbl`). -/
theorem eval_b8 {env : Env} {b : UInt8} (h : env.mem0.get? (env.base 5) = some b) :
    (b8.eval env).toNat = b.toNat := by
  have hb : b.toNat < 2 ^ 8 := b.toNat_lt
  show (UnOp.apply (.zext .W8) .W32 (env.load 5 0 1)).toNat = _
  rw [load1 h, UnOp.apply, toNat_ext, BitVec.toNat_setWidth, toNat_low, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)), Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))]

/-- Its top bit (`testb`, `jns`). -/
theorem eval_zS {env : Env} {b : UInt8} (h : env.mem0.get? (env.base 5) = some b) :
    zS.eval env = decide (0x80 ≤ b.toNat) := by
  have hb : b.toNat < 2 ^ 8 := b.toNat_lt
  show (low .W8 (BinOp.apply .and .W8 (b8.eval env) (b8.eval env))).msb = _
  rw [BinOp.apply, low_ext, BitVec.and_self, BitVec.msb_eq_decide, toNat_low, eval_b8 h]
  simp only [Width.bits]
  rw [Nat.mod_eq_of_lt hb]

/-- The slot's byte, read off the frame. -/
theorem Facts.slotByte (he : Facts c) {env : Env} (hs : SameOutside c.m0.dmem env.mem0 (FrW c))
    {x : BitVec 64} (hb : env.base 5 = c.ctrl + x) (hx : x.toNat ≤ c.M) :
    env.mem0.get? (env.base 5) = some (c.t.ctrl x.toNat) := by
  rw [hb, ← ofNat_toNat64 x, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  exact he.ctrlByte hs (by omega)

/-- The slot's base, by a cut's alias `slotA`. -/
theorem baseSlot {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) (Hp c) A P g st)
    (hl : A.S.aliases.lookup slotA = some (5, 0)) :
    (A.envAt k g st.data).base 5 = g 20 + g 25 := by
  have := hA.m.aliases _ _ _ hl
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at this
  rw [← this]
  show BinOp.apply .add .W64 (g 20) (g 25) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The alias of a slot's byte. -/
theorem alSlot {B : Cut2} (hal : B.aliases = [(slotA, 5, 0)]) (hrs : B.rs[5]? = some (34, 1))
    {g' : Nat → BitVec 64} {d : MachineData} (h : g' 34 = g' 20 + g' 25) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) =
      (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g' 20) (g' 25) = (B.envAt k g' d).base 5 + BitVec.ofInt 64 0
  rw [envAt_base hrs, h]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

/-! ## The steps -/

/-- **The search's slot**: special, the insert slot; full, the fix-up. -/
theorem step149 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c149 (P149 c) g st) : Goal k c 4 g st := by
  obtain ⟨hgb, hsl⟩ := hA.p
  have hgb' := hgb
  obtain ⟨hdf, hso, h20, h21, h26, h31⟩ := hgb'
  set env := c149.envAt k g st.data with henv
  have hs : SameOutside c.m0.dmem env.mem0 (FrW c) := hso
  have hle := Pos.slot_le hsl
  have hb5 : env.base 5 = c.ctrl + g 25 := by rw [baseSlot hA rfl, h20]
  have hbyte := he.slotByte hs hb5 hle
  have hb34 : g 34 = g 20 + g 25 := by
    rw [← envAt_base (k := k) (g := g) (d := st.data) (A := c149) (r := 5) (x := 34) (n := 1) rfl]
    exact baseSlot hA rfl
  have hwinA : ∀ r b n, 5 ≤ r → (c149.regions g)[r]? = some (b, n) → InBlk c b n :=
    win_one rfl (by
      rw [← envAt_base (k := k) (g := g) (d := st.data) (A := c149) (r := 5) (x := 34) (n := 1) rfl, hb5]
      exact he.win_slot hle)
  refine At2.walk hp hA w149_eq ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Full: the fix-up.
    have hz : (zS.not).eval env = true := hc.1
    rw [SBool.eval, eval_zS hbyte] at hz
    have hfull : c.t.Full (g 25).toNat := by
      unfold Full
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hz
      omega
    have hg' : gOf [] env = g := funext fun j ↦ by rw [gOf_keep rfl]; rfl
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok149a)
    refine .done _ (.inr ⟨5, g, ?_, by simp only [μ]; omega⟩)
    refine At2.edge' he cutOk149 cutOk198 rfl hA hm hpc ok149a rfl hg' (fun q hq ↦ by cases hq)
      hwinA (win_one rfl ?_) (app_one (Or.inl rfl)) ?_ ?_
      ⟨hgb.carry hm.df hsame rfl rfl rfl rfl, _, hsl, hfull⟩
    · rw [h20, ← BitVec.add_zero c.ctrl, show (0#64) = BitVec.ofNat 64 0 from rfl]
      exact he.win_ctrl (by decide) (by omega)
    · intro q hq
      simp only [c198, List.mem_singleton] at hq
      subst hq
      show g 20 = (c198.envAt k g st'.data).base 5 + BitVec.ofInt 64 0
      rw [envAt_base (A := c198) (r := 5) (x := 20) (n := 16) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · intro q hq
      simp only [c198, List.mem_singleton] at hq
      subst hq
      show (BinOp.apply .and .W64 ((c198.envAt k g st'.data).base 5 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 (16 - 1))).toNat < 1
      rw [envAt_base (A := c198) (r := 5) (x := 20) (n := 16) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, h20]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.toNat_and, show (16 - 1 : Nat) = 2 ^ 4 - 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod,
        he.tab.align]
      decide
  · -- Special: the insert slot.
    have hz : (zS.not).eval env = false := hc.1
    rw [SBool.eval, eval_zS hbyte] at hz
    have hnf : ¬ c.t.Full (g 25).toNat := by
      unfold Full
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hz
      omega
    set g' := gOf σ149 env with hg'
    have hk : ∀ j, σ149.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e35 : g' 35 = BitVec.ofNat 64 (c.t.ctrl (g 25).toNat).toNat := by
      rw [hg', gOf_given rfl]
      apply BitVec.eq_of_toNat_eq
      rw [eval_b8 hbyte, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (UInt8.toNat_lt _) (by decide))]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok149b)
    refine .done _ (.inr ⟨7, g', ?_, by simp only [μ]; omega⟩)
    refine At2.edge' he cutOk149 cutOk153 rfl hA hm hpc ok149b rfl hg'.symm (fun q hq ↦ by cases hq)
      hwinA (win_one rfl ?_) (app_one (Or.inl rfl))
      (alSlot rfl rfl (by rw [hk 34 rfl, hk 20 rfl, hk 25 rfl]; exact hb34))
      (fun q hq ↦ by simp [c153] at hq)
      ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl),
        by rw [hk 25 rfl]; exact findInsertSlot_of_not_full hsl hnf, by rw [e35, hk 25 rfl]⟩
    rw [hk 34 rfl, hb34, h20]
    exact he.win_slot hle

/-- **The fix-up**: the first special byte of the group at 0. -/
theorem step198 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c198 (P198 c) g st) : Goal k c 5 g st := by
  obtain ⟨hgb, i0, hsl, hfull⟩ := hA.p
  have hgb' := hgb
  obtain ⟨hdf, hso, h20, h21, h26, h31⟩ := hgb'
  set env := c198.envAt k g st.data with henv
  have hs : SameOutside c.m0.dmem env.mem0 (FrW c) := hso
  have hb5 : env.base 5 = c.ctrl + BitVec.ofNat 64 0 := by
    have := hA.m.aliases _ _ _ (show c198.S.aliases.lookup (v 20) = some (5, 0) from rfl)
    have e : env.base 5 = g 20 := by
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at this
      exact this.symm
    rw [e, h20]
    exact (BitVec.add_zero _).symm
  obtain ⟨h16, j0, hfs0, hfis⟩ := he.rep.fixup_full hsl hfull
  obtain ⟨hj0le, -, -⟩ := he.rep.findInsertSlot_spec hfis
  set X := ((movmskB 16 grpL).eval env).toNat with hXd
  have hX : ∀ q, X.testBit q = (decide (q < 16) && decide (0x80 ≤ (c.t.ctrl (0 + q)).toNat)) := by
    intro q
    rw [hXd, spMsk_bit]
    by_cases hq : q < 16
    · rw [he.grpByteV hs hb5 (Nat.zero_le _) hq]
    · simp [hq]
  have hXlt : X < 2 ^ 16 := msk_lt _
  have hXne : X ≠ 0 := fun h0 ↦ by
    obtain ⟨hj16, hsp⟩ := firstSpecial_some hfs0
    have := hX j0
    rw [h0, Nat.zero_testBit, decide_eq_true hj16, decide_eq_true hsp] at this
    exact absurd this (by decide)
  have hctz : (BitVec.ofNat 32 X).ctz.toNat = j0 := by
    have := firstSpecial_of_mask hX hXlt hXne
    rw [hfs0] at this
    exact (Option.some.inj this).symm
  have e0 : (sp0.eval env).toNat = j0 := by
    rw [sp0, eval_ctz (ofNat_toNat64 _).symm hXlt, hctz]
  refine At2.walk hp hA w198_eq ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  set g' := gOf σ198 env with hg'
  have hk : ∀ j, σ198.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
  have e25 : g' 25 = sp0.eval env := by rw [hg', gOf_given rfl]
  have e34 : g' 34 = g 20 + sp0.eval env := by
    rw [hg', gOf_given rfl]
    show BinOp.apply .add .W64 (g 20) (sp0.eval env) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok198)
  refine .done _ (.inr ⟨6, g', ?_, by simp only [μ]; omega⟩)
  refine At2.edge' he cutOk198 cutOk202 rfl hA hm hpc ok198 rfl hg'.symm (fun q hq ↦ by cases hq)
    (win_one rfl ?_) (win_one rfl ?_) (app_one (Or.inl rfl))
    (alSlot rfl rfl (by rw [e34, hk 20 rfl, e25])) (fun q hq ↦ by simp [c202, c149] at hq)
    ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl),
      by rw [e25, e0]; exact hfis⟩
  · rw [h20, ← BitVec.add_zero c.ctrl, show (0#64) = BitVec.ofNat 64 0 from rfl]
    exact he.win_ctrl (by decide) (by have := he.M_lt; omega)
  · rw [e34, h20]
    exact he.win_slot (by rw [e0]; exact hj0le)

/-- **The fix-up's slot**: its control byte read. -/
theorem step202 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c202 (P202 c) g st) : Goal k c 6 g st := by
  obtain ⟨hgb, hfis⟩ := hA.p
  have hgb' := hgb
  obtain ⟨hdf, hso, h20, h21, h26, h31⟩ := hgb'
  set env := c202.envAt k g st.data with henv
  have hs : SameOutside c.m0.dmem env.mem0 (FrW c) := hso
  have hle := (he.rep.findInsertSlot_spec hfis).1
  have hb5 : env.base 5 = c.ctrl + g 25 := by rw [baseSlot hA rfl, h20]
  have hbyte := he.slotByte hs hb5 hle
  refine At2.walk hp hA w202_eq ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  set g' := gOf σ149 env with hg'
  have hk : ∀ j, σ149.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
  have e35 : g' 35 = BitVec.ofNat 64 (c.t.ctrl (g 25).toNat).toNat := by
    rw [hg', gOf_given rfl]
    apply BitVec.eq_of_toNat_eq
    rw [eval_b8 hbyte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (UInt8.toNat_lt _) (by decide))]
  have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok202)
  have hb34 : g 34 = g 20 + g 25 := by
    rw [← envAt_base (k := k) (g := g) (d := st.data) (A := c202) (r := 5) (x := 34) (n := 1) rfl]
    exact baseSlot hA rfl
  refine .done _ (.inr ⟨7, g', ?_, by simp only [μ]; omega⟩)
  refine At2.edge' he cutOk202 cutOk153 rfl hA hm hpc ok202 rfl hg'.symm (fun q hq ↦ by cases hq)
    (win_one rfl ?_) (win_one rfl ?_) (app_one (Or.inl rfl))
    (alSlot rfl rfl (by rw [hk 34 rfl, hk 20 rfl, hk 25 rfl]; exact hb34))
    (fun q hq ↦ by simp [c153] at hq)
    ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl),
      by rw [hk 25 rfl]; exact hfis, by rw [e35, hk 25 rfl]⟩
  · rw [hb34, h20]; exact he.win_slot hle
  · rw [hk 34 rfl, hb34, h20]; exact he.win_slot hle

end

end ProverX64V3Clmul.Shim.Start.Insert
