module

public import ProverAsm.Commit.X64.Rows.PlacesCuts
public import ProverAsm.Commit.X64.Rows.WholeSteps

/-!
# `rows` of a codeword kept before its deep layers: the regions, and one turn of a loop

Every cut has the seven regions `rs1` (`Std1`). With the words that a turn reads as the eighth region, it is a standard
cut with `N = 8` (`std1_cut`). `turn_leaf` is what a turn of `s` words writes, for any of the three loops, and
`to_turn` the edge to the head of a loop.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-! ## The masks -/

/-- The complement of the mask of `ls` low bits, as the code makes it. -/
def maskN (ls : Nat) : BitVec 64 := BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 ls)

theorem not_maskN {ls : Nat} (h : ls < 64) : (~~~maskN ls).toNat = 2 ^ ls - 1 := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 ls) = ls := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : ls < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hp : 2 ^ ls ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit : 2 ^ 64 = 2 ^ ls * 2 ^ (64 - ls) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hp1 : 0 < 2 ^ (64 - ls) := Nat.two_pow_pos _
  have hp0 : 0 < 2 ^ ls := Nat.two_pow_pos _
  have e : (maskN ls).toNat = 2 ^ 64 - 2 ^ ls := by
    simp only [maskN, BinOp.apply, low_W64, ext_W64]
    rw [hc, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (BitVec.ofNat 64 18446744073709551615).toNat = 2 ^ 64 - 1
      from rfl]
    have h1 : (2 ^ 64 - 1) * 2 ^ ls = 2 ^ 64 - 2 ^ ls + 2 ^ 64 * (2 ^ ls - 1) := by
      rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
      have : 2 ^ 64 ≤ 2 ^ 64 * 2 ^ ls := Nat.le_mul_of_pos_right _ hp0
      omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_not, e]
  omega

/-- The word that the code writes for a position. -/
theorem masked {ls q : Nat} (h : ls < 64) (hq : q < 2 ^ 64) :
    BinOp.apply .and .W64 (~~~maskN ls) (BitVec.ofNat 64 q) = BitVec.ofNat 64 (q % 2 ^ ls) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  have hle : q % 2 ^ ls ≤ q := Nat.mod_le _ _
  rw [BitVec.toNat_and, not_maskN h, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt (by omega), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

/-- The low bits of a count cleared: `n - n % 2^a`, in a word of `a + b` bits. -/
theorem and_high {n a b : Nat} (h : n < 2 ^ (a + b)) : n &&& ((2 ^ b - 1) * 2 ^ a) = n / 2 ^ a * 2 ^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  rcases Nat.lt_or_ge i a with hi | hi
  · simp [Nat.not_le.mpr hi]
  · rw [decide_eq_true hi, Nat.sub_add_cancel hi, Bool.true_and, Bool.true_and]
    rcases Nat.lt_or_ge (i - a) b with hb | hb
    · rw [decide_eq_true hb, Bool.and_true]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]

/-! ## The regions -/

/-- A cut of the arm: the regions `rs1`, then its own. -/
def Std1 (c : Cut2) : Bool := c.rs.take 7 == rs1 && c.labels == labs && DirtyOk 608 c &&
  c.aliases.lookup (.ptr 0 616) == some (6, 0)

section
variable [Host] {k : Nat} {rt : Runtime} {S N n : Nat} {σ0 : RtState} {ps : List Nat} {xs : List K}
  {w : BitVec 64} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
theorem std1_dirty (hc : Std1 c = true) : DirtyOk 608 c = true := by
  simp only [Std1, Bool.and_eq_true] at hc
  exact hc.1.2

omit [Host] in
theorem region1_get (hc : Std1 c = true) {i : Nat} (hi : i < 7) :
    (c.regions g)[i]? = (rs1[i]?).map fun p => (g p.1, p.2) := by
  simp only [Std1, Bool.and_eq_true, beq_iff_eq] at hc
  rw [Cut.regions_get, ← hc.1.1.1, List.getElem?_take_of_lt hi]

/-- **The seven regions**, each with its address. -/
theorem region1_eq (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    {i : Nat} (hi : i < 7) : (c.regions g)[i]? =
      [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24), (reg m0 .rsi, 48), (reg m0 .rdx, 72),
        (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m0) 8, 8)][i]? := by
  have hl : c.labels = labs := by simp only [Std1, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.2
  have ha : c.aliases.lookup (.ptr 0 616) = some (6, 0) := by
    simp only [Std1, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 hA
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h18 := hA.m.labels (gotLabel "malloc") 4 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  have h19 := hA.m.labels (gotLabel "memcpy") 5 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  rw [Env.base_eq (env := c.envAt k g st.data) (region1_get hc (by decide))] at h18 h19
  have h20 := hA.m.aliases (.ptr 0 616) 6 0 ha
  have b0 : (c.envAt k g st.data).base 0 = g 17 := Env.base_eq (region1_get hc (by decide))
  have b6 : (c.envAt k g st.data).base 6 = g 20 := Env.base_eq (region1_get hc (by decide))
  have h20 : g 20 = off (rspOf m0) 8 := by
    have h : (c.envAt k g st.data).base 0 + BitVec.ofInt 64 616 =
        (c.envAt k g st.data).base 6 + BitVec.ofInt 64 0 := h20
    rw [b0, b6, h17, show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.symm
  have h18 : g 18 = gotAddr "malloc" := h18
  have h19 : g 19 = gotAddr "memcpy" := h19
  rw [region1_get hc hi, ← h17, ← h5, ← h4, ← h3, ← h18, ← h19, ← h20]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- **A cut of the arm is a standard cut** with `N = 8`: its eighth region, if it has one, must be memory that the
function only reads. -/
theorem std1_cut (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (h7 : ∀ b z, (c.regions g)[7]? = some (b, z) → 0 < z ∧ ∀ i < z, Mine [] σ0 S m0 (b + BitVec.ofNat 64 i)) :
    StdCut 608 8 [1] [] σ0 S m0 c g := by
  have hO : ∀ x ∈ objs ps xs.length w m0, 0 < x.2 → 0 < x.2 ∧ NoWrap x.1 x.2 ∧
      ∀ j < x.2, Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 j) :=
    fun x hx h0 => ⟨h0, (hW.apart x hx).1.1, fun j hj => hW.mine hS hx hj⟩
  have hG : ∀ l ∈ runtimeSyms, 0 < 8 ∧ NoWrap (gotAddr l) 8 ∧
      ∀ j < 8, Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 j) :=
    fun l hl => ⟨by decide, (hW.rtPre.2.2.2.2.1.1 l hl).2.1, fun j hj => got_mine hW.rtPre hl hj⟩
  refine ⟨by rw [region1_eq hA hc (by decide)]; rfl, fun i b z hi0 hi hb => ?_, fun i hi b z hb => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rcases Nat.lt_or_ge i 7 with h | h
    · rw [region1_eq hA hc h] at hb
      match i, hi0, h with
      | 1, _, _ => cases hb; exact hO (reg m0 .rdi, 24) (by simp [objs]) (by simp)
      | 2, _, _ => cases hb; exact hO (reg m0 .rsi, 48) (by simp [objs]) (by simp)
      | 3, _, _ => cases hb; exact hO (reg m0 .rdx, 72) (by simp [objs]) (by simp)
      | 4, _, _ => cases hb; exact hG "malloc" (by simp [runtimeSyms])
      | 5, _, _ => cases hb; exact hG "memcpy" (by simp [runtimeSyms])
      | 6, _, _ => cases hb; exact ⟨by decide, hW.arg.1.1, fun i hi => hW.arg_mine hS hi⟩
    · obtain rfl : i = 7 := by omega
      exact ⟨(h7 b z hb).1, hA.wf.noWrap 7 b z hb, (h7 b z hb).2⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [region1_eq hA hc (by decide)] at hb
    cases hb
    exact (hW.apart (reg m0 .rdi, 24) (by simp [objs])).2.2

/-! ## The places -/

omit [Host] in
/-- The words `f 0` to `f (i - 1)` are in the block at `p`. -/
def LowF (f : Nat → Nat) (p : BitVec 64) (i : Nat) (d : DataMem) : Prop := ∀ j < i, UsizeAt d (off p (8 * j)) (f j)

/-- A block of `cnt` words, live, with its first `i` words. -/
def PlacesF (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (cnt : Nat) (f : Nat → Nat) (i : Nat) (p : BitVec 64)
    (d : MachineData) : Prop :=
  Buf1 rt σ0 m0 cnt p d ∧ LowF f p i d.dmem

omit [Host] in
/-- The first `i` places, `ls` low bits of each position, are in the block at `p`. -/
abbrev Low (ps : List Nat) (ls : Nat) (p : BitVec 64) (i : Nat) (d : DataMem) : Prop :=
  LowF (fun j => ps.getD j 0 % 2 ^ ls) p i d

/-- The block of the places, live, with its first `i` words. -/
abbrev PlacesAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ps : List Nat) (ls i : Nat) (p : BitVec 64)
    (d : MachineData) : Prop :=
  PlacesF rt σ0 m0 ps.length (fun j => ps.getD j 0 % 2 ^ ls) i p d

/-- A cut of a loop of `s` words a turn. -/
def TurnOk (s : Nat) (c : Cut2) : Bool := Std1 c && c.rs == rs1 ++ [(32, 8 * s), (33, 8 * s)] &&
  c.ro == [2, 3, 4, 5, 6, 7] && c.born == [8]

/-- The turn at place `i` of a loop of `s` words: where its two regions are. -/
def TurnAt (m0 : MachineData) (cnt s i : Nat) (g : Nat → BitVec 64) : Prop :=
  i + s ≤ cnt ∧ g 32 = off (reg m0 .r9) (8 * i) ∧ g 33 = off (g 24) (8 * i)

omit [Host] in
theorem turn_region {s : Nat} (hc : TurnOk s c = true) {r : Nat} (hr : 7 ≤ r) {b : BitVec 64} {z : Nat}
    (h : (c.regions g)[r]? = some (b, z)) : r = 7 ∧ b = g 32 ∧ z = 8 * s ∨ r = 8 ∧ b = g 33 ∧ z = 8 * s := by
  simp only [TurnOk, Bool.and_eq_true, beq_iff_eq] at hc
  have hl := regions_lt (B := c.toCut) h
  rw [Cut.regions_get, hc.1.1.2] at h
  have hl' : c.rs.length = 9 := by rw [hc.1.1.2]; rfl
  obtain rfl | rfl : r = 7 ∨ r = 8 := by omega
  · cases h; exact .inl ⟨rfl, rfl, rfl⟩
  · cases h; exact .inr ⟨rfl, rfl, rfl⟩

/-- The words that a turn reads are the function's to read. -/
theorem turn_mine (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {s i : Nat} (hT : TurnAt m0 ps.length s i g)
    {j : Nat} (hj : j < 8 * s) : Mine [] σ0 S m0 (g 32 + BitVec.ofNat 64 j) := by
  rw [hT.2.1, off, addr_add]
  have := hT.1
  exact hW.mine hS (x := (reg m0 .r9, 8 * ps.length)) (by simp [objs]) (by show 8 * i + j < 8 * ps.length; omega)

theorem turn_std (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {s i : Nat} (hs : 0 < s)
    (hc : TurnOk s c = true) (hT : TurnAt m0 ps.length s i g)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) :
    StdCut 608 8 [1] [] σ0 S m0 c g := by
  have hc1 : Std1 c = true := by simp only [TurnOk, Bool.and_eq_true] at hc; exact hc.1.1.1
  refine std1_cut hW hS hA hc1 fun b z hb => ?_
  obtain ⟨-, rfl, rfl⟩ := (turn_region hc (Nat.le_refl 7) hb).resolve_right fun h => absurd h.1 (by decide)
  exact ⟨by omega, fun j hj => turn_mine hW hS hT hj⟩

/-- A position that a turn reads. -/
theorem turn_load (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {s i t : Nat}
    (hc : TurnOk s c = true) (hT : TurnAt m0 ps.length s i g) (ht : t < s)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) :
    (Sym.load 7 (8 * t) 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 (ps.getD (i + t) 0) := by
  have hc1 : Std1 c = true := by simp only [TurnOk, Bool.and_eq_true] at hc; exact hc.1.1.1
  have hr : c.rs = rs1 ++ [(32, 8 * s), (33, 8 * s)] := by
    simp only [TurnOk, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.2
  have b7 : (c.envAt k g st.data).base 7 = off (reg m0 .r9) (8 * i) := by
    rw [← hT.2.1]
    exact Env.base_eq (n := 8 * s) (by show (c.regions g)[7]? = _; rw [Cut.regions_get, hr]; rfl)
  have h1 := hT.1
  have hi : i + t < ps.length := by omega
  refine load_usize b7 ?_
  rw [off, off, addr_add, ← Nat.mul_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hW.usize_at hS hA (std1_dirty hc1) (x := (reg m0 .r9, 8 * ps.length)) (by simp [objs])
    (by show 8 * (i + t) + 8 ≤ 8 * ps.length; omega) (hW.pos _ hi)

/-- **What a leaf leaves alone**: a byte that was the runtime's or no data memory at the entry, off the regions from 8
on. -/
theorem lim1_fixed (hC : Ctx 608 S [] σ0 m0) (hstd : StdCut 608 8 [1] [] σ0 S m0 c g)
    {lim : List (Nat × Nat × Nat)} (hl : WriteOk 8 [1] c lim = true) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) lim a) (ha : σ0.own a ∨ Unm m0 a) :
    ∃ r, 8 ≤ r ∧ ∃ b z, (c.regions g)[r]? = some (b, z) ∧ ∃ i < z, a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases Nat.lt_or_ge q.1 8 with h8 | h8
  · obtain ⟨-, hok⟩ := reg0_ok (k := k) (d := d) hC hstd h8 hb
    rcases ha with h | h
    · exact absurd h (hok i hi).2
    · have := (hok i hi).1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · exact ⟨q.1, h8, b, sz, hb', i, hi, rfl⟩

/-- A part of a live block is off the GOT slots. -/
theorem gotApart_sub {b : BitVec 64} {z o z' : Nat} (h : GotApart b z) (hz : z ≤ 2 ^ 64)
    (hle : o + z' ≤ z) : GotApart (b + BitVec.ofNat 64 o) z' := fun l hl i hi hr => by
  obtain ⟨j, hj, he⟩ := InRange.exists hr
  rw [addr_add] at he
  exact blk_not_got h hz (by omega : o + j < z) hl hi he.symm

/-- **One turn**: `s` more words. `v t` is the word that the turn writes at place `t` of region 8. -/
theorem turn_leafF (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {s i : Nat} {f : Nat → Nat}
    (hf : ∀ j < ps.length, f j < 2 ^ 64) (hs : 0 < s)
    (hc : TurnOk s c = true) (hT : TurnAt m0 ps.length s i g)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hp : PlacesF rt σ0 m0 ps.length f i (g 24) st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk 8 [1] c lim = true) {v : Nat → Sym}
    (hv : ∀ t < s, (∀ u < 8, findWrite 8 (8 * t + u) Sy.mem = some (v t, u)) ∧
      (v t).eval (c.envAt k g st.data) = BitVec.ofNat 64 (f (i + t))) :
    PlacesF rt σ0 m0 ps.length f (i + s) (g 24) st1.data := by
  have hC := hW.ctx hS
  have hstd := turn_std hW hS hs hc hT hA
  have hcl := hW.cnt_lt
  obtain ⟨⟨h0, h8, σ, hrt, hlive, hnb⟩, hlow⟩ := hp
  have hT1 := hT.1
  have hsub := NewBlk.sub hnb (o := 8 * i) (n' := 8 * s) (by omega) (by omega)
  have hga : GotApart (g 24) (8 * ps.length) := hrt.1.2.2.2.1 _ (by rw [hlive]; exact List.mem_cons_self)
  have h33 : g 33 = g 24 + BitVec.ofNat 64 (8 * i) := hT.2.2
  have hreg8 : (c.envAt k g st.data).regions[8]? = some (g 33, 8 * s) := by
    simp only [TurnOk, Bool.and_eq_true, beq_iff_eq] at hc
    show (c.regions g)[8]? = _
    rw [Cut.regions_get, hc.1.1.2]; rfl
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw hl hrt fun r hr b z hb => by
    obtain ⟨-, rfl, rfl⟩ := (turn_region hc (by omega) hb).resolve_left fun h => by omega
    rw [h33]
    exact ⟨by omega, gotApart_sub hga (by omega) (by omega), fun j hj => (hsub.2.2 j hj).2⟩
  refine ⟨⟨h0, h8, σ, hrt1, hlive, hnb.kept (hm.kept_ro hA.wf)⟩, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j i with h | h
  · -- a place of an earlier turn
    refine UsizeAt.of_eq (hlow j h) fun u hu => ?_
    rw [off, addr_add]
    refine hm.sameOutside_within hA.wf hw _ fun hin => ?_
    obtain ⟨r, hr, b, z, hb, t, ht, he⟩ := lim1_fixed hC hstd hl hin (hnb.2.2 _ (by omega)).1
    obtain ⟨-, rfl, rfl⟩ := (turn_region hc (by omega) hb).resolve_left fun h => by omega
    have hnw := hnb.2.1
    unfold NoWrap at hnw
    rw [h33, addr_add] at he
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · -- a place of this turn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have ht : t < s := by omega
    obtain ⟨hfw, hev⟩ := hv t ht
    have hu := usize_leaf (off := 8 * t) (v := v t) hm hreg8 (by omega) hfw
    have hq : f (i + t) < 2 ^ 64 := hf _ (by omega)
    rw [hev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq, h33, addr_add, ← Nat.mul_add] at hu
    exact hu

/-- **One turn of the places' loops.** -/
theorem turn_leaf (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {s i ls : Nat} (hs : 0 < s)
    (hc : TurnOk s c = true) (hT : TurnAt m0 ps.length s i g)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hp : PlacesAt rt σ0 m0 ps ls i (g 24) st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk 8 [1] c lim = true) {v : Nat → Sym}
    (hv : ∀ t < s, (∀ u < 8, findWrite 8 (8 * t + u) Sy.mem = some (v t, u)) ∧
      (v t).eval (c.envAt k g st.data) = BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ ls)) :
    PlacesAt rt σ0 m0 ps ls (i + s) (g 24) st1.data := by
  refine turn_leafF (f := fun j => ps.getD j 0 % 2 ^ ls) hW hS (fun j hj => ?_) hs hc hT hA hp hm hw hl hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hW.pos j hj).1

/-! ## The edges -/

/-- **The bytes that a leaf may have changed**, in the target's terms: the frame, or the new block. -/
theorem turn_cov (hc : Std1 c = true)
    {B : Cut2} {g' : Nat → BitVec 64} {d' : MachineData} (hB : Std1 B = true) (hd : B.dirty = [(0, 0, 608)])
    (h17 : g' 17 = g 17) (hb8 : ∀ r, 8 ≤ r → ∀ b z, (c.regions g)[r]? = some (b, z) →
      ∀ i < z, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) {lim : List (Nat × Nat × Nat)}
    (hl : ((c.dirty ++ lim).all fun q => q.1 == 0 && decide (q.2.2 ≤ 608) ||
      decide (8 ≤ q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) (c.dirty ++ lim) a ∨ Hp σ0 m0 g a) :
    InLim (B.envAt k g' d') B.dirty a ∨ Hp σ0 m0 g' a := by
  rcases h with h | h
  swap
  · exact .inr h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rcases hle with ⟨h0, hle⟩ | ⟨h8, hle⟩
  · left
    rw [h0, region1_get hc (by decide)] at hb'
    cases hb'
    refine ⟨(0, 0, 608), by rw [hd]; exact List.mem_cons_self, g' 17, 616, ?_, ?_, ?_⟩
    · show (B.regions g')[0]? = _
      rw [region1_get hB (by decide)]; rfl
    · rw [h17]; dsimp only at h1 ⊢; omega
    · rw [h17]; dsimp only at h2 ⊢; omega
  · right
    rw [sizeAt_of hb'] at hle
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hb8 q.1 h8 b sz hb' i hi

/-- **The regions of a turn, new at its head.** -/
theorem turn_fresh (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {d : MachineData} {s i : Nat} {f : Nat → Nat} (hs : 0 < s) (hB : TurnOk s B = true)
    (hT : TurnAt m0 ps.length s i g')
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 608) (h5 : g' 5 = reg m0 .rdi) (h4 : g' 4 = reg m0 .rsi)
    (h3 : g' 3 = reg m0 .rdx) (h18 : g' 18 = gotAddr "malloc") (h19 : g' 19 = gotAddr "memcpy")
    (h20 : g' 20 = off (rspOf m0) 8) (hp : PlacesF rt σ0 m0 ps.length f i (g' 24) d)
    (hk : ∀ a, Mine [] σ0 S m0 a → d.dmem.get? a = m0.dmem.get? a) :
    Fresh2 m0 d (Out 608 [] σ0 S m0) B g' 7 := by
  have hC := hW.ctx hS
  have hcl := hW.cnt_lt
  obtain ⟨⟨-, -, σ, -, -, hnb⟩, -⟩ := hp
  have hT1 := hT.1
  have hsub := NewBlk.sub hnb (o := 8 * i) (n' := 8 * s) (by omega) (by omega)
  have h33 : g' 33 = g' 24 + BitVec.ofNat 64 (8 * i) := hT.2.2
  rw [← h33] at hsub
  have hx9 : (reg m0 .r9, 8 * ps.length) ∈ objs ps xs.length w m0 := by simp [objs]
  have hnwA := (hW.apart _ hx9).1.1
  unfold NoWrap at hnwA
  dsimp only at hnwA
  have hto : (g' 32).toNat = (reg m0 .r9).toNat + 8 * i := by
    rw [hT.2.1]; exact toNat_add_ofNat _ _ (by omega)
  have hmine : ∀ j < 8 * s, Mine [] σ0 S m0 (g' 32 + BitVec.ofNat 64 j) := fun j hj => turn_mine hW hS hT hj
  have hro : B.ro = [2, 3, 4, 5, 6, 7] := by simp only [TurnOk, Bool.and_eq_true, beq_iff_eq] at hB; exact hB.1.2
  have hbn : B.born = [8] := by simp only [TurnOk, Bool.and_eq_true, beq_iff_eq] at hB; exact hB.2
  have hB1 : Std1 B = true := by simp only [TurnOk, Bool.and_eq_true] at hB; exact hB.1.1.1
  have hO : ∀ x ∈ objs ps xs.length w m0, ∀ j < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (x.1 + BitVec.ofNat 64 j) := fun x hx j hj => ⟨(hW.mine hS hx hj).1, (hW.mine hS hx hj).2.1⟩
  have hG : ∀ l ∈ runtimeSyms, ∀ j < 8, (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (gotAddr l + BitVec.ofNat 64 j) := fun l hl j hj =>
    ⟨(got_mine hW.rtPre hl hj).1, (got_mine hW.rtPre hl hj).2.1⟩
  have hfrm : ∀ j < 616, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 j) := fun j hj =>
    frame_stack hC (frame_in hC (j := j) hj).1 (frame_in hC (j := j) hj).2
  have hnew := fun j hj => (hsub.2.2 j hj).1
  have h78 : Apart (g' 33) (8 * s) (g' 32) (8 * s) :=
    Term.apart_of_new (by omega) hnew (by omega) fun j hj => ⟨(hmine j hj).1, (hmine j hj).2.1⟩
  intro r hr b z hb
  rcases turn_region hB hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨fun j hj => by rw [hk _ (hmine j hj)]; exact (hmine j hj).1, by unfold NoWrap; omega,
      fun r2 b2 z2 hne hb2 hrw => ?_, fun _ j hj => (hmine j hj).not_out hC,
      fun h => by rw [hbn] at h; exact absurd h (by decide)⟩
    have h2 : r2 ∉ [2, 3, 4, 5, 6, 7] := by
      rcases hrw with h | h
      · rw [hro] at h; exact absurd (by decide) h
      · rwa [hro] at h
    rcases Nat.lt_or_ge r2 7 with h7 | h7
    · rw [region1_get hB1 h7] at hb2
      match r2, h7 with
      | 0, _ =>
        cases hb2
        rw [h17]
        exact apart_of_sep (Q := fun a => ¬scratchRet m0 S a) (by omega) (by decide)
          (fun j hj => (hmine j hj).2.2.1) fun j hj hn => hn (hfrm j hj)
      | 1, _ =>
        cases hb2
        rw [h5]
        have := hW.res (reg m0 .r9, 8 * ps.length) (by simp [objs])
        unfold Apart at this ⊢
        dsimp only at this
        omega
      | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp at h2
    · rcases turn_region hB h7 hb2 with ⟨h, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd h hne
      · unfold Apart at h78 ⊢; omega
  · refine ⟨hsub.1, hsub.2.1, fun r2 b2 z2 hne hb2 _ => ?_, fun h => absurd (by rw [hbn]; decide) h, fun _ j hj =>
      (hnew j hj).elim (fun h => .inl (.inl h)) fun h => .inr (Option.isNone_iff_eq_none.mp h)⟩
    rcases Nat.lt_or_ge r2 7 with h7 | h7
    · rw [region1_get hB1 h7] at hb2
      match r2, h7 with
      | 0, _ =>
        cases hb2; rw [h17]
        exact Term.apart_of_new (by omega) hnew (by decide) fun j hj => stack_ok hC (hfrm j hj)
      | 1, _ =>
        cases hb2; rw [h5]
        exact Term.apart_of_new (by omega) hnew (by decide) (hO (reg m0 .rdi, 24) (by simp [objs]))
      | 2, _ =>
        cases hb2; rw [h4]
        exact Term.apart_of_new (by omega) hnew (by decide) (hO (reg m0 .rsi, 48) (by simp [objs]))
      | 3, _ =>
        cases hb2; rw [h3]
        exact Term.apart_of_new (by omega) hnew (by decide) (hO (reg m0 .rdx, 72) (by simp [objs]))
      | 4, _ =>
        cases hb2; rw [h18]
        exact Term.apart_of_new (by omega) hnew (by decide) (hG _ (by simp [runtimeSyms]))
      | 5, _ =>
        cases hb2; rw [h19]
        exact Term.apart_of_new (by omega) hnew (by decide) (hG _ (by simp [runtimeSyms]))
      | 6, _ =>
        cases hb2; rw [h20]
        exact Term.apart_of_new (by omega) hnew (by decide) fun j hj =>
          ⟨(hW.arg_mine hS hj).1, (hW.arg_mine hS hj).2.1⟩
    · rcases turn_region hB h7 hb2 with ⟨-, rfl, rfl⟩ | ⟨h, -⟩
      · exact h78
      · exact absurd h hne

end

end

end ProverAsm.Commit.X64.Rows
