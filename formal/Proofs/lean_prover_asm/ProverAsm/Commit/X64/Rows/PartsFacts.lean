module

public import ProverAsm.Commit.X64.Rows.Blocks
public import ProverAsm.Commit.X64.Rows.PartsCuts
public import ProverAsm.Commit.X64.Rows.PlacesRun

/-!
# `rows` of a codeword kept before its deep layers: the runs and their parts

`RunsTo i parts` says that `parts` are the runs of positions in one sub-block, from the first position to position `i`,
each with its start and its length. `PartsAt` is their array in memory. `Arm bs` is what every point after the places
knows, with the blocks `bs` besides the places.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-! ## The runs -/

/-- The sub-block of position number `j`. -/
def keyAt (ps : List Nat) (ls j : Nat) : Nat := ps.getD j 0 / 2 ^ ls

/-- The `r` positions from `i` are a run of one sub-block, and no longer run starts there. -/
structure MaxRun (ps : List Nat) (ls i r : Nat) : Prop where
  pos : 0 < r
  le : i + r ≤ ps.length
  same : ∀ j < r, keyAt ps ls (i + j) = keyAt ps ls i
  stop : i + r < ps.length → keyAt ps ls (i + r) ≠ keyAt ps ls i

/-- `parts` are the runs up to position `i`: the start and the length of each. -/
inductive RunsTo (ps : List Nat) (ls : Nat) : Nat → List (Nat × Nat) → Prop
  | nil : RunsTo ps ls 0 []
  | snoc {i r : Nat} {parts : List (Nat × Nat)} : RunsTo ps ls i parts → MaxRun ps ls i r →
      RunsTo ps ls (i + r) (parts ++ [(i, r)])

theorem RunsTo.length_le {ps : List Nat} {ls i : Nat} {parts : List (Nat × Nat)} (h : RunsTo ps ls i parts) :
    parts.length ≤ i := by
  induction h with
  | nil => exact Nat.le_refl 0
  | snoc _ hr ih => have := hr.pos; rw [List.length_append]; simp only [List.length_singleton]; omega

/-! ## The parts in memory -/

/-- The six words of a part: the output's piece, the positions, the places. -/
def partW (out pos pl : BitVec 64) (n : Nat) (p : Nat × Nat) : List (BitVec 64) :=
  [off out (8 * (n * p.1)), BitVec.ofNat 64 (n * p.2), off pos (8 * p.1), BitVec.ofNat 64 p.2, off pl (8 * p.1),
    BitVec.ofNat 64 p.2]

/-- The part `p` is at `a`. -/
def PartAt (d : DataMem) (a out pos pl : BitVec 64) (n : Nat) (p : Nat × Nat) : Prop :=
  ∀ u < 6, UsizeAt d (off a (8 * u)) ((partW out pos pl n p).getD u 0).toNat

/-- The array of the parts is at `a`. -/
def PartsAt (d : DataMem) (a out pos pl : BitVec 64) (n : Nat) (parts : List (Nat × Nat)) : Prop :=
  ∀ j (h : j < parts.length), PartAt d (off a (48 * j)) out pos pl n parts[j]

theorem PartsAt.nil {d : DataMem} {a out pos pl : BitVec 64} {n : Nat} : PartsAt d a out pos pl n [] :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- The array where its bytes are the same, at another address. -/
theorem PartsAt.move {d d' : DataMem} {a a' out pos pl : BitVec 64} {n : Nat} {parts : List (Nat × Nat)}
    (h : PartsAt d a out pos pl n parts) (hs : ∀ i < 48 * parts.length,
      d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : PartsAt d' a' out pos pl n parts :=
  fun j hj u hu => by
    refine UsizeAt.move (h j hj u hu) fun i hi => ?_
    simp only [off, addr_add]
    exact hs _ (by omega)

/-- One more part. -/
theorem PartsAt.snoc {d d' : DataMem} {a out pos pl : BitVec 64} {n : Nat} {parts : List (Nat × Nat)} {p : Nat × Nat}
    (h : PartsAt d a out pos pl n parts) (hs : ∀ i < 48 * parts.length,
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hp : PartAt d' (off a (48 * parts.length)) out pos pl n p) : PartsAt d' a out pos pl n (parts ++ [p]) :=
  fun j hj => by
    rcases Nat.lt_or_ge j parts.length with h1 | h1
    · rw [List.getElem_append_left h1]
      exact h.move hs j h1
    · rw [List.length_append, List.length_singleton] at hj
      obtain rfl : j = parts.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using hp

/-! ## The state -/

section
variable [Host] {k : Nat} {rt : Runtime} {S N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {bs : List (BitVec 64 × Nat)}

/-- **After the places**: the captures' ghosts, the blocks `bs` and the places, all filled. -/
structure Arm (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat)
    (bs : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  fix : ∀ p ∈ fixB N deep n ps.length, g p.1 = p.2
  blks : Blks rt σ0 m0 (bs ++ [(g 24, 8 * ps.length)]) d
  low : Low ps (N - deep) (g 24) ps.length d.dmem

theorem Cap.arm {d : MachineData} (h : Cap rt σ0 m0 N deep n ps ps.length g d) : Arm rt σ0 m0 N deep n ps [] g d := by
  obtain ⟨hdf, f, ⟨h0, h8, σ, hrt, hl, hnb⟩, hlow⟩ := h
  exact ⟨hdf, f, ⟨σ, hrt, hl, fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨h0, h8, hnb⟩⟩, hlow⟩

omit [Host] in
/-- The places keep their words where the blocks keep their bytes. -/
theorem Low.same {d d' : DataMem} {ls : Nat} {p : BitVec 64} (h : Low ps ls p ps.length d)
    (hs : SameBlks (bs ++ [(p, 8 * ps.length)]) d d') : Low ps ls p ps.length d' := fun j hj =>
  UsizeAt.of_eq (h j hj) fun u hu => by
    rw [off, addr_add]
    exact hs (p, 8 * ps.length) (by simp) _ (by show 8 * j + u < 8 * ps.length; omega)

/-- **`Arm` after a leaf that writes no block**, at ghosts that agree on those it speaks of. -/
theorem Arm.leaf (h : Arm rt σ0 m0 N deep n ps bs g st.data) (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk M [1] c lim = true) {g' : Nat → BitVec 64}
    (hg : ∀ j ∈ [21, 22, 23, 24, 25, 26, 36, 37], g' j = g j) : Arm rt σ0 m0 N deep n ps bs g' st1.data ∧
      SameBlks (bs ++ [(g 24, 8 * ps.length)]) st.data.dmem st1.data.dmem := by
  have hs := h.blks.keep hC hA hstd hm hw hl hno
  have e : ∀ {j}, j ∈ [21, 22, 23, 24, 25, 26, 36, 37] → g' j = g j := fun hj => hg _ hj
  refine ⟨⟨(df_leaf hm).trans h.df, fixB_of h.fix (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide))
    (e (by decide)) (e (by decide)) (e (by decide)), ?_, ?_⟩, hs⟩
  · rw [e (by decide)]
    exact h.blks.leaf hC hA hstd hm hw hl fun r hr b z hb => by rw [hno r hr] at hb; cases hb
  · rw [e (by decide)]
    exact h.low.same hs

/-! ## Values -/

omit [Host] in
theorem shr_ofNat {q ls : Nat} (h : ls < 64) (hq : q < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 ls) = BitVec.ofNat 64 (q / 2 ^ ls) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 ls) = ls := by
    simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : ls < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  have hle : q / 2 ^ ls ≤ q := Nat.div_le_self _ _
  rw [hc, show ((BitVec.ofNat 64 q).ushiftRight ls).toNat = (BitVec.ofNat 64 q).toNat >>> ls from
      BitVec.toNat_ushiftRight _ _, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega)]

omit [Host] in
theorem and63 {ls : Nat} (h : ls < 64) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 ls) (BitVec.ofNat 64 63) = BitVec.ofNat 64 ls :=
  (by decide +kernel : ∀ x < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 x) ls h

omit [Host] in
/-- An addition that fits has no carry. -/
theorem no_carry {a b : Nat} (h : a + b < 2 ^ 64) :
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  have e : ((BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat : Int) =
      ((BitVec.ofNat 64 a).toNat : Int) + ((BitVec.ofNat 64 b).toNat : Int) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := a) (by omega),
      Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt h]
    omega
  show (((BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat : Int) !=
    ((BitVec.ofNat 64 a).toNat : Int) + ((BitVec.ofNat 64 b).toNat : Int)) = false
  rw [e]
  exact bne_self_eq_false _

omit [Host] in
/-- The bounds of the positions and the output, for position `i` of `ps`. -/
theorem ArmPre.lt64 [Host] (hW : ArmPre rt S σ0 N n ps xs w m0) (j : Nat) : ps.getD j 0 < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j ps.length with h | h
  · rw [List.getElem?_eq_getElem h]; exact (hW.pos j h).1
  · rw [List.getElem?_eq_none h]; decide

/-- A position's word is the function's to read. -/
theorem ArmPre.pos_mine (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) {i : Nat} (hi : i < ps.length)
    {a : BitVec 64} (ha : a = off (reg m0 .r9) (8 * i)) : NoWrap a 8 ∧ Apart a 8 (reg m0 .rdi) 24 ∧
      ∀ j < 8, Mine [] σ0 S m0 (a + BitVec.ofNat 64 j) := by
  subst ha
  have hx : (reg m0 .r9, 8 * ps.length) ∈ objs ps xs.length w m0 := by simp [objs]
  have hnw := (hW.apart _ hx).1.1
  have hres := hW.res (reg m0 .r9, 8 * ps.length) (by simp [objs])
  have hcl := hW.cnt_lt
  unfold NoWrap at hnw
  dsimp only at hnw
  have hto : (off (reg m0 .r9) (8 * i)).toNat = (reg m0 .r9).toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; omega, by unfold Apart at hres ⊢; dsimp only at hres; omega, fun j hj => ?_⟩
  rw [off, addr_add]
  exact hW.mine hS hx (by show 8 * i + j < 8 * ps.length; omega)

/-- **The word of position `i`**, in the region 7 of a cut. -/
theorem ArmPre.pos_load (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) (hc : Std1 c = true)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {gr z : Nat}
    (hrs : c.rs = rs1 ++ [(gr, z)]) {i : Nat} (hi : i < ps.length) (hg : g gr = off (reg m0 .r9) (8 * i)) :
    (Sym.load 7 0 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 (ps.getD i 0) := by
  have b7 : (c.envAt k g st.data).base 7 = off (reg m0 .r9) (8 * i) := by
    rw [← hg]
    exact Env.base_eq (n := z) (by show (c.regions g)[7]? = _; rw [Cut.regions_get, hrs]; rfl)
  refine load_usize b7 ?_
  rw [show off (off (reg m0 .r9) (8 * i)) 0 = off (reg m0 .r9) (8 * i) from BitVec.add_zero _,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hW.usize_at hS hA (std1_dirty hc) (x := (reg m0 .r9, 8 * ps.length)) (by simp [objs])
    (by show 8 * i + 8 ≤ 8 * ps.length; omega) (hW.pos i hi)

/-- A cut that reads a position is a standard cut with `N = 8`. -/
theorem ArmPre.pos_std (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) (hc : Std1 c = true)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {gr : Nat}
    (hrs : c.rs = rs1 ++ [(gr, 8)]) {i : Nat} (hi : i < ps.length) (hg : g gr = off (reg m0 .r9) (8 * i)) :
    StdCut 608 8 [1] [] σ0 S m0 c g := by
  refine std1_cut hW hS hA hc fun b z hb => ?_
  obtain ⟨-, rfl, rfl⟩ := region8 hrs (Nat.le_refl 7) hb
  exact ⟨by decide, (hW.pos_mine hS hi hg).2.2⟩

omit [Host] in
/-- No region from `M` on, where the cut has no more than `M`. -/
theorem no_reg {M : Nat} (hrs : c.rs.length ≤ M) : ∀ r, M ≤ r → (c.regions g)[r]? = none := fun r hr => by
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)]; rfl

/-- A cut with the seven regions, and perhaps a born one, is a standard cut with `N = 7`. -/
theorem ArmPre.std7' (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) (hc : Std1 c = true)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) :
    StdCut 608 7 [1] [] σ0 S m0 c g := by
  have hO : ∀ x ∈ objs ps xs.length w m0, 0 < x.2 → 0 < x.2 ∧ NoWrap x.1 x.2 ∧
      ∀ j < x.2, Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 j) :=
    fun x hx h0 => ⟨h0, (hW.apart x hx).1.1, fun j hj => hW.mine hS hx hj⟩
  have hG : ∀ l ∈ runtimeSyms, 0 < 8 ∧ NoWrap (gotAddr l) 8 ∧
      ∀ j < 8, Mine [] σ0 S m0 (gotAddr l + BitVec.ofNat 64 j) :=
    fun l hl => ⟨by decide, (hW.rtPre.2.2.2.2.1.1 l hl).2.1, fun j hj => got_mine hW.rtPre hl hj⟩
  refine ⟨by rw [region1_eq hA hc (by decide)]; rfl, fun i b z hi0 hi hb => ?_, fun i hi b z hb => ?_,
    fun i hi => by simp only [List.mem_singleton] at hi; subst hi; decide⟩
  · rw [region1_eq hA hc hi] at hb
    match i, hi0, hi with
    | 1, _, _ => cases hb; exact hO (reg m0 .rdi, 24) (by simp [objs]) (by simp)
    | 2, _, _ => cases hb; exact hO (reg m0 .rsi, 48) (by simp [objs]) (by simp)
    | 3, _, _ => cases hb; exact hO (reg m0 .rdx, 72) (by simp [objs]) (by simp)
    | 4, _, _ => cases hb; exact hG "malloc" (by simp [runtimeSyms])
    | 5, _, _ => cases hb; exact hG "memcpy" (by simp [runtimeSyms])
    | 6, _, _ => cases hb; exact ⟨by decide, hW.arg.1.1, fun i hi => hW.arg_mine hS hi⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    rw [region1_eq hA hc (by decide)] at hb
    cases hb
    exact (hW.apart (reg m0 .rdi, 24) (by simp [objs])).2.2

end

end

end ProverAsm.Commit.X64.Rows
