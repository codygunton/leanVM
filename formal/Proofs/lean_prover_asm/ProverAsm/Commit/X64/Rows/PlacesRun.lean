module

public import ProverAsm.Commit.X64.Rows.PlacesFacts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.PlacesCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `rows` of a codeword kept before its deep layers: the captures and the places

`cap_step` is the entry up to the `malloc` of the places, with the captures on the frame. `places_run` fills the
places, from that `malloc` to 1174, by the three loops `run16`, `run4` and `run1`. `Cap i` is what each point knows,
with `i` places filled.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- The ghosts that the captures fix. -/
def fixB (N deep n cnt : Nat) : List (Nat × BitVec 64) :=
  [(21, BitVec.ofNat 64 cnt), (22, BitVec.ofNat 64 n), (23, BitVec.ofNat 64 (N - deep)), (25, BitVec.ofNat 64 deep),
    (26, BitVec.ofNat 64 (N - deep)), (36, BitVec.ofNat 64 N), (37, BitVec.ofNat 64 (n * 2 ^ (N - deep)))]

section
variable [Host]

/-- **With the captures on the frame**, and `i` places filled. -/
def Cap (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∀ p ∈ fixB N deep n ps.length, g p.1 = p.2) ∧ PlacesAt rt σ0 m0 ps (N - deep) i (g 24) d

/-- At the head of the loop of 16 words. -/
def At16 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cap rt σ0 m0 N deep n ps i g d ∧ TurnAt m0 ps.length 16 i g ∧ g 27 = maskN (N - deep) ∧
    g 31 = ~~~maskN (N - deep) ∧ g 28 = BitVec.ofNat 64 (8 * i) ∧
    g 29 = BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) ∧ g 30 = BitVec.ofNat 64 (ps.length / 16 * 16)

/-- At the head of the loop of 4 words. -/
def At4 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cap rt σ0 m0 N deep n ps i g d ∧ TurnAt m0 ps.length 4 i g ∧ g 27 = maskN (N - deep) ∧
    g 28 = BitVec.ofNat 64 i ∧ g 30 = BitVec.ofNat 64 (ps.length / 4 * 4)

/-- At the head of the loop of one word. -/
def At1 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cap rt σ0 m0 N deep n ps i g d ∧ TurnAt m0 ps.length 1 i g ∧ g 27 = maskN (N - deep) ∧ g 28 = BitVec.ofNat 64 i

end

/-! ## The bounds of the loops -/

theorem and16 {c : Nat} (h : c < 2 ^ 60) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846960) (BitVec.ofNat 64 c) =
      BitVec.ofNat 64 (c / 16 * 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  have := and_high (n := c) (a := 4) (b := 56) h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := c) (by omega),
    Nat.mod_eq_of_lt (a := c / 16 * 16) (by omega), Nat.and_comm]
  exact this

theorem and4 {c : Nat} (h : c < 2 ^ 60) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846972) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (c / 4 * 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  have := and_high (n := c) (a := 2) (b := 58) h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := c) (by omega),
    Nat.mod_eq_of_lt (a := c / 4 * 4) (by omega), Nat.and_comm]
  exact this

theorem and128 {c : Nat} (h : c < 2 ^ 60) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 (c * 8)) (BitVec.ofNat 64 18446744073709551488) =
      BitVec.ofNat 64 (8 * (c / 16 * 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  have := and_high (n := c * 8) (a := 7) (b := 57) (by omega)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := c * 8) (by omega),
    Nat.mod_eq_of_lt (a := 8 * (c / 16 * 16)) (by omega)]
  refine Eq.trans this ?_
  show c * 8 / 128 * 128 = _
  omega

theorem sub128 {i : Nat} :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 18446744073709551488) =
      BitVec.ofNat 64 (8 * (i + 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The test of the bits 2 and 3 of the count: 4 more words are left past the last 16. -/
theorem test12 [Kraken.Labels] {env : Env} {c : Nat} (h21 : env.vars 21 = BitVec.ofNat 64 c)
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 21) (.lit 12)) (.lit 0)).eval env = false) : 4 ≤ c % 16 := by
  have hr : ∀ r < 256, r % 16 < 4 → r &&& 12 = 0 := by decide +kernel
  refine Nat.le_of_not_lt fun hlt => ?_
  have h1 := hr (c % 256) (Nat.mod_lt _ (by decide)) (by omega)
  have hz : BinOp.apply .and .W8 (env.vars 21) (BitVec.ofNat 64 12) = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, NativeRustcX64.Sym.ext, Width.bits, h21, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd c (by decide : 2 ^ 8 ∣ 2 ^ 64), show (12 % 2 ^ 64 % 2 ^ 8 : Nat) = 12 from rfl]
    rw [show (2 : Nat) ^ 8 = 256 from rfl, h1]
    rfl
  have h2 : (low .W8 (BinOp.apply .and .W8 (env.vars 21) (BitVec.ofNat 64 12)) == low .W8 (BitVec.ofNat 64 0)) =
    false := h
  rw [hz] at h2
  exact absurd h2 (by decide)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-! ## The edges -/

/-- The words that a turn writes are in the new block. -/
theorem turn_new {s i : Nat} {f : Nat → Nat} (hc : TurnOk s c = true) (hT : TurnAt m0 ps.length s i g)
    {d : MachineData} (hp : PlacesF rt σ0 m0 ps.length f i (g 24) d) :
    ∀ r, 8 ≤ r → ∀ b z, (c.regions g)[r]? = some (b, z) →
      ∀ j < z, σ0.own (b + BitVec.ofNat 64 j) ∨ Unm m0 (b + BitVec.ofNat 64 j) := fun r hr b z hb j hj => by
  obtain ⟨-, rfl, rfl⟩ := (turn_region hc (by omega) hb).resolve_left fun h => by omega
  obtain ⟨⟨-, -, σ, -, -, hnb⟩, -⟩ := hp
  rw [hT.2.2, off, addr_add]
  have := hT.1
  exact (hnb.2.2 (8 * i + j) (by omega)).1

/-- The ghosts that no edge of the arm sets. -/
def keepG : List Nat := [3, 4, 5, 9, 17, 18, 19, 20]

/-- The ranges that a leaf may write: the frame, and the regions from 8 on. -/
def LimT (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (c.dirty ++ lim).all fun q => q.1 == 0 && decide (q.2.2 ≤ 608) ||
    decide (8 ≤ q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- **To the head of a loop**, with `i` places filled. -/
theorem to_turn (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hb8 : ∀ r, 8 ≤ r → ∀ b z, (c.regions g)[r]? = some (b, z) →
      ∀ j < z, σ0.own (b + BitVec.ofNat 64 j) ∨ Unm m0 (b + BitVec.ofNat 64 j))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (hl : LimOk c lim = true) (ht : LimT c lim = true) {s i : Nat}
    {f : Nat → Nat} (hs : 0 < s) (hB : TurnOk s B = true) (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = [])
    {e : Sym}
    (hal : B.aliases = [(.ptr 0 616, 6, 0), (.bin .add .W64 (.var 9) e, 7, 0), (.bin .add .W64 (.var 24) e, 8, 0)])
    (hgk : GhostsKept σs [] keepG = true)
    (he : e.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data) = BitVec.ofNat 64 (8 * i))
    (hT : TurnAt m0 ps.length s i (gOf σs (c.envAt k g st.data)))
    (hp : PlacesF rt σ0 m0 ps.length f i (gOf σs (c.envAt k g st.data) 24) st1.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  have hC := hW.ctx hS
  have hB1 : Std1 B = true := by simp only [TurnOk, Bool.and_eq_true] at hB; exact hB.1.1.1
  have gk : ∀ j ∈ keepG, gOf σs (c.envAt k g st.data) j = g j := fun j hj => ghostsKept_gOf hgk hj
  have geq : ∀ {i j : Nat} {z : Nat} {b : BitVec 64}, i < 7 → rs1[i]? = some (j, z) →
      [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24), (reg m0 .rsi, 48), (reg m0 .rdx, 72),
        (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m0) 8, 8)][i]? = some (b, z) → g j = b :=
    fun hi h1 h2 => by
      have h := region1_eq hA hc hi
      rw [region1_get hc hi, h1, h2] at h
      exact congrArg Prod.fst (Option.some.inj h)
  have h17 : gOf σs (c.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 608 :=
    (gk 17 (by decide)).trans (geq (i := 0) (by decide) rfl rfl)
  have h20 : gOf σs (c.envAt k g st.data) 20 = off (rspOf m0) 8 :=
    (gk 20 (by decide)).trans (geq (i := 6) (by decide) rfl rfl)
  have h9 : gOf σs (c.envAt k g st.data) 9 = reg m0 .r9 := (gk 9 (by decide)).trans (hA.fixed.regs .r9)
  have hw := edgeOk2_within hok
  have hrB : B.rs = rs1 ++ [(32, 8 * s), (33, 8 * s)] := by
    simp only [TurnOk, Bool.and_eq_true, beq_iff_eq] at hB; exact hB.1.1.2
  refine hA.next (B := B) hm hpc hok (turn_fresh hW hS hs hB hT h17
      ((gk 5 (by decide)).trans (geq (i := 1) (by decide) rfl rfl))
      ((gk 4 (by decide)).trans (geq (i := 2) (by decide) rfl rfl))
      ((gk 3 (by decide)).trans (geq (i := 3) (by decide) rfl rfl))
      ((gk 18 (by decide)).trans (geq (i := 4) (by decide) rfl rfl))
      ((gk 19 (by decide)).trans (geq (i := 5) (by decide) rfl rfl)) h20 hp
      fun a ha => mine_leaf hC hA (std1_dirty hc) hm hw hl ha)
    (fun q hq => ?_) (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => turn_cov hc hB1 hd (gk 17 (by decide)) hb8 ht h) hP
  have b0 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 0 = gOf σs (c.envAt k g st.data) 17 :=
    Env.base_eq (region1_get hB1 (by decide))
  have b6 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 6 = gOf σs (c.envAt k g st.data) 20 :=
    Env.base_eq (region1_get hB1 (by decide))
  have b7 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 7 = gOf σs (c.envAt k g st.data) 32 :=
    Env.base_eq (n := 8 * s) (by show (B.regions _)[7]? = _; rw [Cut.regions_get, hrB]; rfl)
  have b8 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 8 = gOf σs (c.envAt k g st.data) 33 :=
    Env.base_eq (n := 8 * s) (by show (B.regions _)[8]? = _; rw [Cut.regions_get, hrB]; rfl)
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 0 + BitVec.ofInt 64 616 = _
    rw [b0, b6, h17, h20, show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
    exact (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 (gOf σs (c.envAt k g st.data) 9)
      (e.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data)) = _
    rw [he, b7, hT.2.1, h9, ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 (gOf σs (c.envAt k g st.data) 24)
      (e.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data)) = _
    rw [he, b8, hT.2.2, ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm

/-- **To a cut with the seven regions alone.** -/
theorem to_std1
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hb8 : ∀ r, 8 ≤ r → ∀ b z, (c.regions g)[r]? = some (b, z) →
      ∀ j < z, σ0.own (b + BitVec.ofNat 64 j) ∨ Unm m0 (b + BitVec.ofNat 64 j))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimT c lim = true) (hB : Std1 B = true) (hrs : B.rs.length ≤ 7)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hal : B.aliases = [(.ptr 0 616, 6, 0)])
    (hgk : GhostsKept σs [] keepG = true) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  have gk : ∀ j ∈ keepG, gOf σs (c.envAt k g st.data) j = g j := fun j hj => ghostsKept_gOf hgk hj
  refine hA.next (B := B) hm hpc hok (fresh2_none hrs) (fun q hq => ?_) (fun q hq => by rw [hbd] at hq; cases hq)
    (fun a h => turn_cov hc hB hd (gk 17 (by decide)) hb8 ht h) hP
  rw [hal] at hq
  obtain rfl := List.mem_singleton.mp hq
  have b0 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 0 = gOf σs (c.envAt k g st.data) 17 :=
    Env.base_eq (region1_get hB (by decide))
  have b6 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 6 = gOf σs (c.envAt k g st.data) 20 :=
    Env.base_eq (region1_get hB (by decide))
  have h20 : g 20 = off (rspOf m0) 8 := by
    have h := region1_eq hA hc (i := 6) (by decide)
    rw [region1_get hc (by decide)] at h
    exact congrArg Prod.fst (Option.some.inj h)
  show (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 0 + BitVec.ofInt 64 616 = _
  rw [b0, b6, gk 17 (by decide), gk 20 (by decide), base17 hA, h20,
    show BitVec.ofInt 64 616 = BitVec.ofNat 64 608 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
    BitVec.sub_add_cancel]
  exact (BitVec.add_zero _).symm

/-! ## The loops -/

/-- The word of a turn, as the code makes it. -/
theorem word_ev {s i t ls : Nat} (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) (hc : TurnOk s c = true)
    (hT : TurnAt m0 ps.length s i g) (ht : t < s) (hls : ls < 64)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {a : Sym}
    (ha : a.eval (c.envAt k g st.data) = ~~~maskN ls) :
    (Sym.bin .and .W64 a (.load 7 (8 * t) 8)).eval (c.envAt k g st.data) =
      BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ ls) := by
  show BinOp.apply .and .W64 (a.eval (c.envAt k g st.data)) ((Sym.load 7 (8 * t) 8).eval (c.envAt k g st.data)) = _
  have h1 := hT.1
  rw [ha, turn_load hW hS hc hT ht hA]
  refine masked hls ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact (hW.pos (i + t) (by omega)).1

/-- The complement of the complement of the mask. -/
theorem not_ev {ls : Nat} {env : Env} (h : env.vars 27 = maskN ls) :
    (Sym.un .not .W64 (.var 27)).eval env = ~~~maskN ls := by
  show UnOp.apply .not .W64 (env.vars 27) = _
  simp only [UnOp.apply, low_W64, ext_W64, h]

/-- The goal of the loops: all the places are filled. -/
abbrev Filled1 (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat)
    (st : MachineState) : Prop :=
  ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) pd (Cap rt σ0 m0 N deep n ps ps.length) g st (rtRel σ0.own)

omit [Host] in
/-- The regions of the next turn. -/
theorem turnAt_of {s i : Nat} {g' : Nat → BitVec 64} (hle : i + s ≤ ps.length)
    (h32 : g' 32 = BinOp.apply .add .W64 (reg m0 .r9) (BitVec.ofNat 64 (8 * i)))
    (h33 : g' 33 = BinOp.apply .add .W64 (g' 24) (BitVec.ofNat 64 (8 * i))) : TurnAt m0 ps.length s i g' :=
  ⟨hle, by rw [h32, ProverX64V3Clmul.Trace.add_apply], by rw [h33, ProverX64V3Clmul.Trace.add_apply]⟩

omit [Host] in
/-- The fixed ghosts at other ghosts that agree on them. -/
theorem fixB_of {cnt : Nat} {g g' : Nat → BitVec 64} (h : ∀ p ∈ fixB N deep n cnt, g p.1 = p.2)
    (h1 : g' 21 = g 21) (h2 : g' 22 = g 22) (h3 : g' 23 = g 23) (h4 : g' 25 = g 25) (h5 : g' 26 = g 26)
    (h6 : g' 36 = g 36) (h7 : g' 37 = g 37) : ∀ p ∈ fixB N deep n cnt, g' p.1 = p.2 := fun p hp => by
  have := h p hp
  simp only [fixB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1.trans this
  · exact h2.trans this
  · exact h3.trans this
  · exact h4.trans this
  · exact h5.trans this
  · exact h6.trans this
  · exact h7.trans this

sym_walk wP1 := run code jtP cutsP p1.i p1.S

/-- **One word a turn**, to the end. -/
theorem run1 (hp : Placed code k) (hW : Before rt S σ0 N start deep n lane ps xs w m0) (hS : 608 ≤ S) :
    ∀ r i, i + r + 1 = ps.length → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) p1 (At1 rt σ0 m0 N deep n ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Filled1 k rt S σ0 m0 N deep n ps) st
  | r, i, hr, g, st, hA => by
    have hW1 := hW.toArmPre
    have hc : TurnOk 1 p1 = true := by decide +kernel
    have hc1 : Std1 p1 = true := by decide +kernel
    have hcl := hW1.cnt_lt
    have hN := hW.N_le
    obtain ⟨⟨hdf, f, hpl⟩, hT, h27, h28⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixB])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (p1.envAt k g st.data) = BitVec.ofNat 64 (i + 1) :=
      add_ev (env := p1.envAt k g st.data) (a := .var 28) (b := .lit 1) (m := i) (n := 1) h28 rfl
    have e21 : (Sym.var 21).eval (p1.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have hv : ∀ t < 1, (∀ u < 8, findWrite 8 (8 * t + u) wP1.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8)).eval (p1.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 1, ∀ u < 8, findWrite 8 (8 * t + u) wP1.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) t ht,
        word_ev hW1 hS hc hT ht (by omega) hA (not_ev h27)⟩
    refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wP1 ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (p1.envAt k g st.data)) =
          true := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)))] p1 p1 7 wP1.S0
          [(0, 0, 608), (8, 0, 8)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      have e8 : (Sym.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)).eval (p1.envAt k g st.data) =
          BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [mul_ev (env := p1.envAt k g st.data) (n := 8) e28 rfl, Nat.mul_comm]
      have hT1 : TurnAt m0 ps.length 1 (i + 1) (gOf [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8)))]
          (p1.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e8]; rfl) (by rw [← e8]; rfl)
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        refine run1 hp hW hS r (i + 1) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p1) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, e28⟩)
        exact e8
    · have heq : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (p1.envAt k g st.data)) =
          false := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
      have hok : edgeOk2 [] p1 pd 7 wP1.S0 [(0, 0, 608), (8, 0, 8)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      rw [← heq] at hpl1
      exact .done _ ⟨_, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := pd) hpc hok (by decide +kernel)
        (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩

sym_walk wP4 := run code jtP cutsP p4.i p4.S

/-- **4 words a turn**, then one a turn. -/
theorem run4 (hp : Placed code k) (hW : Before rt S σ0 N start deep n lane ps xs w m0) (hS : 608 ≤ S) :
    ∀ r i, i + 4 * r + 4 = ps.length / 4 * 4 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) p4 (At4 rt σ0 m0 N deep n ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Filled1 k rt S σ0 m0 N deep n ps) st
  | r, i, hr, g, st, hA => by
    have hW1 := hW.toArmPre
    have hc : TurnOk 4 p4 = true := by decide +kernel
    have hc1 : Std1 p4 = true := by decide +kernel
    have hcl := hW1.cnt_lt
    have hN := hW.N_le
    obtain ⟨⟨hdf, f, hpl⟩, hT, h27, h28, h30⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixB])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .add .W64 (.lit 4) (.var 28)).eval (p4.envAt k g st.data) = BitVec.ofNat 64 (4 + i) :=
      add_ev (env := p4.envAt k g st.data) (a := .lit 4) (b := .var 28) (m := 4) (n := i) rfl h28
    rw [Nat.add_comm] at e28
    have e21 : (Sym.var 21).eval (p4.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have e30 : (Sym.var 30).eval (p4.envAt k g st.data) = BitVec.ofNat 64 (ps.length / 4 * 4) := h30
    have hv : ∀ t < 4, (∀ u < 8, findWrite 8 (8 * t + u) wP4.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8)).eval (p4.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 4, ∀ u < 8, findWrite 8 (8 * t + u) wP4.S0.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) t ht,
        word_ev hW1 hS hc hT ht (by omega) hA (not_ev h27)⟩
    have hv1 : ∀ t < 4, (∀ u < 8, findWrite 8 (8 * t + u) wP4.S1.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8)).eval (p4.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 4, ∀ u < 8, findWrite 8 (8 * t + u) wP4.S1.mem =
        some (.bin .and .W64 (.un .not .W64 (.var 27)) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have e8 : (Sym.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)).eval (p4.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (i + 4)) := by
      rw [mul_ev (env := p4.envAt k g st.data) (n := 8) e28 rfl, Nat.mul_comm]
    have e80 : (Sym.bin .mul .W64 (.var 30) (.lit 8)).eval (p4.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (ps.length / 4 * 4)) := by
      rw [mul_ev (env := p4.envAt k g st.data) (n := 8) e30 rfl, Nat.mul_comm]
    refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wP4 ⟨trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (p4.envAt k g st.data)) =
          true := ht.1
      rw [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .add .W64 (.lit 4) (.var 28)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)))] p4 p4 7 wP4.S0
          [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        have hT1 : TurnAt m0 ps.length 4 (i + 4) (gOf [(28, .bin .add .W64 (.lit 4) (.var 28)),
            (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8))),
            (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 28)) (.lit 8)))]
            (p4.envAt k g st.data)) :=
          turnAt_of (by omega) (by rw [← h9, ← e8]; rfl) (by rw [← e8]; rfl)
        refine run4 hp hW hS r (i + 4) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p4) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, e28, h30⟩)
        exact e8
    · have heq : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (p4.envAt k g st.data)) =
          false := ht.2.1
      rw [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
      have hne : (!(SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p4.envAt k g st.data)) = true := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .var 30), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] p4 p1 7 wP4.S1
          [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv1
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 1 (ps.length / 4 * 4) (gOf [(28, .var 30),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (p4.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine run1 hp hW hS (ps.length - ps.length / 4 * 4 - 1) (ps.length / 4 * 4) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p1) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h30⟩)
      exact e80
    · have heq : (!(SBool.cmp .eq .W64 (.var 30) (.bin .add .W64 (.lit 4) (.var 28))).eval (p4.envAt k g st.data)) =
          false := ht.2.1
      rw [eq_ev e30 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
      have he : (!(SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p4.envAt k g st.data)) = false := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at he
      have hok : edgeOk2 [] p4 pd 7 wP4.S1 [(0, 0, 608), (8, 0, 32)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv1
      rw [← heq, ← he] at hpl1
      exact .done _ ⟨_, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := pd) hpc hok (by decide +kernel)
        (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩

sym_walk wP16 := run code jtP cutsP p16.i p16.S

/-- **16 words a turn**, then the rest. -/
theorem run16 (hp : Placed code k) (hW : Before rt S σ0 N start deep n lane ps xs w m0) (hS : 608 ≤ S) :
    ∀ r i, i + 16 * r + 16 = ps.length / 16 * 16 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) p16 (At16 rt σ0 m0 N deep n ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Filled1 k rt S σ0 m0 N deep n ps) st
  | r, i, hr, g, st, hA => by
    have hW1 := hW.toArmPre
    have hc : TurnOk 16 p16 = true := by decide +kernel
    have hc1 : Std1 p16 = true := by decide +kernel
    have hsz := hW1.size
    have hn0 := hW1.n0
    have hcl : ps.length < 2 ^ 60 := by
      have : 1 * ps.length ≤ n * ps.length := Nat.mul_le_mul_right _ hn0
      omega
    have hN := hW.N_le
    obtain ⟨⟨hdf, f, hpl⟩, hT, h27, h31, h28, h29, h30⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixB])
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have e28 : (Sym.bin .sub .W64 (.var 28) (.lit 18446744073709551488)).eval (p16.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (i + 16)) := by
      show BinOp.apply .sub .W64 (g 28) (BitVec.ofNat 64 18446744073709551488) = _
      rw [h28]
      exact sub128
    have e21 : (Sym.var 21).eval (p16.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have e29 : (Sym.var 29).eval (p16.envAt k g st.data) = BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) := h29
    have e30 : (Sym.var 30).eval (p16.envAt k g st.data) = BitVec.ofNat 64 (ps.length / 16 * 16) := h30
    have hv : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S0.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S0.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht,
        word_ev hW1 hS hc hT ht (by omega) hA h31⟩
    have hv1 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S1.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S1.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have hv2 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S2.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S2.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have hv3 : ∀ t < 16, (∀ u < 8, findWrite 8 (8 * t + u) wP16.S3.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) ∧
        (Sym.bin .and .W64 (.var 31) (.load 7 (8 * t) 8)).eval (p16.envAt k g st.data) =
          BitVec.ofNat 64 (ps.getD (i + t) 0 % 2 ^ (N - deep)) := fun t ht =>
      ⟨(by decide +kernel : ∀ t < 16, ∀ u < 8, findWrite 8 (8 * t + u) wP16.S3.mem =
        some (.bin .and .W64 (.var 31) (.load 7 (8 * t) 8), u)) t ht, (hv t ht).2⟩
    have e80 : (Sym.bin .mul .W64 (.var 30) (.lit 8)).eval (p16.envAt k g st.data) =
        BitVec.ofNat 64 (8 * (ps.length / 16 * 16)) := by
      rw [mul_ev (env := p16.envAt k g st.data) (n := 8) e30 rfl, Nat.mul_comm]
    have hend : (!(SBool.cmp .eq .W64 (.var 29) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))).eval
        (p16.envAt k g st.data)) = false → ps.length / 16 * 16 = i + 16 := fun h => by
      rw [eq_ev e29 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    refine At2.walk hp hA (cuts := cutsP) (jt := jtP) wP16 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
      fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.var 29) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))).eval
          (p16.envAt k g st.data)) = true := ht.1
      rw [eq_ev e29 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .sub .W64 (.var 28) (.lit 18446744073709551488)),
          (32, .bin .add .W64 (.var 9) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))),
          (33, .bin .add .W64 (.var 24) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488)))] p16 p16 7 wP16.S0
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        have hT1 : TurnAt m0 ps.length 16 (i + 16) (gOf [(28, .bin .sub .W64 (.var 28) (.lit 18446744073709551488)),
            (32, .bin .add .W64 (.var 9) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488))),
            (33, .bin .add .W64 (.var 24) (.bin .sub .W64 (.var 28) (.lit 18446744073709551488)))]
            (p16.envAt k g st.data)) :=
          turnAt_of (by omega) (by rw [← h9, ← e28]; rfl) (by rw [← e28]; rfl)
        refine run16 hp hW hS r (i + 16) (by omega) _ _ (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p16) hpc
          hok (by decide +kernel) (by decide +kernel) (by decide) hc rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h31, e28, h29, h30⟩)
        exact e28
    · have heq := hend ht.2.1
      have he : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p16.envAt k g st.data) = true := ht.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_true_eq] at he
      have hok : edgeOk2 [] p16 pd 7 wP16.S1 [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv1
      rw [← heq, ← he] at hpl1
      exact .done _ ⟨_, to_std1 hA hc1 (turn_new hc hT hpl) hm (B := pd) hpc hok (by decide +kernel)
        (by decide +kernel) (by decide) rfl rfl rfl (by decide +kernel) ⟨(df_leaf hm).trans hdf, f, hpl1⟩⟩
    · have heq := hend ht.2.2.1
      have hne : (SBool.cmp .eq .W64 (.var 21) (.var 30)).eval (p16.envAt k g st.data) = false := ht.2.1
      rw [eq_ev e21 e30 (by omega) (by omega), decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .var 30), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] p16 p1 7 wP16.S2
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv2
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 1 (ps.length / 16 * 16) (gOf [(28, .var 30),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (p16.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine run1 hp hW hS (ps.length - ps.length / 16 * 16 - 1) (ps.length / 16 * 16) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p1) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h30⟩)
      exact e80
    · have heq := hend ht.2.2.1
      have h12 := test12 (env := p16.envAt k g st.data) h21 ht.1
      have hok : edgeOk2 [(28, .var 30), (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] p16 p4 7 wP16.S3
          [(0, 0, 608), (8, 0, 128)] = true := by decide +kernel
      have hpl1 := turn_leaf hW1 hS (by decide) hc hT hA hpl hm (edgeOk2_within hok) (by decide +kernel) hv3
      rw [← heq] at hpl1
      have hT1 : TurnAt m0 ps.length 4 (ps.length / 16 * 16) (gOf [(28, .var 30),
          (30, .bin .and .W64 (.lit 1152921504606846972) (.var 21)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 30) (.lit 8))),
          (33, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 30) (.lit 8)))] (p16.envAt k g st.data)) :=
        turnAt_of (by omega) (by rw [← h9, ← e80]; rfl) (by rw [← e80]; rfl)
      refine run4 hp hW hS ((ps.length / 4 * 4 - ps.length / 16 * 16 - 4) / 4) (ps.length / 16 * 16) (by omega) _ _
        (to_turn hW1 hS hA hc1 (turn_new hc hT hpl) hm (B := p4) hpc hok (by decide +kernel) (by decide +kernel)
          (by decide) (by decide +kernel) rfl rfl rfl (by decide +kernel) ?_ hT1 hpl1
          ⟨⟨(df_leaf hm).trans hdf, fixB_of f rfl rfl rfl rfl rfl rfl rfl, hpl1⟩, hT1, h27, h30, ?_⟩)
      · exact e80
      · show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846972) (g 21) = _
        rw [h21]
        exact and4 hcl

end

end

end ProverAsm.Commit.X64.Rows
