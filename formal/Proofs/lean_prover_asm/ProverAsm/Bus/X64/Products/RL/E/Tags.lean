module

public import ProverAsm.Bus.X64.Products.RL.E.Step

/-!
# `gkr::prove_products_with`: `RL`'s part e, the slots' tags

From the tags' setup (`zs`) the code clears the slots' tags four at a time (`z4`) then one at a time
(`z1`) to `zj`. `z4`'s and `z1`'s own region 1 (region 26) is a window in the slots' block (born:
the block came from `posix_memalign`), the tags it clears: 1160 bytes from the slot `1409` (`Z4`),
8 bytes at the slot `1413` plus `1414` (`Z1`). `zWin` places the window in the block that part e
holds (`XS`), so each edge (`z_edge`, by `RL.rl_fresh`) writes a live `Blk` and its window is new
(`fresh2_win`). The tags' facts (`zInv`) go from edge to edge by the walks' decided ghosts and
conditions (`z4_z4` and the rest, the count's bytes below `2 ^ 63`: `xs_bound`).
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN RL
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ### The cuts -/

/-- A source of the tags' or the reduction's walks. -/
abbrev ZCut (A : Cut2) : Prop := A = zs ∨ A = z4 ∨ A = z1 ∨ A = j969 ∨ A = rd

/-- A target of the tags' or the reduction's walks. -/
abbrev ZTgt (B : Cut2) : Prop := B = zj ∨ B = z4 ∨ B = z1 ∨ B = rd ∨ B = c975

theorem z4_std : Std z4 := ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩
theorem z1_std : Std z1 := ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩
theorem rd_std : Std rd := ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨_, rfl⟩⟩

theorem z4_rs : z4.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(1412, 1160)] := rfl
theorem z1_rs : z1.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(1412, 8)] := rfl
theorem rd_rs : rd.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(1429, 296)] := rfl

theorem plain_rs {c : Cut2} (h : Plain c) : ∃ t, c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t :=
  ⟨[], by rw [h.rs, List.append_nil]⟩

theorem zc_std {A : Cut2} (h : ZCut A) : Std A := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact zs_plain.std
  · exact z4_std
  · exact z1_std
  · exact j969_plain.std
  · exact rd_std

theorem zt_std {B : Cut2} (h : ZTgt B) : Std B := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact zj_plain.std
  · exact z4_std
  · exact z1_std
  · exact rd_std
  · exact c975_plain.std

theorem zc_rs {A : Cut2} (h : ZCut A) : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact plain_rs zs_plain
  · exact ⟨_, z4_rs⟩
  · exact ⟨_, z1_rs⟩
  · exact plain_rs j969_plain
  · exact ⟨_, rd_rs⟩

theorem zt_rs {B : Cut2} (h : ZTgt B) : ∃ t, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact plain_rs zj_plain
  · exact ⟨_, z4_rs⟩
  · exact ⟨_, z1_rs⟩
  · exact ⟨_, rd_rs⟩
  · exact plain_rs c975_plain

theorem zc_born {A : Cut2} (h : ZCut A) : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 26 ≤ r := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem zc_i {A : Cut2} (h : ZCut A) : A.i ≠ 7714 ∧ slotCut A.i = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem zt_i {B : Cut2} (h : ZTgt B) : B.i ≠ 7714 ∧ slotCut B.i = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The sources' regions `hsOf` names: their windows (region 26). -/
theorem zc_hs {A : Cut2} (h : ZCut A) {r : Nat} (hr : r ∈ hsOf A.i) : r = 26 := by
  have e : hsOf A.i = [] ∨ hsOf A.i = [26] := by rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases e with e | e <;> rw [e] at hr
  · cases hr
  · exact List.mem_singleton.mp hr

theorem zt_bounds {B : Cut2} (h : ZTgt B) : B.bounds.drop 17 = [] := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact zj_plain.bounds_drop
  · simp [z4, cutE, cutL, cutB, cut3, cut2, alignB, constAl, consts_length]
  · simp [z1, cutE, cutL, cutB, cut3, cut2, alignB, constAl, consts_length]
  · simp [rd, cutE, cutL, cutB, cut3, cut2, alignB, constAl, consts_length]
  · exact c975_plain.bounds_drop

/-! ### The window in the slots' block -/

/-- The slots' count's bytes are below `2 ^ 63`: none, or the live block part e holds (`XS`). -/
theorem xs_bound {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} {d' : DataMem} (hx : XS T sc bk σ g d) (hm : LiveMapped σ d') :
    384 * (g 1403).toNat < 2 ^ 63 := by
  obtain ⟨cap, -, h8, -, -, ho⟩ := hx
  by_cases h0 : g 1408 = 0
  · rw [← h8, h0]; decide
  · have hb := (ho.live _ (List.mem_append_left _ (by rw [vblk_ne h0]; exact List.mem_singleton_self _))).1
    have := (hm _ hb).2.2.2
    rwa [h8] at this

/-- The windows: at `z4` 1160 bytes from 1412, at `z1` 8 bytes from 1412, at `rd` 296 bytes from 1429. -/
abbrev ZW (i n u : Nat) : Prop :=
  (i = 7971 ∧ n = 1160 ∧ u = 1412) ∨ (i = 7989 ∧ n = 8 ∧ u = 1412) ∨ (i = 8184 ∧ n = 296 ∧ u = 1429)

/-- **The window in the slots' block**: at `z4` (`Z4`), `z1` (`Z1`) or `rd` (`RD`), the window (`ZW`)
lies in the block part e holds (`XS`), live and allowed, which does not wrap. -/
theorem zWin {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} {d' : DataMem} {i n u : Nat} (hx : XS T sc bk σ g d)
    (hz : zInv i g) (hi : ZW i n u) (hm : LiveMapped σ d') :
    (g 1407, 384 * (g 1403).toNat) ∈ σ.live ∧ bk (g 1407, 384 * (g 1403).toNat) ∧
      NoWrap (g 1407) (384 * (g 1403).toNat) ∧
      (g 1407).toNat ≤ (g u).toNat ∧ (g u).toNat + n ≤ (g 1407).toNat + 384 * (g 1403).toNat := by
  obtain ⟨cap, -, h8, -, -, ho⟩ := hx
  have hc : g 1403 ≠ 0 := by
    intro h0
    rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨-, h2, -, h4, -⟩ := zInv_z4.mp hz
      rw [h0] at h4; simp at h4; omega
    · obtain ⟨c, -, h2, -, -, h5, -⟩ := zInv_z1.mp hz
      rw [h0] at h2; simp at h2; omega
    · obtain ⟨h1, -, h3, -⟩ := zInv_rd.mp hz
      rw [h0] at h1; simp at h1; omega
  have hmem : (g 1407, 384 * (g 1403).toNat) ∈ vblk 384 (g 1408) (g 1407) ++ eBlocks g cap := by
    rw [h8, vblk_ne hc]; exact List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨hlv, hbk⟩ := ho.live _ hmem
  have hnw : NoWrap (g 1407) (384 * (g 1403).toNat) := (hm _ hlv).2.1
  unfold NoWrap at hnw
  refine ⟨hlv, hbk, hnw, ?_⟩
  rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, h2, -, h4, -, h6⟩ := zInv_z4.mp hz
    rw [h6, toNat_add_ofNat _ _ (by omega)]
    omega
  · obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := zInv_z1.mp hz
    have e13 : (g 1413).toNat = (g 1407).toNat + 384 * c := by rw [h1, toNat_add_ofNat _ _ (by omega)]
    rw [h6, BitVec.toNat_add, e13, Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := zInv_rd.mp hz
    rw [h4, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A byte of the source's region 26 below its size: in the window, so in the slots' block. -/
theorem zWinA [Host] {k : Nat} {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {A : Cut2} (hA3 : ZCut A) {g : Nat → BitVec 64} {d : MachineData} {d' : DataMem}
    (hx : XS T sc bk σ g d) (hz : zInv A.i g) (hm : LiveMapped σ d') {q : Nat × Nat × Nat} (hq1 : q.1 = 26)
    (hq : q.2.2 ≤ sizeAt A.toCut 26) {x : BitVec 64} (hxq : InLim (A.envAt k g d) [q] x) :
    (g 1407, 384 * (g 1403).toNat) ∈ σ.live ∧ bk (g 1407, 384 * (g 1403).toNat) ∧
      InRange (g 1407) (384 * (g 1403).toNat) x := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hxq
  rw [List.mem_singleton] at hq'
  subst hq'
  have hb' : (A.regions g)[q'.1]? = some (b, sz) := hb
  rw [hq1, Cut.regions_get] at hb'
  have hw : ∀ n u, ZW A.i n u → A.rs[26]? = some (u, n) →
      (g 1407, 384 * (g 1403).toNat) ∈ σ.live ∧ bk (g 1407, 384 * (g 1403).toNat) ∧
        InRange (g 1407) (384 * (g 1403).toNat) x := by
    intro n u hi hr
    obtain ⟨hlv, hbk, hnw, hlo, hhi⟩ := zWin hx hz hi hm
    have e : sizeAt A.toCut 26 = n := by
      unfold sizeAt; rw [show A.toCut.rs = A.rs from rfl, hr]; rfl
    rw [e] at hq
    rw [hr] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨hlv, hbk, (inRange_iff hnw).mpr (by omega)⟩
  rcases hA3 with rfl | rfl | rfl | rfl | rfl
  · rw [zs_plain.rs] at hb'; cases hb'
  · exact hw 1160 1412 (.inl ⟨rfl, rfl, rfl⟩) rfl
  · exact hw 8 1412 (.inr (.inl ⟨rfl, rfl, rfl⟩)) rfl
  · rw [j969_plain.rs] at hb'; cases hb'
  · exact hw 296 1429 (.inr (.inr ⟨rfl, rfl, rfl⟩)) rfl


/-! ### The tags' facts along an edge -/

theorem filter_lookup {l : List (Nat × Sym)} {a j : Nat} (h : j ≠ a) :
    (l.filter (·.1 != a)).lookup j = l.lookup j := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨u, s⟩ := q
    by_cases hu : u = a
    · subst hu
      have : (j == u) = false := by simpa using h
      simp [List.lookup_cons, this, ih]
    · have : (u != a) = true := by simpa using hu
      simp only [List.filter_cons, this, ↓reduceIte, List.lookup_cons]
      split <;> simp_all

/-- Under `winσ` the window's ghost `w` is ghost `a` plus ghost `b`. -/
theorem gOf_winσ [Kraken.Labels] {w a b : Nat} {σ : List (Nat × Sym)} (ha : a ≠ w) (hb : b ≠ w) (env : Env) :
    gOf (winσ w a b σ) env w = gOf (winσ w a b σ) env a + gOf (winσ w a b σ) env b := by
  have e : ∀ j, j ≠ w → (winσ w a b σ).lookup j = σ.lookup j := fun j hj => by
    simp only [winσ, List.lookup_cons, show (j == w) = false by simpa using hj]
    exact filter_lookup hj
  have e3 : sv (winσ w a b σ) a = sv σ a := by unfold sv; rw [e a ha]
  have e4 : sv (winσ w a b σ) b = sv σ b := by unfold sv; rw [e b hb]
  unfold gOf
  rw [e3, e4]
  simp only [sv, winσ, List.lookup_cons, BEq.rfl, Option.getD_some, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- Into `z1` the window's ghost (1412) is the slot's (1413) plus the offset (1414) (`zσ`). -/
theorem zσ_1412 [Kraken.Labels] {A B : Cut2} {S : SState} (hB : B.i = 7989) (env : Env) :
    gOf (zσ A B S) env 1412 = gOf (zσ A B S) env 1413 + gOf (zσ A B S) env 1414 := by
  simp only [zσ, hB, ↓reduceIte]
  exact gOf_winσ (by decide) (by decide) env

/-- Into `rd` the window's ghost (1429) is the block's (1407) plus the offset (1426) (`zσ`). -/
theorem zσ_1429 [Kraken.Labels] {A B : Cut2} {S : SState} (hB : B.i = 8184) (env : Env) :
    gOf (zσ A B S) env 1429 = gOf (zσ A B S) env 1407 + gOf (zσ A B S) env 1426 := by
  simp only [zσ, hB, ↓reduceIte]
  exact gOf_winσ (by decide) (by decide) env

theorem pos_of_ne {x : BitVec 64} (h : x ≠ 0) : 0 < x.toNat := by
  rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) h
  · exact h0

/-- `4 + x` below `y`. -/
theorem add4_toNat {x y : BitVec 64} (h : x.toNat + 4 ≤ y.toNat) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 4) x).toNat = x.toNat + 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := y.isLt
  omega

/-- `384 + x` below `y`. -/
theorem add384_toNat {x y : BitVec 64} (h : x.toNat + 384 ≤ y.toNat) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 384) x).toNat = x.toNat + 384 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := y.isLt
  omega

/-- The setup's sum of `TOPOLOGY`'s counts less one, the count less one (`ZS`). -/
theorem zs_sub {g : Nat → BitVec 64} (hzs : ZS g) (h0 : g 1403 ≠ 0) :
    (BinOp.apply .add .W64 (g 1404) (g 1405) - BitVec.ofNat 64 1).toNat = (g 1403).toNat - 1 := by
  have hs : BinOp.apply .add .W64 (g 1404) (g 1405) = g 1403 := by
    rw [hzs]; simp only [BinOp.apply, low_W64, ext_W64]; exact BitVec.add_comm _ _
  rw [hs, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, toNat_sub_ofNat (by have := pos_of_ne h0; omega)]

/-- The setup to `z4`: at least four slots. -/
theorem zs_z4 {g g' : Nat → BitVec 64} (hzs : ZS g)
    (h3 : 3 ≤ (BinOp.apply .add .W64 (g 1404) (g 1405) - BitVec.ofNat 64 1).toNat) (h0 : g 1403 ≠ 0)
    (hb : 384 * (g 1403).toNat < 2 ^ 63) (e9 : g' 1409 = BitVec.ofNat 64 0)
    (e10 : g' 1410 = BinOp.apply .and .W64 (g 1403) (BitVec.ofNat 64 36028797018963964))
    (e11 : g' 1411 = BinOp.apply .and .W32 (g 1403) (BitVec.ofNat 64 3)) (e12 : g' 1412 = g 1407)
    (e3 : g' 1403 = g 1403) (e7 : g' 1407 = g 1407) : Z4 g' := by
  rw [zs_sub hzs h0] at h3
  have h55 : (g 1403).toNat < 2 ^ 55 := by omega
  have a10 : (g' 1410).toNat = (g 1403).toNat - (g 1403).toNat % 4 := by rw [e10, mask_toNat _ h55]
  have a11 : (g' 1411).toNat = (g 1403).toNat % 4 := by rw [e11, and3_toNat]
  have a9 : (g' 1409).toNat = 0 := by rw [e9]; rfl
  have a3 : (g' 1403).toNat = (g 1403).toNat := by rw [e3]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [e12, e7, a9]
  simp

/-- The setup to `z1`: one to three slots. -/
theorem zs_z1 {g g' : Nat → BitVec 64} (hzs : ZS g)
    (h3 : (BinOp.apply .add .W64 (g 1404) (g 1405) - BitVec.ofNat 64 1).toNat < 3) (h0 : g 1403 ≠ 0)
    (e13 : g' 1413 = g 1407) (e14 : g' 1414 = BitVec.ofNat 64 0)
    (e11 : g' 1411 = BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .and .W32 (g 1403) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 7)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .and .W32 (g 1403)
        (BitVec.ofNat 64 3)) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2)))
    (e12 : g' 1412 = g' 1413 + g' 1414) (e3 : g' 1403 = g 1403) (e7 : g' 1407 = g 1407) : Z1 g' := by
  rw [zs_sub hzs h0] at h3
  have hc0 := pos_of_ne h0
  have h4 : (BinOp.apply .and .W32 (g 1403) (BitVec.ofNat 64 3)).toNat = (g 1403).toNat := by
    rw [and3_toNat]; omega
  have a11 : (g' 1411).toNat = 384 * (g 1403).toNat := by rw [e11, s384_toNat (by omega), h4]
  have a14 : (g' 1414).toNat = 0 := by rw [e14]; rfl
  have a3 : (g' 1403).toNat = (g 1403).toNat := by rw [e3]
  exact ⟨0, by rw [e13, e7]; simp, by omega, by omega, by omega, by omega, e12⟩

/-- `z4` to itself: four more slots. -/
theorem z4_z4 {g g' : Nat → BitVec 64} (hz : Z4 g) (hne : g 1410 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1409))
    (e9 : g' 1409 = BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1409)) (e10 : g' 1410 = g 1410)
    (e11 : g' 1411 = g 1411) (e12 : g' 1412 = g 1412 + BitVec.ofInt 64 1536) (e3 : g' 1403 = g 1403)
    (e7 : g' 1407 = g 1407) : Z4 g' ∧ (g' 1410).toNat - (g' 1409).toNat < (g 1410).toNat - (g 1409).toNat := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  have hx := add4_toNat h2
  have hne' : (g 1410).toNat ≠ (g 1409).toNat + 4 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hx]; exact h))
  have a9 : (g' 1409).toNat = (g 1409).toNat + 4 := by rw [e9, hx]
  have a10 : (g' 1410).toNat = (g 1410).toNat := by rw [e10]
  have a11 : (g' 1411).toNat = (g 1411).toNat := by rw [e11]
  have a3 : (g' 1403).toNat = (g 1403).toNat := by rw [e3]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, ?_⟩, by omega⟩
  rw [e12, e7, h6, a9, BitVec.add_assoc, show BitVec.ofInt 64 1536 = BitVec.ofNat 64 1536 by decide,
    show 384 * ((g 1409).toNat + 4) = 384 * (g 1409).toNat + 1536 by omega, BitVec.ofNat_add]

/-- `z4` to `z1`: the slots left over. -/
theorem z4_z1 {g g' : Nat → BitVec 64} (hz : Z4 g) (heq : g 1410 = BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1409))
    (h11 : g 1411 ≠ 0) (hb : 384 * (g 1403).toNat < 2 ^ 63)
    (e13 : g' 1413 = BinOp.apply .add .W64 (g 1407) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1409))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1409)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 7)))
    (e14 : g' 1414 = BitVec.ofNat 64 0)
    (e11 : g' 1411 = BinOp.apply .add .W64 (BinOp.apply .shl .W32 (g 1411) (BitVec.ofNat 64 7))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (g 1411) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2)))
    (e12 : g' 1412 = g' 1413 + g' 1414) (e3 : g' 1403 = g 1403) (e7 : g' 1407 = g 1407) :
    Z1 g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  have h10 : (g 1410).toNat = (g 1409).toNat + 4 := by rw [heq, add4_toNat h2]
  have h11' := pos_of_ne h11
  have a11 : (g' 1411).toNat = 384 * (g 1411).toNat := by rw [e11, s384_toNat h5]
  have a14 : (g' 1414).toNat = 0 := by rw [e14]; rfl
  have a3 : (g' 1403).toNat = (g 1403).toNat := by rw [e3]
  exact ⟨(g 1409).toNat + 4, by rw [e13, sNext_eq (by omega), e7], by omega, by omega, by omega, by omega, e12⟩

/-- `z1` to itself: the next slot. -/
theorem z1_z1 {g g' : Nat → BitVec 64} (hz : Z1 g) (hne : g 1411 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 384) (g 1414))
    (e14 : g' 1414 = BinOp.apply .add .W64 (BitVec.ofNat 64 384) (g 1414)) (e13 : g' 1413 = g 1413)
    (e11 : g' 1411 = g 1411) (e12 : g' 1412 = g' 1413 + g' 1414) (e3 : g' 1403 = g 1403)
    (e7 : g' 1407 = g 1407) : Z1 g' ∧ (g' 1411).toNat - (g' 1414).toNat < (g 1411).toNat - (g 1414).toNat := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := hz
  have h384 : (g 1414).toNat + 384 ≤ (g 1411).toNat := by omega
  have hx := add384_toNat h384
  have hne' : (g 1411).toNat ≠ (g 1414).toNat + 384 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hx]; exact h))
  have a14 : (g' 1414).toNat = (g 1414).toNat + 384 := by rw [e14, hx]
  have a11 : (g' 1411).toNat = (g 1411).toNat := by rw [e11]
  have a3 : (g' 1403).toNat = (g 1403).toNat := by rw [e3]
  exact ⟨⟨c, by rw [e13, e7]; exact h1, by omega, by omega, by omega, by omega, e12⟩, by omega⟩

/-- The reduction's end as the code computes it (`sEnd`): the count's bytes (`ZS`). -/
theorem end_toNat {a b c : BitVec 64} (hc : c = a + b) (hb : 384 * c.toNat < 2 ^ 63) :
    (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 a (BinOp.apply .mul .W64 a (BitVec.ofNat 64 2))) (BitVec.ofNat 64 7))
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 b (BinOp.apply .mul .W64 b (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 7))).toNat = 384 * c.toNat := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have h2 : (BitVec.ofNat 64 2).toNat = 2 := rfl
  have hc' : c.toNat = (a.toNat + b.toNat) % 2 ^ 64 := by rw [hc, BitVec.toNat_add]
  simp only [BinOp.apply, low_W64, ext_W64, h7]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, h2, h64]
  rw [h64] at hc'
  omega

/-- `j969` to the reduction: from the first slot to the count's bytes. -/
theorem j969_rd {g g' : Nat → BitVec 64} (hzs : ZS g) (hb : 384 * (g 1403).toNat < 2 ^ 63) (h0 : g 1403 ≠ 0)
    (e26 : g' 1426 = BitVec.ofNat 64 0)
    (e27 : g' 1427 = BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 1405) (BinOp.apply .mul .W64 (g 1405) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 7))
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 1404) (BinOp.apply .mul .W64 (g 1404) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 7)))
    (e29 : g' 1429 = g' 1407 + g' 1426) (e3 : g' 1403 = g 1403) : RD g' := by
  have he := end_toNat hzs hb
  have h1 := pos_of_ne h0
  have a26 : (g' 1426).toNat = 0 := by rw [e26]; rfl
  refine ⟨by rw [e27, e3, he], by omega, by rw [e27, he]; omega, e29⟩

/-- The reduction to itself: the next slot. -/
theorem rd_rd {g g' : Nat → BitVec 64} (hr : RD g) (hne : g 1427 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 384) (g 1426))
    (e26 : g' 1426 = BinOp.apply .add .W64 (BitVec.ofNat 64 384) (g 1426)) (e27 : g' 1427 = g 1427)
    (e29 : g' 1429 = g' 1407 + g' 1426) (e3 : g' 1403 = g 1403) :
    RD g' ∧ (g' 1427).toNat - (g' 1426).toNat < (g 1427).toNat - (g 1426).toNat := by
  obtain ⟨h1, h2, h3, -⟩ := hr
  have h384 : (g 1426).toNat + 384 ≤ (g 1427).toNat := by omega
  have hx := add384_toNat h384
  have hne' : (g 1427).toNat ≠ (g 1426).toNat + 384 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hx]; exact h))
  have a26 : (g' 1426).toNat = (g 1426).toNat + 384 := by rw [e26, hx]
  have a27 : (g' 1427).toNat = (g 1427).toNat := by rw [e27]
  have a3 : (g' 1403).toNat = (g 1403).toNat := by rw [e3]
  exact ⟨⟨by omega, by omega, by omega, e29⟩, by omega⟩

/-! ### The conditions of the tags' walks -/

section
variable [Kraken.Labels] {env : Env}

theorem c0_true (h : c0.eval env = true) : env.vars 1403 = 0 := by
  simpa [c0, SBool.eval, CmpOp.apply, Sym.eval, v] using h

theorem c0_false (h : c0.eval env = false) : env.vars 1403 ≠ 0 := by
  simpa [c0, SBool.eval, CmpOp.apply, Sym.eval, v] using h

theorem cz3_true (h : cz3.eval env = true) :
    3 ≤ (BinOp.apply .add .W64 (env.vars 1404) (env.vars 1405) - BitVec.ofNat 64 1).toNat := by
  simp only [cz3, SBool.eval, CmpOp.apply, Sym.eval, v, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
    Nat.not_lt, low_W64] at h
  simpa [BinOp.apply] using h

theorem cz3_false (h : cz3.eval env = false) :
    (BinOp.apply .add .W64 (env.vars 1404) (env.vars 1405) - BitVec.ofNat 64 1).toNat < 3 := by
  simp only [cz3, SBool.eval, CmpOp.apply, Sym.eval, v, Bool.not_eq_false', BitVec.ult, decide_eq_true_eq,
    low_W64] at h
  simpa [BinOp.apply] using h

theorem cz4_true (h : cz4.eval env = true) :
    env.vars 1410 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 4) (env.vars 1409) := by
  simpa [cz4, SBool.eval, CmpOp.apply, Sym.eval, v] using h

theorem cz4_false (h : cz4.eval env = false) :
    env.vars 1410 = BinOp.apply .add .W64 (BitVec.ofNat 64 4) (env.vars 1409) := by
  simpa [cz4, SBool.eval, CmpOp.apply, Sym.eval, v] using h

theorem c11_false (h : c11.eval env = false) : env.vars 1411 ≠ 0 := by
  simpa [c11, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, v] using h

theorem c1401_false (h : c1401.eval env = false) : env.vars 1401 ≠ 0 := by
  simpa [c1401, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, v] using h

theorem cRd_false (h : cRd.eval env = false) :
    env.vars 1427 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 384) (env.vars 1426) := by
  simpa [cRd, SBool.eval, CmpOp.apply, Sym.eval, v] using h

theorem cz1_true (h : cz1.eval env = true) :
    env.vars 1411 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 384) (env.vars 1414) := by
  simpa [cz1, SBool.eval, CmpOp.apply, Sym.eval, v] using h

end

/-! ### An edge of the tags' walks -/

/-- `RL`'s regions to the `ProverState`'s, under ghosts that keep theirs, at two cuts that start with
them. -/
theorem regs26 {A B : Cut2} (hA : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (hB : ∃ t, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t) {g g' : Nat → BitVec 64}
    (hg : ∀ p ∈ baseRs ++ constRs ++ (taskG, 1) :: psR, g' p.1 = g p.1) :
    ∀ r < 26, (B.regions g')[r]? = (A.regions g)[r]? := by
  obtain ⟨tA, eA⟩ := hA
  obtain ⟨tB, eB⟩ := hB
  intro r hr
  have hl : (baseRs ++ constRs ++ (taskG, 1) :: psR).length = 26 := by
    rw [List.length_append, baseRs_constRs_length]; rfl
  rw [Cut.regions_get, Cut.regions_get, eA, eB,
    List.getElem?_append_left (l₁ := baseRs ++ constRs ++ (taskG, 1) :: psR) (by omega),
    List.getElem?_append_left (l₁ := baseRs ++ constRs ++ (taskG, 1) :: psR) (by omega)]
  cases hp : (baseRs ++ constRs ++ (taskG, 1) :: psR)[r]? with
  | none => rfl
  | some p => simp only [Option.map_some, hg p (List.mem_of_getElem? hp)]

/-- The ghosts of `RL`'s regions to the `ProverState`'s: base ones or `IN_TASK`'s byte's. -/
theorem rsP_ghost {p : Nat × Nat} (hp : p ∈ baseRs ++ constRs ++ (taskG, 1) :: psR) : BaseG p.1 ∨ p.1 = 41 := by
  rcases List.mem_append.mp hp with hp | hp
  · exact .inl (baseRs_ghosts p hp)
  · simp only [psR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inr rfl
    · exact .inl (.inl (by decide))

/-- The `ProverState`'s alias at a cut whose regions start with `RL`'s. -/
theorem psA_alias [Host] {k : Nat} {c : Cut2} (hrs : ∃ t, c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    (g : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ psA, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [psA, List.mem_singleton] at hq
  subst hq
  obtain ⟨t, ht⟩ := hrs
  have e : (c.envAt k g d).regions[25]? = some (g 3, 288) := by
    show (c.regions g)[25]? = _
    rw [Cut.regions_get, ht, rsP_25]; rfl
  simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, BitVec.ofInt_ofNat]
  exact (BitVec.add_zero _).symm

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At a cut `i` of part e: `Base` and `PR` with part e's facts there (`xeAt`). -/
abbrev PE (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (xeAt T sc (Blk σ0 m0 T pool wp cell sc a) i) g d

/-- At cut `c` of part e. -/
abbrev AtE (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (c : Cut2) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c (PE rt σ0 m0 T pool wp cell dtpoff sc a c.i) g st

/-- **An edge of the tags' or the reduction's walks** (`zEdge`): `RL.rl_fresh` with the writes in the
window, a live `Blk` (`zWinA`), or `IN_TASK`'s byte, `B`'s window new in the block (`fresh2_win`, by
`zWin`), `XS` carried and the facts at `B` given (`hz`, from `ZS` and the count's bytes below
`2 ^ 63`). -/
theorem z_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hA3 : ZCut A) (hB3 : ZTgt B) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PE rt σ0 m0 T pool wp cell dtpoff sc a A.i) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (he : zEdge A B Sy = true)
    (hz : ZS g → 384 * (g 1403).toNat < 2 ^ 63 → zInv A.i g →
      zInv B.i (gOf (zσ A B Sy) (A.envAt k g st.data))) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (PE rt σ0 m0 T pool wp cell dtpoff sc a B.i)
      (gOf (zσ A B Sy) (A.envAt k g st.data)) st' := by
  obtain ⟨hok, hkeys, hrl, hek, hL, hlim, hsz⟩ := zEdge_parts he
  have hAi := zc_i hA3
  have hBi := zt_i hB3
  have hrlg : ∀ j, rlKeep j = true → gOf (zσ A B Sy) (A.envAt k g st.data) j = g j := fun j hj => gOf_keep (hrl j hj)
  have hekg : ∀ j, eKeep j = true → gOf (zσ A B Sy) (A.envAt k g st.data) j = g j := fun j hj => gOf_keep (hek j hj)
  have h41 : g 41 = sc.tbs 0 + dtpoff := hA.p.2.inTask.2
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hxA : ∀ {σr : RtState} {d : MachineData}, xeAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i σr g d →
      XS T sc (Blk σ0 m0 T pool wp cell sc a) σr g d ∧ zInv A.i g := fun h => by
    rwa [xeAt_S hAi.1 hAi.2] at h
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA.p.2.rt
  obtain ⟨hxs1, hzA⟩ := hxA hx1
  have hzs1 : ZS g := by obtain ⟨-, -, -, h, -⟩ := hxs1; exact h
  have hzB := hz hzs1 (xs_bound hxs1 hrt1.2.1.1.2.2) hzA
  have hxs' : ∀ {σr : RtState} {d : MachineData}, XS T sc (Blk σ0 m0 T pool wp cell sc a) σr g d →
      XS T sc (Blk σ0 m0 T pool wp cell sc a) σr (gOf (zσ A B Sy) (A.envAt k g st.data)) d := fun h =>
    xs_carry hrlg (fun j hj => hekg j (eKeep_gl hj)) (fun j hj => hekg j (eKeep_sl hj)) (fun _ _ _ _ => rfl)
      (fun _ h => h) h
  /- a write of region 26: in the slots' block -/
  have hw : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data → XS T sc (Blk σ0 m0 T pool wp cell sc a) σr g st.data →
      ∀ q ∈ A.dirty.tail ++ limOf Sy, q.1 = 26 → ∀ x, InLim (A.envAt k g st.data) [q] x →
        (g 1407, 384 * (g 1403).toNat) ∈ σr.live ∧ Blk σ0 m0 T pool wp cell sc a (g 1407, 384 * (g 1403).toNat) ∧
          InRange (g 1407) (384 * (g 1403).toNat) x :=
    fun σr hrt hx q hq hq1 x hxq => zWinA hA3 hx hzA hrt.2.1.1.2.2 hq1 (hsz q hq hq1) hxq
  refine rl_fresh hpre hS (zc_std hA3) (zt_std hB3) hA hm hpc hok hkeys hL (fun σr hrt hx q hq hst x hxq => ?_)
    (fun j hj => hrl j (rlKeep_PRG hj)) (fun q hq hs x hxq => ?_) ?_ ?_
    (fun q hq => by rw [zt_bounds hB3] at hq; cases hq) (fun σr _ hx hc => ?_)
  · /- the writes: the slots' block, or `IN_TASK`'s byte -/
    rcases (hlim q hq).resolve_left (by rw [hst]; decide) with hq1 | rfl
    · obtain ⟨hlv, hbk, hin⟩ := hw σr hrt (hxA hx).1 q (List.mem_append_right _ hq) hq1 x hxq
      exact .inr ⟨⟨_, hlv, hin⟩, (hbk.1 x hin).1⟩
    · exact .inl ((task_eq_rs (zc_rs hA3) hxq).trans h41)
  · /- the window's bytes: the heap part -/
    obtain ⟨-, hbk, hin⟩ := hw σ1 hrt1 hxs1 q hq (zc_hs hA3 hs) x hxq
    exact hbk.hp hin g
  · /- `B`'s window new -/
    have e7 := hekg 1407 (by decide)
    have e3 := hekg 1403 (by decide)
    have hfw : ∀ n u, ZW B.i n u → B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(u, n)] → 26 ∈ B.born →
        Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf (zσ A B Sy) (A.envAt k g st.data)) 26 := by
      intro n u hi hrs hb26
      obtain ⟨hlv, hbk, hnw, hlo, hhi⟩ := zWin (hxs' hxs1) hzB hi hrt1.2.1.1.2.2
      rw [e7, e3] at hlv hbk hnw
      rw [e7] at hlo
      rw [e7, e3] at hhi
      exact fresh2_win hpre hS (zc_std hA3) (zc_rs hA3) (zc_born hA3) hA h41 hrs hb26
        (regs26 (zc_rs hA3) ⟨_, hrs⟩ fun p hp => (rsP_ghost hp).elim
          (fun h => gOf_base hkeys h) fun h => by rw [h]; exact hrlg 41 (by decide))
        hbk (fun i hi => hk1 _ ((hrt1.2.1.1.2.2 _ hlv).1 i hi)) hnw
        (by rcases hi with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide) ⟨hlo, hhi⟩
    rcases hB3 with rfl | rfl | rfl | rfl | rfl
    · exact fresh2_none (by rw [zj_plain.length])
    · exact hfw 1160 1412 (.inl ⟨rfl, rfl, rfl⟩) rfl (by decide)
    · exact hfw 8 1412 (.inr (.inl ⟨rfl, rfl, rfl⟩)) rfl (by decide)
    · exact hfw 296 1429 (.inr (.inr ⟨rfl, rfl, rfl⟩)) rfl (by decide)
    · exact fresh2_none (by rw [c975_plain.length])
  · /- `B`'s aliases -/
    rcases hB3 with rfl | rfl | rfl | rfl | rfl
    · exact zj_plain.alias _ _
    · exact psA_alias ⟨_, z4_rs⟩ _ _
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact psA_alias ⟨_, z1_rs⟩ _ _ q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨-, -, -, -, -, -, h6⟩ := zInv_z1.mp hzB
        have e : (z1.envAt k (gOf (zσ A z1 Sy) (A.envAt k g st.data)) st'.data).regions[26]? =
            some (gOf (zσ A z1 Sy) (A.envAt k g st.data) 1412, 8) := by
          show (z1.regions _)[26]? = _
          rw [Cut.regions_get, z1_rs]; rfl
        simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, v, BitVec.ofInt_ofNat,
          BitVec.add_zero, BinOp.apply, low_W64, ext_W64]
        exact h6.symm
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact psA_alias ⟨_, rd_rs⟩ _ _ q hq
      · simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨-, -, -, h4⟩ := zInv_rd.mp hzB
        have e : (rd.envAt k (gOf (zσ A rd Sy) (A.envAt k g st.data)) st'.data).regions[26]? =
            some (gOf (zσ A rd Sy) (A.envAt k g st.data) 1429, 296) := by
          show (rd.regions _)[26]? = _
          rw [Cut.regions_get, rd_rs]; rfl
        simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, v, BitVec.ofInt_ofNat,
          BitVec.add_zero, BinOp.apply, low_W64, ext_W64]
        exact h4.symm
    · exact c975_plain.alias _ _
  · /- part e's facts at `B` -/
    rw [xeAt_S hBi.1 hBi.2]
    exact ⟨xs_carry hrlg (fun j hj => hekg j (eKeep_gl hj)) (fun j hj => hekg j (eKeep_sl hj))
      (CellsKept.of_pool hc) (fun _ h => h) (hxA hx).1, hzB⟩

end

end

end ProverAsm.Bus.X64.Products.RL.E
