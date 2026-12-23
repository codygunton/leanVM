module

public import ProverAsm.Bus.X64.Products.RL.E.Step

/-!
# `gkr::prove_products_with`: `RL`'s part e, the slots' tags

From the tags' setup (`zs`) the code clears the slots' tags four at a time (`z4`) then one at a time
(`z1`) to `zj`. `z4`'s and `z1`'s own region 1 (region 26) is a window in the slots' block (born:
the block came from `posix_memalign`), the tags it clears: 1160 bytes from the slot `1409` (`Z4`),
8 bytes at the slot `1413` plus `1414` (`Z1`). `zWin` places the window in the block that part e
holds (`XS`), so each edge (`zE_edge`, by `RL.z_edge`) writes a live `Blk` and its window is new.
The tags' facts (`zInv`) go from edge to edge by the walks' decided ghosts and conditions (`z4_z4` and the rest, the count's bytes below `2 ^ 63`: `xs_bound`).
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

/-! ### The tags' facts along an edge -/

/-- Into `z1` the window's ghost (1412) is the slot's (1413) plus the offset (1414) (`zσ`). -/
theorem zσ_1412 [Kraken.Labels] {A B : Cut2} {S : SState} (hB : B.i = 7989) (env : Env) :
    gOf (zσ eWs A B S) env 1412 = gOf (zσ eWs A B S) env 1413 + gOf (zσ eWs A B S) env 1414 :=
  zσ_win (by rw [hB]; rfl) (by decide) (by decide) env

/-- Into `rd` the window's ghost (1429) is the block's (1407) plus the offset (1426) (`zσ`). -/
theorem zσ_1429 [Kraken.Labels] {A B : Cut2} {S : SState} (hB : B.i = 8184) (env : Env) :
    gOf (zσ eWs A B S) env 1429 = gOf (zσ eWs A B S) env 1407 + gOf (zσ eWs A B S) env 1426 :=
  zσ_win (by rw [hB]; rfl) (by decide) (by decide) env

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

omit [Host] in
/-- The source's window in the slots' block (`zWin`). -/
theorem zWinA {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState} {A : Cut2} (hA3 : ZCut A)
    {g : Nat → BitVec 64} {d : MachineData} {d' : DataMem} (hx : XS T sc bk σ g d) (hz : zInv A.i g)
    (hm : LiveMapped σ d') : WinIn bk σ g A := by
  have hw : ∀ n u, ZW A.i n u → A.rs[26]? = some (u, n) → WinIn bk σ g A := fun n u hi hr u' n' hr' => by
    rw [hr] at hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
    obtain ⟨hlv, hbk, -, hlo, hhi⟩ := zWin hx hz hi hm
    exact ⟨_, hlv, hbk, hlo, hhi⟩
  rcases hA3 with rfl | rfl | rfl | rfl | rfl
  · exact winIn_none (by rw [zs_plain.rs]; decide)
  · exact hw 1160 1412 (.inl ⟨rfl, rfl, rfl⟩) rfl
  · exact hw 8 1412 (.inr (.inl ⟨rfl, rfl, rfl⟩)) rfl
  · exact winIn_none (by rw [j969_plain.rs]; decide)
  · exact hw 296 1429 (.inr (.inr ⟨rfl, rfl, rfl⟩)) rfl

omit [Host] in
/-- The target's window in the slots' block (`zWin`). -/
theorem zWinB {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState} {B : Cut2} (hB3 : ZTgt B)
    {g : Nat → BitVec 64} {d : MachineData} {d' : DataMem} (hx : XS T sc bk σ g d) (hz : zInv B.i g)
    (hm : LiveMapped σ d') : WinIn bk σ g B := by
  have hw : ∀ n u, ZW B.i n u → B.rs[26]? = some (u, n) → WinIn bk σ g B := fun n u hi hr u' n' hr' => by
    rw [hr] at hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
    obtain ⟨hlv, hbk, -, hlo, hhi⟩ := zWin hx hz hi hm
    exact ⟨_, hlv, hbk, hlo, hhi⟩
  rcases hB3 with rfl | rfl | rfl | rfl | rfl
  · exact winIn_none (by rw [zj_plain.rs]; decide)
  · exact hw 1160 1412 (.inl ⟨rfl, rfl, rfl⟩) rfl
  · exact hw 8 1412 (.inr (.inl ⟨rfl, rfl, rfl⟩)) rfl
  · exact hw 296 1429 (.inr (.inr ⟨rfl, rfl, rfl⟩)) rfl
  · exact winIn_none (by rw [c975_plain.rs]; decide)

/-- **An edge of the tags' or the reduction's walks** (`zEdge`): `RL.z_edge` with the windows in the
slots' block (`zWinA`, `zWinB`), `B`'s alias at its window, `XS` carried and the facts at `B` given
(`hz`, from `ZS` and the count's bytes below `2 ^ 63`). -/
theorem zE_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hA3 : ZCut A) (hB3 : ZTgt B) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PE rt σ0 m0 T pool wp cell dtpoff sc a A.i) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (he : zEdge eWs eKeep hsOf A B Sy = true)
    (hz : ZS g → 384 * (g 1403).toNat < 2 ^ 63 → zInv A.i g →
      zInv B.i (gOf (zσ eWs A B Sy) (A.envAt k g st.data))) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (PE rt σ0 m0 T pool wp cell dtpoff sc a B.i)
      (gOf (zσ eWs A B Sy) (A.envAt k g st.data)) st' := by
  obtain ⟨-, -, hrl, hek, -, -, -⟩ := zEdge_parts he
  have hAi := zc_i hA3
  have hBi := zt_i hB3
  have hrlg : ∀ j, rlKeep j = true → gOf (zσ eWs A B Sy) (A.envAt k g st.data) j = g j := fun j hj => gOf_keep (hrl j hj)
  have hekg : ∀ j, eKeep j = true → gOf (zσ eWs A B Sy) (A.envAt k g st.data) j = g j := fun j hj => gOf_keep (hek j hj)
  have hxA : ∀ {σr : RtState} {d : MachineData}, xeAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i σr g d →
      XS T sc (Blk σ0 m0 T pool wp cell sc a) σr g d ∧ zInv A.i g := fun h => by
    rwa [xeAt_S hAi.1 hAi.2] at h
  have hxs' : ∀ {σr : RtState} {d : MachineData}, XS T sc (Blk σ0 m0 T pool wp cell sc a) σr g d →
      XS T sc (Blk σ0 m0 T pool wp cell sc a) σr (gOf (zσ eWs A B Sy) (A.envAt k g st.data)) d := fun h =>
    xs_carry hrlg (fun j hj => hekg j (eKeep_gl hj)) (fun j hj => hekg j (eKeep_sl hj)) (fun _ _ _ _ => rfl)
      (fun _ h => h) h
  have hzB : ∀ {σr : RtState} {d : MachineData} {d' : DataMem}, LiveMapped σr d' →
      XS T sc (Blk σ0 m0 T pool wp cell sc a) σr g d → zInv A.i g →
      zInv B.i (gOf (zσ eWs A B Sy) (A.envAt k g st.data)) := fun hm' hx hzA => by
    have hzs : ZS g := by obtain ⟨-, -, -, h, -⟩ := hx; exact h
    exact hz hzs (xs_bound hx hm') hzA
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA.p.2.rt
  obtain ⟨hxs1, hzA1⟩ := hxA hx1
  have hzB1 := hzB hrt1.2.1.1.2.2 hxs1 hzA1
  have hBrs : B.rs.length ≤ 26 ∨ ∃ u n, B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(u, n)] ∧ 0 < n ∧
      26 ∈ B.born := by
    rcases hB3 with rfl | rfl | rfl | rfl | rfl
    · exact .inl (by rw [zj_plain.rs]; decide)
    · exact .inr ⟨1412, 1160, z4_rs, by decide, by decide⟩
    · exact .inr ⟨1412, 8, z1_rs, by decide, by decide⟩
    · exact .inr ⟨1429, 296, rd_rs, by decide, by decide⟩
    · exact .inl (by rw [c975_plain.rs]; decide)
  have hBal : ∃ al, B.aliases = (.ptr 8 (-8), 9, 0) :: psA ++ al := by
    rcases hB3 with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[], by rw [zj_plain.al, List.append_nil]⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨[], by rw [c975_plain.al, List.append_nil]⟩
  refine z_edge hpre hS (zc_std hA3) (zc_rs hA3) (zc_born hA3) (fun r hr => zc_hs hA3 hr) (zt_std hB3)
    (zt_rs hB3) hBrs hBal (zt_bounds hB3) hA hm hpc he
    (fun σr hrt hx => zWinA hA3 (hxA hx).1 (hxA hx).2 hrt.2.1.1.2.2)
    (fun σr hrt hx => zWinB hB3 (hxs' (hxA hx).1) (hzB hrt.2.1.1.2.2 (hxA hx).1 (hxA hx).2) hrt.2.1.1.2.2) ?_
    (fun σr _ hx hc => ?_)
  · /- `B`'s aliases past the `ProverState`'s -/
    rcases hB3 with rfl | rfl | rfl | rfl | rfl
    · intro q hq; rw [zj_plain.al] at hq; simp [psA] at hq
    · intro q hq; rw [show z4.aliases.drop 2 = [] from rfl] at hq; cases hq
    · intro q hq
      rw [show z1.aliases.drop 2 = [(.bin .add .W64 (v 1413) (v 1414), own 1, 0)] from rfl,
        List.mem_singleton] at hq
      subst hq
      obtain ⟨-, -, -, -, -, -, h6⟩ := zInv_z1.mp hzB1
      have e : (z1.envAt k (gOf (zσ eWs A z1 Sy) (A.envAt k g st.data)) st'.data).regions[26]? =
          some (gOf (zσ eWs A z1 Sy) (A.envAt k g st.data) 1412, 8) := by
        show (z1.regions _)[26]? = _
        rw [Cut.regions_get, z1_rs]; rfl
      simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, v, BitVec.ofInt_ofNat,
        BitVec.add_zero, BinOp.apply, low_W64, ext_W64]
      exact h6.symm
    · intro q hq
      rw [show rd.aliases.drop 2 = [(.bin .add .W64 (v 1407) (v 1426), own 1, 0)] from rfl,
        List.mem_singleton] at hq
      subst hq
      obtain ⟨-, -, -, h4⟩ := zInv_rd.mp hzB1
      have e : (rd.envAt k (gOf (zσ eWs A rd Sy) (A.envAt k g st.data)) st'.data).regions[26]? =
          some (gOf (zσ eWs A rd Sy) (A.envAt k g st.data) 1429, 296) := by
        show (rd.regions _)[26]? = _
        rw [Cut.regions_get, rd_rs]; rfl
      simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, v, BitVec.ofInt_ofNat,
        BitVec.add_zero, BinOp.apply, low_W64, ext_W64]
      exact h4.symm
    · intro q hq; rw [c975_plain.al] at hq; simp [psA] at hq
  · /- part e's facts at `B` -/
    rw [xeAt_S hBi.1 hBi.2]
    exact ⟨xs_carry hrlg (fun j hj => hekg j (eKeep_gl hj)) (fun j hj => hekg j (eKeep_sl hj))
      (CellsKept.of_pool hc) (fun _ h => h) (hxA hx).1, hzB1⟩

end

end

end ProverAsm.Bus.X64.Products.RL.E
