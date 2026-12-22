module

public import ProverX64V3Clmul.Hash.StepScan

/-!
# The links' `reserve_rehash`, x86v3clmul: the resize's probe

- `step61`: at a full bucket left in the group (`.LBB275_7`), its entry's hash and the probe's first
  group (73).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteFoldClosure02 (code)

public section

variable [Kraken.Labels] {c : Ctx}

/-- A bucket's key's region from its alias `ctrl - 32 i = base + 32`. -/
theorem base_of_key {b ctrl : BitVec 64} {n : Nat} (h : ctrl - BitVec.ofNat 64 (32 * n) = b + BitVec.ofInt 64 32) :
    b = ctrl - BitVec.ofNat 64 (32 * (n + 1)) := by
  rw [show 32 * (n + 1) = 32 * n + 32 by omega, BitVec.ofNat_add,
    show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl] at *
  generalize BitVec.ofNat 64 (32 * n) = y at *
  bv_omega

/-- **The scan's bucket** at a cut with ghosts 27, 28 (R8, EBP): the lowest bit left, a full
bucket of the old table. -/
theorem scan_bucket (he : Entry c) {g : Nat → BitVec 64} {lo : Nat} (hsc : Scan c g lo)
    (hnz : gn g 28 % 2 ^ 16 ≠ 0) :
    c.t.Full (nxOf g) ∧ nxOf g ≤ c.t.mask ∧ ((g 28).setWidth 32).ctz.toNat < 16 ∧
      ∀ q < ((g 28).setWidth 32).ctz.toNat, (gn g 28).testBit q = false := by
  obtain ⟨hb1, hb0, hb16⟩ := ctz16 hnz
  have hbit := hsc.bits _ hb16
  unfold gn at hbit
  rw [hb1] at hbit
  simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hbit
  exact ⟨hbit.2, full_le_mask he.rep.shape hsc.r8al hsc.r8le hb16 hbit.2, hb16, hb0⟩

/-- The new table's group at `pos` (region 5 there): its mask's bits. -/
theorem newGroup_bits {g : Nat → BitVec 64} {d : MachineData} {nx : Nat} (hcp : Cp c g d nx)
    {env : Env} (hmem : env.mem0 = d.dmem) {pos : Nat} (hpos : pos ≤ Hash.mk g)
    (hb : env.base 5 = g 24 + BitVec.ofNat 64 pos) (q : Nat) :
    ((msk 5).eval env).toNat.testBit q =
      (decide (q < 16) && decide (0x80 ≤ ((cur c.t (Hash.mk g) nx).ctrl (pos + q)).toNat)) := by
  have h := hcp.tab.1
  rw [cur_mask, ← hmem] at h
  exact msk_ctrl hb h (by omega) q

/-- A ghost `x` as the number `gn`: `g j = ofNat (gn g j)`. -/
theorem eq_ofNat_gn (g : Nat → BitVec 64) (j : Nat) : g j = BitVec.ofNat 64 (gn g j) :=
  (ofNat_gn g j).symm

/-- **A group with a special byte**: the probe's facts at it (`P77`'s). -/
theorem at77 {g' : Nat → BitVec 64} {d' : MachineData} {lo : Nat}
    (hcp : Cp c g' d' (gn g' 39)) (hsc : Scan c g' lo) (hnz : gn g' 28 % 2 ^ 16 ≠ 0)
    (hl : 0 < gn g' 29) (hpr : Pr c g') {pos : Nat} (hpos : pos ≤ Hash.mk g') (h34 : gn g' 34 = pos)
    (hM : (gn g' 37) < 2 ^ 16)
    (hbits : ∀ q, (gn g' 37).testBit q = (decide (q < 16) && decide (0x80 ≤ ((curT c g').ctrl (pos + q)).toNat)))
    (hM0 : gn g' 37 ≠ 0)
    (htg : ∀ j, (curT c g').firstSpecial pos = some j → target c g' = some ((pos + j) &&& Hash.mk g')) :
    P77 c g' d' := by
  have hfs := fs_some (t := curT c g') (M := g' 37) hbits (by unfold gn at hM hM0; omega)
  refine ⟨hcp, ⟨lo, hsc⟩, hnz, hl, hpr, by rw [h34]; exact hpos, hM, ?_, fun q hq => ?_⟩
  · rw [htg _ hfs, h34]
  · rw [h34, hbits]; simp [hq]

end

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **A full bucket left in the group** (`.LBB275_7`, 61). -/
theorem step61 (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 4) c61 (P61 c) g st) : Goal k c 4 g st := by
  have hP := hA.p
  obtain ⟨lo, hsc⟩ := hP.scan
  obtain ⟨hfull, hnxle, hb16, -⟩ := scan_bucket he hsc hP.nz
  have hm0 : c.t.mask ≠ 0 := mask_ne_of_left he hsc.r11 hP.left
  have hold := hP.cp.newt.old hm0
  have hnw := ctrl_noWrap he hA.kept hm0
  -- the bucket's index and its key's region
  have hx : (BinOp.apply .add .W64 (g 27) (UnOp.apply .ctz .W32 (g 28))).toNat = nxOf g := by
    have hctz : (UnOp.apply .ctz .W32 (g 28)).toNat = ((g 28).setWidth 32).ctz.toNat := by
      show (((g 28).setWidth 32).ctz.setWidth 64).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [toNat_add_of (by rw [hctz]; unfold nxOf gn at hnxle; omega), hctz]
  have hb5 : (c61.envAt k g st.data).base 5 = c.ctrl - BitVec.ofNat 64 (32 * (nxOf g + 1)) := by
    have hal : keyAddr.eval (c61.envAt k g st.data) = (c61.envAt k g st.data).base 5 + BitVec.ofInt 64 32 :=
      hA.m.aliases keyAddr 5 32 rfl
    refine base_of_key (Eq.trans ?_ hal)
    show _ = g 21 - BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 27) (UnOp.apply .ctz .W32 (g 28)))
      (BitVec.ofNat 64 5)
    rw [shl5 hx, hP.cp.base.g21]
  have hkey := hold.2 _ hnxle hfull
  have hhash : gOf σ61_0 (c61.envAt k g st.data) 36 = BitVec.ofNat 64 (foldHash32 (c.t.key (nxOf g))) :=
    eval_hash_key (r := 5) (by rw [hb5]; exact hkey)
  refine At2.walk hp hA w61 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf w61_mem0
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hkeep : ∀ j, j ∉ [39, 36, 34, 31] → gOf σ61_0 (c61.envAt k g st.data) j = g j :=
    fun j hj => gOf_keys rfl hj
  have hkn : ∀ j, j ∉ [39, 36, 34, 31] → gn (gOf σ61_0 (c61.envAt k g st.data)) j = gn g j :=
    fun j hj => by unfold gn; rw [hkeep j hj]
  have n39 : gn (gOf σ61_0 (c61.envAt k g st.data)) 39 = nxOf g := hx
  have hnx' : nxOf (gOf σ61_0 (c61.envAt k g st.data)) = nxOf g := by
    unfold nxOf; rw [hkn 27 (by decide), hkeep 28 (by decide)]
  have n36 : gn (gOf σ61_0 (c61.envAt k g st.data)) 36 = foldHash32 (c.t.key (nxOf g)) := by
    unfold gn; rw [hhash, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldHash32_lt _)]
  have hmk : Hash.mk (gOf σ61_0 (c61.envAt k g st.data)) = Hash.mk g := hkn 25 (by decide)
  have n34 : gn (gOf σ61_0 (c61.envAt k g st.data)) 34 = foldHash32 (c.t.key (nxOf g)) &&& Hash.mk g := by
    show (BinOp.apply .and .W64 (g 25) (gOf σ61_0 (c61.envAt k g st.data) 36)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, hhash, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (foldHash32_lt _), Nat.land_comm]
  have hP' : P73 c (gOf σ61_0 (c61.envAt k g st.data)) st'.data := by
    refine ⟨?_, ⟨lo, hsc.keep fun j hj => hkeep j (by simp at hj ⊢; omega)⟩,
      by rw [hkn 28 (by decide)]; exact hP.nz, by rw [hkn 29 (by decide)]; exact hP.left,
      ⟨by rw [n39, hnx'], by rw [n39]; exact hfull, by rw [n39]; exact hnxle, by rw [n36, n39]⟩,
      by rw [n34, n36, hmk]⟩
    rw [n39]
    exact hP.cp.keep (fun j hj => hkeep j (by simp at hj ⊢; omega)) hdm hm.df
  have h31 : gOf σ61_0 (c61.envAt k g st.data) 31 =
      g 24 + BitVec.ofNat 64 (foldHash32 (c.t.key (nxOf g)) &&& Hash.mk g) := by
    rw [← n34]; simp [gn]; rfl
  obtain ⟨σr, hrt⟩ := hP.cp.newt.rt
  refine .done _ (.inr ⟨5, _, At2.edge (A := c61) (B := c73) rfl rfl rfl hA hm hpc ok61_0
    (fun q hq => by cases hq) (fun a ha => ?_) (winB_of rfl fun q hq => ?_) (app1 rfl)
    (fun q hq => ?_) (fun q hq => by cases hq) hP', ?_⟩)
  · show InRange (nblk _).1 (nblk _).2 a
    rw [nblk_keep (hkeep 24 (by decide)) (hkeep 25 (by decide))]
    exact ha
  · simp only [List.mem_singleton] at hq
    subst hq
    rw [h31]
    exact Win.ctrl (ctrl := g 24) (mask := Hash.mk g) (win_newBlk he (hrt.same hdm)) (o := foldHash32 (c.t.key (nxOf g)) &&& Hash.mk g) (n := 16) (by decide) (by have := Nat.and_le_right (n := foldHash32 (c.t.key (nxOf g))) (m := Hash.mk g); omega)
  · simp only [c73, List.mem_singleton] at hq
    subst hq
    exact alias_zero rfl
  · show gn (gOf σ61_0 (c61.envAt k g st.data)) 29 * 2 ^ 70 + 2 ^ 65 < gn g 29 * 2 ^ 70 + 2 ^ 65 + 1
    rw [hkn 29 (by decide)]
    omega

/-- **The probe's first group** (73). -/
theorem step73 (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 5) c73 (P73 c) g st) : Goal k c 5 g st := by
  have hP := hA.p
  obtain ⟨lo, hsc⟩ := hP.scan
  have hpos : gn g 34 ≤ Hash.mk g := by rw [hP.pos]; exact Nat.and_le_right
  have hb5 : (c73.envAt k g st.data).base 5 = g 24 + BitVec.ofNat 64 (gn g 34) := by
    have := hA.m.aliases (.bin .add .W64 (v 24) (v 34)) 5 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this, ofNat_gn]; rfl
  have hbits := newGroup_bits hP.cp (env := c73.envAt k g st.data) rfl hpos hb5
  have hML := msk_lt (env := c73.envAt k g st.data) 5
  have hm0 : c.t.mask ≠ 0 := mask_ne_of_left he hsc.r11 hP.left
  obtain ⟨σr, hrt⟩ := hP.cp.newt.rt
  have hmk : Hash.mk g < 2 ^ 64 := (g 25).isLt
  have hnb := (blkOf_toNat (win_newBlk he hrt).noWrap).2.2
  refine At2.walk hp hA w73 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no special byte: the next group, stride 16
    have h0 : ((msk 5).eval (c73.envAt k g st.data)).toNat = 0 := by
      have := (eval_test32 (env := c73.envAt k g st.data) 5).symm.trans hc.1
      simpa using this
    have hfs := fs_none (t := curT c g) hbits h0
    have hs := leaf_frame rfl hA hm (writes_of_ok ok73_0) (by simp)
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hkeep : ∀ j, j ∉ [35, 31] → gOf σ73_0 (c73.envAt k g st.data) j = g j :=
      fun j hj => gOf_keys rfl hj
    have hkn : ∀ j, j ∉ [35, 31] → gn (gOf σ73_0 (c73.envAt k g st.data)) j = gn g j :=
      fun j hj => by unfold gn; rw [hkeep j hj]
    have n35 : gn (gOf σ73_0 (c73.envAt k g st.data)) 35 = 16 := rfl
    obtain ⟨hcT, htg⟩ := target_keep (c := c) (g := g) (g' := gOf σ73_0 (c73.envAt k g st.data))
      fun j hj => hkeep j (by simp at hj ⊢; omega)
    have hmk' : Hash.mk (gOf σ73_0 (c73.envAt k g st.data)) = Hash.mk g := hkn 25 (by decide)
    have hP' : P103 c (gOf σ73_0 (c73.envAt k g st.data)) st'.data := by
      refine ⟨?_, ⟨lo, hsc.keep fun j hj => hkeep j (by simp at hj ⊢; omega)⟩,
        by rw [hkn 28 (by decide)]; exact hP.nz, by rw [hkn 29 (by decide)]; exact hP.left,
        hP.pr.keep fun j hj => hkeep j (by simp at hj ⊢; omega), by rw [hkn 34 (by decide), hmk']; exact hpos,
        by simp [n35], by simp [n35], ⟨Hash.mk g, by simp [n35, hmk'], ?_⟩⟩
      · rw [hkn 39 (by decide)]
        exact hP.cp.frame he (fun j hj => hkeep j (by simp at hj ⊢; omega)) hs hk hA.kept hm.df
      · have ht : target c g = (curT c g).slotFrom (Hash.mk g) ((gn g 34 + 16) &&& Hash.mk g) 16 := by
          unfold target
          rw [← hP.pos]
          simp only [RawTable.slotFrom, hfs, Nat.add_zero, Nat.zero_add]
          rw [curT, cur_mask]
        rw [hcT, htg, hkn 34 (by decide), n35, hmk', ht]
    have hdt : (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 34)) (g 25)).toNat =
        (gn g 34 + 16) &&& Hash.mk g := by
      rw [toNat_and, toNat_lit_add (by unfold Hash.mk gn at hnb hpos; omega)]
      unfold Hash.mk gn; rw [Nat.add_comm]
    have h31 : gOf σ73_0 (c73.envAt k g st.data) 31 =
        g 24 + BitVec.ofNat 64 ((gn g 34 + 16) &&& Hash.mk g) := by
      rw [← hdt, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    have hWn := win_newBlk he (hrt.keep hs hk fun a ha => by
      obtain ⟨i, hi, rfl⟩ := inRange_off ha
      exact he.safe_frame hrt.own hi)
    refine .done _ (.inr ⟨6, _, At2.edge (A := c73) (B := c103) rfl rfl rfl hA hm hpc ok73_0
      (fun q hq h5 => by simp only [List.mem_singleton] at hq; subst hq; simp at h5) (fun a ha => ?_)
      (winB_of rfl fun q hq => ?_) (app1 rfl)
      (fun q hq => ?_) (fun q hq => by cases hq) hP', ?_⟩)
    · show InRange (nblk _).1 (nblk _).2 a
      rw [nblk_keep (hkeep 24 (by decide)) (hkeep 25 (by decide))]
      exact ha
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [h31]
      exact Win.ctrl (ctrl := g 24) (mask := Hash.mk g) hWn (o := (gn g 34 + 16) &&& Hash.mk g)
        (n := 16) (by decide) (by have := Nat.and_le_right (n := gn g 34 + 16) (m := Hash.mk g); omega)
    · simp only [c103, List.mem_singleton] at hq
      subst hq
      exact alias_zero rfl
    · show gn (gOf σ73_0 (c73.envAt k g st.data)) 29 * 2 ^ 70 + 3 +
        (2 ^ 64 - gn (gOf σ73_0 (c73.envAt k g st.data)) 35) < gn g 29 * 2 ^ 70 + 2 ^ 65
      rw [hkn 29 (by decide), n35]
      generalize gn g 29 * 2 ^ 70 = X
      rw [show (2 : Nat) ^ 65 = 2 ^ 64 + 2 ^ 64 by rw [Nat.pow_succ]; omega]
      have : 16 ≤ 2 ^ 64 := by decide
      generalize (2 : Nat) ^ 64 = Z at *
      omega
  · -- a special byte: its lowest
    have hne : ((msk 5).eval (c73.envAt k g st.data)).toNat ≠ 0 := by
      have := (eval_test32 (env := c73.envAt k g st.data) 5).symm.trans hc.1
      simpa using this
    have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf w73_mem1
    have hkeep : ∀ j, j ∉ [37, 31, 24] → gOf σ73_1 (c73.envAt k g st.data) j = g j :=
      fun j hj => gOf_keys rfl hj
    have hkn : ∀ j, j ∉ [37, 31, 24] → gn (gOf σ73_1 (c73.envAt k g st.data)) j = gn g j :=
      fun j hj => by unfold gn; rw [hkeep j hj]
    have g24 : gOf σ73_1 (c73.envAt k g st.data) 24 = g 24 := rfl
    have hkeep' : ∀ j, j ∉ [37, 31] → gOf σ73_1 (c73.envAt k g st.data) j = g j := fun j hj => by
      by_cases h : j = 24
      · subst h; exact g24
      · exact hkeep j (by simp at hj ⊢; omega)
    have hkn' : ∀ j, j ∉ [37, 31] → gn (gOf σ73_1 (c73.envAt k g st.data)) j = gn g j :=
      fun j hj => by unfold gn; rw [hkeep' j hj]
    obtain ⟨hcT, htg⟩ := target_keep (c := c) (g := g) (g' := gOf σ73_1 (c73.envAt k g st.data))
      fun j hj => hkeep j (by simp at hj ⊢; omega)
    have hmk' : Hash.mk (gOf σ73_1 (c73.envAt k g st.data)) = Hash.mk g := hkn 25 (by decide)
    have n37 : gn (gOf σ73_1 (c73.envAt k g st.data)) 37 = ((msk 5).eval (c73.envAt k g st.data)).toNat := rfl
    have hP' : P77 c (gOf σ73_1 (c73.envAt k g st.data)) st'.data := by
      refine at77 (lo := lo) ?_ (hsc.keep fun j hj => hkeep' j (by simp at hj ⊢; omega))
        (by rw [hkn 28 (by decide)]; exact hP.nz) (by rw [hkn 29 (by decide)]; exact hP.left)
        (hP.pr.keep fun j hj => hkeep' j (by simp at hj ⊢; omega)) (pos := gn g 34)
        (by rw [hmk']; exact hpos) (hkn 34 (by decide)) (by rw [n37]; exact hML)
        (fun q => by rw [n37, hbits, hcT]) (by rw [n37]; exact hne) fun j hj => ?_
      · rw [hkn' 39 (by decide)]
        exact hP.cp.keep (fun j hj => hkeep' j (by simp at hj ⊢; omega)) hdm hm.df
      · rw [htg, hmk']
        rw [hcT] at hj
        unfold target
        rw [← hP.pos]
        simp only [RawTable.slotFrom, hj, curT, cur_mask]
    have hdt : (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 34)
        (UnOp.apply .ctz .W32 ((msk 5).eval (c73.envAt k g st.data)))) (g 25)).toNat =
        (gn g 34 + (((msk 5).eval (c73.envAt k g st.data)).setWidth 32).ctz.toNat) &&& Hash.mk g := by
      have hctz : (UnOp.apply .ctz .W32 ((msk 5).eval (c73.envAt k g st.data))).toNat =
          (((msk 5).eval (c73.envAt k g st.data)).setWidth 32).ctz.toNat := by
        show ((((msk 5).eval _).setWidth 32).ctz.setWidth 64).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hc16 := (ctz16 (x := (msk 5).eval (c73.envAt k g st.data)) (by omega)).2.2
      rw [toNat_and]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [toNat_add_of (by rw [hctz]; unfold Hash.mk gn at hnb hpos; omega), hctz]
    have h31 : gOf σ73_1 (c73.envAt k g st.data) 31 = g 24 + BitVec.ofNat 64
        ((gn g 34 + (((msk 5).eval (c73.envAt k g st.data)).setWidth 32).ctz.toNat) &&& Hash.mk g) := by
      rw [← hdt, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    have hWn := win_newBlk he (hrt.same hdm)
    refine .done _ (.inr ⟨7, _, At2.edge (A := c73) (B := c77) rfl rfl rfl hA hm hpc ok73_1
      (fun q hq => by cases hq) (fun a ha => ?_) (winB_of rfl fun q hq => ?_) (app_ro rfl (by decide))
      (fun q hq => ?_) (fun q hq => ?_) hP', ?_⟩)
    · show InRange (nblk _).1 (nblk _).2 a
      rw [nblk_keep g24 (hkeep 25 (by decide))]
      exact ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [h31]
        exact Win.ctrl (ctrl := g 24) (mask := Hash.mk g) hWn (n := 1) (by decide)
          (by have := Nat.and_le_right (n := gn g 34 + (((msk 5).eval (c73.envAt k g st.data)).setWidth 32).ctz.toNat) (m := Hash.mk g); omega)
      · show Win c st'.data (gOf σ73_1 (c73.envAt k g st.data) 24) 16
        rw [g24]
        have := Win.ctrl (ctrl := g 24) (mask := Hash.mk g) hWn (o := 0) (n := 16) (by decide) (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · simp only [c77, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_zero rfl
      · exact alias_zero rfl
    · simp only [c77, alignFact, List.mem_singleton] at hq
      subst hq
      refine align16 ?_
      show (gOf σ73_1 (c73.envAt k g st.data) 24).toNat % 16 = 0
      rw [g24]; exact hP.cp.newt.al
    · show gn (gOf σ73_1 (c73.envAt k g st.data)) 29 * 2 ^ 70 + 2 < gn g 29 * 2 ^ 70 + 2 ^ 65
      rw [hkn 29 (by decide)]
      have : 2 < 2 ^ 65 := by decide
      generalize (2 : Nat) ^ 65 = Y at *
      omega

end

end ProverX64V3Clmul.Hash
