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

end

end ProverX64V3Clmul.Hash
