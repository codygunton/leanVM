module

public import ProverX64V3Clmul.Shim.Start.Insert.S149

/-!
# The hint map's `insert`: the slot's control byte written

`step153`: at the insert slot (`c153`), the value's header copied to the frame, the slot's control
byte set to `h2`; to the mirror's write (`c163`), its regions the mirror's byte and the slot's
bucket.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)

public section

variable [Host] {k : Nat} {c : Ctx}

/-! ## Numbers -/

/-- The table's buckets are fewer than `2 ^ 58`. -/
theorem Facts.M_lt58 (he : Facts c) : c.M + 1 < 2 ^ 58 := by
  obtain ⟨-, -, h⟩ := he.geo
  simp only [Ctx.blkN] at h
  omega

/-- `h2` of the hash, as the code truncates its top 7 bits to a byte. -/
theorem byte_h2' {env : Env} (h26 : env.vars 26 = BitVec.ofNat 64 (c.hs / 2 ^ 57)) :
    byteOf ((Sym.un .trunc .W8 (v 26)).eval env) 0 = h2 c.hs := by
  have hh := sipU32_lt c.k0 c.k1 c.key
  have h7 : c.hs / 2 ^ 57 < 2 ^ 7 := Nat.div_lt_of_lt_mul
    (Nat.lt_of_lt_of_le hh (by rw [← Nat.pow_add]))
  show byteOf (UnOp.apply .trunc .W8 (env.vars 26)) 0 = _
  apply UInt8.toNat.inj
  rw [byteOf_mod, UnOp.apply, toNat_ext, toNat_low, h26, h2, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    BitVec.toNat_ofNat]
  simp only [Width.bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h7 (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans h7 (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans h7 (by decide))]

/-- Whether the slot was `EMPTY`: its control byte's low bit. -/
theorem eval_r8m {env : Env} {b : UInt8} (h35 : env.vars 35 = BitVec.ofNat 64 b.toNat)
    (hb : b = ctrlEmpty ∨ b = ctrlDeleted) :
    (r8m.eval env).toNat = if b = ctrlEmpty then 1 else 0 := by
  show (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (env.vars 35)
    (BinOp.apply .and .W8 (env.vars 35) (BitVec.ofNat 64 1)))).toNat = _
  rw [h35]
  rcases hb with rfl | rfl <;> decide

/-! ## The step -/

/-- **The slot's control byte written**: to the mirror's write. -/
theorem step153 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c153 (P153 c) g st) : Goal k c 7 g st := by
  obtain ⟨hgb, hfis, h35⟩ := hA.p
  have hgb' := hgb
  obtain ⟨hdf, hso, h20, h21, h26, h31⟩ := hgb'
  set env := c153.envAt k g st.data with henv
  have hv : env.vars = g := rfl
  have hs : SameOutside c.m0.dmem env.mem0 (FrW c) := hso
  obtain ⟨hle, hnf, -⟩ := he.rep.findInsertSlot_spec hfis
  have hM := he.M_lt58
  have hb34 : g 34 = g 20 + g 25 := by
    rw [← envAt_base (k := k) (d := st.data) (A := c153) (r := 5) (x := 34) (n := 1) rfl]
    exact baseSlot hA rfl
  have hb5 : env.base 5 = c.ctrl + g 25 := by
    rw [envAt_base (A := c153) (r := 5) (x := 34) (n := 1) rfl, hb34, h20]
  have hb3 : env.base 3 = c.val := At2.base cutOk153 hA st.data (by decide)
  have hb0 : env.base 0 = c.fr := At2.base cutOk153 hA st.data (by decide)
  have hwinA : ∀ r b n, 5 ≤ r → (c153.regions g)[r]? = some (b, n) → InBlk c b n :=
    win_one rfl (by rw [hb34, h20]; exact he.win_slot hle)
  have hct : c.t.ctrl (g 25).toNat = ctrlEmpty ∨ c.t.ctrl (g 25).toNat = ctrlDeleted := by
    rcases he.rep.ctrlOk _ hle with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h hnf
  refine At2.walk hp hA w153_eq ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  set g' := gOf σ153 env with hg'
  have hk : ∀ j, σ153.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
  -- The mirror's position less 16, as the code computes it.
  set mp := ((g 25 + 18446744073709551600#64) &&& g 21) with hmp
  have e39 : g' 39 = mp := by
    rw [hg', gOf_given rfl]
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 18446744073709551600))
      (g 21) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hmpl : mp.toNat ≤ c.M := by
    rw [hmp, h21, he.and_mask]
    exact Nat.and_le_right
  have e40 : g' 40 = c.ctrl + mp + BitVec.ofNat 64 16 := by
    rw [hg', gOf_given rfl]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 20) (r9m.eval env)) (BitVec.ofNat 64 16) = _
    have : r9m.eval env = mp := by
      show BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 18446744073709551600))
        (g 21) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    rw [this, h20]
    simp only [BinOp.apply, low_W64, ext_W64]
  have e41 : g' 41 = bucketAt c.ctrl 32 (g 25).toNat := by
    rw [hg', gOf_given rfl]
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (g 20) (BinOp.apply .shl .W64 (g 25)
      (BitVec.ofNat 64 5))) (BitVec.ofNat 64 32) = _
    have := he.bucket_sym (g 25)
    have hand : g 25 &&& BitVec.ofNat 64 c.M = g 25 := by
      apply BitVec.eq_of_toNat_eq
      rw [he.and_mask]
      exact Nat.and_eq_left_of_le hle
    rw [hand, Nat.and_eq_left_of_le hle] at this
    rw [← this, h20]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (by decide)]
  have e36 : (g' 36).toNat = if c.t.ctrl (g 25).toNat = ctrlEmpty then 1 else 0 := by
    rw [hg', gOf_given rfl]
    exact eval_r8m h35 hct
  have hmir : InBlk c (c.ctrl + mp + BitVec.ofNat 64 16) 1 := by
    rw [BitVec.add_assoc, ← ofNat_toNat64 mp, ← BitVec.ofNat_add]
    exact he.win_ctrl (by decide) (by omega)
  have hbk := he.win_bucket hle
  -- The writes.
  have hw := edgeOk2_writes ok153
  have hso2 := hm.sameOutside_within hA.wf hw
  have hmem := w153_mem
  have hframe : ∀ t < 24, st'.data.dmem.get? (c.fr + BitVec.ofNat 64 (16 + t)) = valB c t := by
    intro t ht
    have hr0 : env.regions[0]? = some (c.fr, 96) := by
      show (c153.regions g)[0]? = _
      rw [base_regions cutOk153 hA.fixed (At2.g18 cutOk153 hA) (by decide)]; rfl
    rw [hm.mem 0 c.fr 96 hr0 (16 + t) (by omega)]
    have hf : findWrite 0 (16 + t) w153.S0.mem = some (.load 3 (8 * (t / 8)) 8, t % 8) := by
      rw [hmem]
      have : ∀ t < 24, findWrite 0 (16 + t) [⟨5, 0, 1, .un .trunc .W8 (v 26)⟩, ⟨0, 24, 8, .load 3 8 8⟩,
          ⟨0, 16, 8, .load 3 0 8⟩, ⟨0, 32, 8, .load 3 16 8⟩] = some (.load 3 (8 * (t / 8)) 8, t % 8) := by
        decide
      exact this t ht
    unfold memByte
    rw [hf]
    show some (byteOf (env.load 3 (8 * (t / 8)) 8) (t % 8)) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) le_rfl, hb3,
      show 8 * (t / 8) + t % 8 = t by omega, he.val_same hs ht]
    unfold valB
    have := he.valM t ht
    revert this
    cases c.m0.dmem.get? (c.val + BitVec.ofNat 64 t) <;> simp
  have hslot : st'.data.dmem.get? (c.ctrl + g 25) = some (h2 c.hs) := by
    have hr5 : env.regions[5]? = some (c.ctrl + g 25, 1) := by
      show (c153.regions g)[5]? = _
      rw [regions_some (show c153.rs[5]? = some (34, 1) from rfl), hb34, h20]
    have := hm.mem 5 _ 1 hr5 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [hmem]
    show some (byteOf ((Sym.un .trunc .W8 (v 26)).eval env) 0) = _
    rw [byte_h2' (by rw [hv]; exact h26)]
  refine .done _ (.inr ⟨8, g', ?_, by simp only [μ]; omega⟩)
  refine At2.edge' he cutOk153 cutOk163 rfl hA hm hpc ok153 rfl hg'.symm ?_ hwinA ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨le_rfl, by decide⟩
  · intro r b n hr hb
    rcases (by omega : r = 5 ∨ r = 6 ∨ 7 ≤ r) with rfl | rfl | h7
    · rw [regions_some (show c163.rs[5]? = some (40, 1) from rfl), e40] at hb
      cases hb; exact hmir
    · rw [regions_some (show c163.rs[6]? = some (41, 32) from rfl), e41] at hb
      cases hb; exact hbk
    · rw [regions_none (by simp [c163, base5]; omega)] at hb; cases hb
  · intro r r2 b n b2 n2 h1 h2 hne hb hb2 _
    have hr : ∀ r, 5 ≤ r → ∀ b n, (c163.regions g')[r]? = some (b, n) →
        (r = 5 ∧ b = c.ctrl + mp + BitVec.ofNat 64 16 ∧ n = 1) ∨
          (r = 6 ∧ b = bucketAt c.ctrl 32 (g 25).toNat ∧ n = 32) := by
      intro r hr b n hb
      rcases (by omega : r = 5 ∨ r = 6 ∨ 7 ≤ r) with rfl | rfl | h7
      · rw [regions_some (show c163.rs[5]? = some (40, 1) from rfl), e40] at hb
        cases hb; exact .inl ⟨rfl, rfl, rfl⟩
      · rw [regions_some (show c163.rs[6]? = some (41, 32) from rfl), e41] at hb
        cases hb; exact .inr ⟨rfl, rfl, rfl⟩
      · rw [regions_none (by simp [c163, base5]; omega)] at hb; cases hb
    obtain ⟨hg1, hg2, -⟩ := he.geo
    have hbt := he.bucket_toNat hle
    have hmt : (c.ctrl + mp + BitVec.ofNat 64 16).toNat = c.ctrl.toNat + mp.toNat + 16 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [Ctx.blkN] at hg2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold Apart
    rcases hr r h1 b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hr r2 h2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · rw [hmt, hbt]; omega
    · rw [hmt, hbt]; omega
    · exact absurd rfl hne
  · intro q hq
    simp only [c163, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    have hb5' : (c163.envAt k g' st'.data).base 5 = c.ctrl + mp + BitVec.ofNat 64 16 := by
      rw [envAt_base (A := c163) (r := 5) (x := 40) (n := 1) rfl, e40]
    have hb6' : (c163.envAt k g' st'.data).base 6 = bucketAt c.ctrl 32 (g 25).toNat := by
      rw [envAt_base (A := c163) (r := 6) (x := 41) (n := 32) rfl, e41]
    have hbk' : bucketAt c.ctrl 32 (g 25).toNat + BitVec.ofInt 64 32 =
        c.ctrl - (g 25 <<< 5) := by
      have := he.bucket_sym (g 25)
      have hand : g 25 &&& BitVec.ofNat 64 c.M = g 25 := by
        apply BitVec.eq_of_toNat_eq
        rw [he.and_mask]
        exact Nat.and_eq_left_of_le hle
      rw [hand, Nat.and_eq_left_of_le hle] at this
      rw [← this, show BitVec.ofInt 64 (32 : Int) = BitVec.ofNat 64 32 from rfl, BitVec.sub_add_cancel]
    rcases hq with rfl | rfl | rfl
    · show BinOp.apply .add .W64 (g' 20) (g' 39) = _ + BitVec.ofInt 64 (-16)
      rw [hb5', hk 20 rfl, h20, e39]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64
        from rfl, BitVec.add_zero]
    · show BinOp.apply .sub .W64 (g' 20) (BinOp.apply .shl .W64 (g' 25) (BitVec.ofNat 64 5)) = _
      rw [hb6', hbk', hk 20 rfl, hk 25 rfl, h20]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (by decide)]
    · show BinOp.apply .add .W64 (g' 20) (UnOp.apply .neg .W64
        (BinOp.apply .shl .W64 (g' 25) (BitVec.ofNat 64 5))) = _
      rw [hb6', hbk', hk 20 rfl, hk 25 rfl, h20]
      simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
      rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (by decide), BitVec.sub_eq_add_neg]
  · intro q hq
    simp only [c163, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 ((c163.envAt k g' st'.data).base 4 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (16 - 1))).toNat < 1
    have h18 : g' 18 = poolA := by rw [hk 18 rfl]; exact At2.g18 cutOk153 hA
    rw [envAt_base (A := c163) (r := 4) (x := 18) (n := 16) rfl, h18,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (16 - 1 : Nat) = 2 ^ 4 - 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2 ^ 4 - 1 < 2 ^ 64 by decide), Nat.and_two_pow_sub_one_eq_mod,
      he.pool.2]
    decide
  · refine ⟨⟨by rw [hm.df]; exact hdf, ?_, by rw [hk 20 rfl]; exact h20, by rw [hk 21 rfl]; exact h21,
      by rw [hk 26 rfl]; exact h26, fun q hq ↦ by rw [hk 31 rfl]; exact h31 q hq⟩,
      by rw [hk 25 rfl]; exact hfis, by rw [e36, hk 25 rfl], by rw [e39, hk 25 rfl, hk 21 rfl],
      by rw [hk 20 rfl, hk 25 rfl] at *; rw [h20] at *; exact hslot, hframe⟩
    · -- Memory: the entry's outside the frame and the slot's byte.
      refine fun a ha ↦ (hso2 a fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_).trans (hso a fun h ↦ ha (.inl h))
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
      rw [hk 25 rfl]
      rcases hq with rfl | rfl
      · have hb' : b = c.fr := by
          have := Env.base_eq hb
          rw [← this, hb0]
        rw [hb'] at h1 h2
        exact ha (.inl ((he.frW_iff a).2 ⟨by omega, by simp only at h2; omega⟩))
      · have hb' : b = c.ctrl + g 25 := by
          have := Env.base_eq hb
          rw [← this, hb5]
        rw [hb'] at h1 h2
        simp only at h1 h2
        exact ha (.inr (BitVec.eq_of_toNat_eq (by omega)))

end

end ProverX64V3Clmul.Shim.Start.Insert
