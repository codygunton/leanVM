module

public import ProverX64V3Clmul.Hash.Loop
public import ProverX64V3Clmul.Hash.StepFree

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the in-place preparation

`prepare_rehash_in_place`: each group's bytes `DELETED` where full, `EMPTY` elsewhere (`prep_byte`: the
code's `vpcmpgtb` against zero, or `0x80`), the steps from links' 161 (two groups) and 173 (the last);
then `memmove` of the first group to the trailing one (links' 178, `prepared`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-! ## The bytes -/

section
open ProverX64V3Clmul.Pool.Fixups
variable [Kraken.Labels] {env : Env}

/-- Byte `q < 16` of the group at `o` of region `r`. -/
theorem byteV_at {r o q : Nat} (hq : q < 16) :
    byteV env [.load r o 8, .load r (o + 8) 8] q =
      ((env.mem0.get? (env.base r + BitVec.ofNat 64 (o + q))).getD 0).toNat := by
  have hl : vlaneAt [.load r o 8, .load r (o + 8) 8] (q / 8) = .load r (o + 8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt]
  have hb := byteOf_load (env := env) (r := r) (off := o + 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show o + 8 * (q / 8) + q % 8 = o + q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- **`vpcmpgtb` of zero and a byte**: `0xff` where its top bit is set. -/
theorem eval_gt0 (ls : List Sym) (p : Nat) :
    (cmpgtByteSym [.lit 0, .lit 0] ls p).eval env =
      BitVec.ofNat 64 (if byteV env ls p < 128 then 0 else 255) := by
  have h0 : byteV env [.lit 0, .lit 0] p = 0 := by
    have hl : (vlaneAt [.lit 0, .lit 0] (p / 8)).eval env = 0#64 := by
      unfold vlaneAt
      rcases p / 8 with _ | _ | n <;> simp [Sym.eval]
    simp [byteV, hl]
  have hx := byteV_lt (env := env) ls p
  unfold cmpgtByteSym
  simp only [eval_mkIte, eval_mkCmp, eval_mkBin, ProverX64V3Clmul.Pool.Fixups.eval_laneByte, h0, Sym.eval]
  generalize byteV env ls p = x at hx ⊢
  exact (by decide +kernel : ∀ x < 256, (if CmpOp.apply .ult .W8
    (BinOp.apply .xor .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 128))
    (BinOp.apply .xor .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 128)) = true then BitVec.ofNat 64 255
      else BitVec.ofNat 64 0) = BitVec.ofNat 64 (if x < 128 then 0 else 255)) x hx

/-- **A prepared group's byte.** -/
theorem prep_byte {r o j t : Nat} (hj : j < 2) (ht : t < 8) :
    byteOf ((prepS r o j).eval env) t =
      prep ((env.mem0.get? (env.base r + BitVec.ofNat 64 (o + (8 * j + t)))).getD 0) := by
  have hv := byteV_at (env := env) (r := r) (o := o) (q := 8 * j + t) (by omega)
  generalize (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + (8 * j + t)))).getD 0 = b at hv ⊢
  have hbit : ∀ i < 8, ((prepS r o j).eval env).getLsbD (8 * t + i) = (decide (128 ≤ b.toNat) || decide (i = 7)) := by
    intro i hi
    unfold prepS assembleLane
    rw [eval_mkBin]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.getLsbD_or]
    congr 1
    · rw [eval_foldl_or, getLsbD_foldl_or]
      simp only [Sym.eval, BitVec.getLsbD_ofNat, Nat.zero_testBit, Bool.and_false, Bool.false_or]
      have hG : ∀ q ∈ List.range 8, ((mkBin .shl .W64 (cmpgtByteSym [.lit 0, .lit 0]
          [.load r o 8, .load r (o + 8) 8] (8 * j + q)) (.lit (8 * q))).eval env).getLsbD (8 * t + i) =
          (decide (q = t) && decide (128 ≤ b.toNat)) := by
        intro q hq
        have hq : q < 8 := List.mem_range.mp hq
        rw [eval_mkBin, eval_gt0]
        simp only [BinOp.apply, low_W64, ext_W64, Sym.eval]
        rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (by omega)]
        by_cases hqt : q = t
        · subst hqt
          rw [hv]
          by_cases hb : b.toNat < 128
          · simp [hb, show ¬128 ≤ b.toNat by omega]
          · rw [ite_eq_right hb, getLsbD_ff_shl (by omega)]
            simp [show 128 ≤ b.toNat by omega]; omega
        · split
          · simp [hqt]
          · rw [getLsbD_ff_shl (by omega)]
            simp [hqt]; omega
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨q, hq, h⟩
        rw [hG q hq] at h
        simpa using (Bool.and_eq_true_iff.mp h).2
      · intro h
        exact ⟨t, List.mem_range.mpr ht, by rw [hG t (List.mem_range.mpr ht)]; simpa using h⟩
    · exact (by decide : ∀ t < 8, ∀ i < 8, (BitVec.ofNat 64 poolWord).getLsbD (8 * t + i) = decide (i = 7)) t ht i hi
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [byteOf, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · have := hbit i hi
    unfold BitVec.getLsbD at this
    rw [Nat.add_comm i, this]
    simp only [hi, decide_true, Bool.true_and, prep]
    by_cases hb : b.toNat < 128
    · simp only [hb, ↓reduceIte, show ¬128 ≤ b.toNat by omega, decide_false, Bool.false_or]
      exact (by decide : ∀ i < 8, decide (i = 7) = ctrlDeleted.toNat.testBit i) i hi
    · simp only [hb, ↓reduceIte, show 128 ≤ b.toNat by omega, decide_true, Bool.true_or]
      exact (by decide : ∀ i < 8, true = ctrlEmpty.toNat.testBit i) i hi
  · simp only [hi, decide_false, Bool.false_and]
    refine (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) ?_)).symm
    exact Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)

end

/-! ## The table -/

section
variable {C : Copy} {c : Ctx C}

theorem grps_le (c : Ctx C) : 16 * grps c ≤ c.t.mask + 16 := by unfold grps; omega

/-- **The bytes after `memmove`** are the prepared table's. -/
theorem prepared [Kraken.Labels] (he : Entry c) {x : Nat} (hx : x < c.t.mask + 17) :
    c.t.prepare.ctrl x = if c.t.mask + 1 < 16 then (if x < 16 then prep (c.t.ctrl x) else prep (c.t.ctrl (x - 16)))
      else (if x < c.t.mask + 1 then prep (c.t.ctrl x) else prep (c.t.ctrl (x - (c.t.mask + 1)))) := by
  have hf : ∀ j, (if c.t.Full j then ctrlDeleted else ctrlEmpty) = prep (c.t.ctrl j) := fun j => rfl
  have hs := he.rep.shape
  unfold RawTable.prepare RawTable.withCtrl
  simp only [hf]
  by_cases h16 : c.t.mask + 1 < 16
  · simp only [h16, ↓reduceIte]
    by_cases h1 : x ≤ c.t.mask
    · simp only [h1, ↓reduceIte, show x < 16 by omega]
    · simp only [h1, ↓reduceIte, show x < c.t.mask + 1 + 16 by omega]
      unfold RawTable.trailOf
      simp only [show ¬16 ≤ c.t.mask + 1 by omega, ↓reduceIte]
      by_cases h2 : x < 16
      · simp only [h2, ↓reduceIte, show c.t.mask + 1 + (x - (c.t.mask + 1)) < 16 by omega]
        have hm := hs.mirror (x - (c.t.mask + 1)) (by omega)
        rw [show c.t.mask + 1 + (x - (c.t.mask + 1)) = x by omega] at hm
        unfold RawTable.trail at hm
        simp only [show ¬16 ≤ c.t.mask + 1 by omega, ↓reduceIte, show c.t.mask + 1 + (x - (c.t.mask + 1)) < 16 by omega]
          at hm
        rw [hm]
        decide
      · simp only [h2, ↓reduceIte, show ¬c.t.mask + 1 + (x - (c.t.mask + 1)) < 16 by omega]
        rw [show c.t.mask + 1 + (x - (c.t.mask + 1)) - 16 = x - 16 by omega]
  · simp only [h16, ↓reduceIte]
    by_cases h1 : x ≤ c.t.mask
    · simp only [h1, ↓reduceIte, show x < c.t.mask + 1 by omega]
    · simp only [h1, ↓reduceIte, show x < c.t.mask + 1 + 16 by omega, show ¬x < c.t.mask + 1 by omega]
      unfold RawTable.trailOf
      simp only [show 16 ≤ c.t.mask + 1 by omega, ↓reduceIte]

/-- The prepared table's live buckets are the table's full ones. -/
theorem prepare_live {i : Nat} (hi : i ≤ c.t.mask) (h : c.t.prepare.Live i) : c.t.Full i := by
  unfold RawTable.Live RawTable.Full at h
  rw [prepare_ctrl hi] at h
  by_cases hf : c.t.Full i
  · exact hf
  · simp only [hf, ↓reduceIte] at h
    rcases h with h | h
    · exact absurd h empty_not_full
    · exact absurd h (by decide)

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **`n` bytes prepared at `o`** by a leaf from cut `A`. -/
theorem prep_leaf (he : Entry c) {A : Cut2} {S : SState} {n o : Nat} (hm : Match (A.envAt k g st.data) S st'.data)
    (hr : (A.envAt k g st.data).regions[5]? = some (g 31, n)) (h31 : g 31 = c.ctrl + BitVec.ofNat 64 o)
    (hok : prepOk S n = true) (hk : Kept c.m0.dmem st.data.dmem) {x1 x2 x3 cp : BitVec 64}
    (hI : Ip c x1 x2 x3 cp st.data) (hP : Prep c st.data o) (ho : o + n ≤ c.t.mask + 16)
    (hWr : Wr c (InRegions [(g 31, n)]) st.data st'.data) :
    Ip c x1 x2 x3 cp st'.data ∧ Prep c st'.data (o + n) := by
  have h3 := hI.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hN := old_blkN he h0
  have hW := win_oldBlk he hk h0
  have hjs : ∀ j ∈ List.range' o n, j < c.t.mask + 17 := fun j hj => by
    rw [List.mem_range'_1] at hj; omega
  have hWr' : Wr c (WB C.esz c.ctrl (List.range' o n) []) st.data st'.data := hWr.mono fun a ⟨r, hr, hin⟩ => by
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact .inl ⟨o + i, by rw [List.mem_range'_1]; simp only at hi; omega, by simp only; rw [h31, addr_add]⟩
  have hblk : ∀ a, WB C.esz c.ctrl (List.range' o n) [] a → InRange (blkOf C.esz c.ctrl c.t.mask).1
      (blkOf C.esz c.ctrl c.t.mask).2 a := fun a h => h.blk hN hjs (by simp)
  refine ⟨hI.wr he hWr' hblk, ?_, fun i hi hf => bytes_wr (hP.elems i hi hf) (he.ok.len _ _) hWr'
    he.frame_clean.1 hW hN hi hjs (by simp) (by simp)⟩
  refine hP.ctrl.wr hWr' he.frame_clean.1 hW hN (by omega) hjs (by simp) (fun x _ hx => ?_) fun x hx _ => ?_
  · rw [List.mem_range'_1] at hx
    unfold prepF
    by_cases h : x < o
    · simp [h, show x < o + n by omega]
    · simp [h, show ¬x < o + n by omega]
  · rw [List.mem_range'_1] at hx
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx.1
    have hi : i < n := by omega
    have hf := of_decide_eq_true (List.all_eq_true.mp hok i (List.mem_range.mpr hi))
    have := leaf_byte hm hr hi hf
    rw [h31, addr_add] at this
    rw [this, prep_byte (by omega) (Nat.mod_lt _ (by decide)),
      show i / 16 * 16 + (8 * (i % 16 / 8) + i % 8) = i by omega,
      show (A.envAt k g st.data).base 5 = g 31 from Env.base_eq hr, h31, addr_add]
    rw [show (A.envAt k g st.data).mem0 = st.data.dmem from rfl, hP.ctrl.byte (by omega)]
    simp [prepF, hi]

/-- **A step's end at two groups** (links' 161). -/
theorem to161 (he : Entry c) {j : Nat} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    {ws : List (Nat × Nat)} (L : Leave k c j g st S st' σ lim ws 12)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 21) (gN k C j σ g st.data 45))
    (hP : P161 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 12 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  have hg := grps_le c
  have hpr := hP.pairs
  have hmo := hP.more
  have hof := hP.off
  have h0 : c.t.mask ≠ 0 := by have := hP.ip.m3 he; omega
  refine L.go he.ok cut161 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero h31.symm, trivial⟩ ⟨align16 ?_, trivial⟩ hP hμ
  · show Win c st'.data (gN k C j σ g st.data 31) 32
    rw [h31]
    exact hP.ip.at he (L.kept he.ok) (by decide) (by omega)
  · show (gN k C j σ g st.data 31).toNat % 16 = 0
    rw [h31, add64, hP.ip.base.ctrl, ← ofNat_self (gN k C j σ g st.data 45), (old_blkN he h0).ctrlN (by omega)]
    have := he.tab.align
    omega

/-- **A step's end at the last group** (links' 173). -/
theorem to173 (he : Entry c) {j : Nat} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    {ws : List (Nat × Nat)} (L : Leave k c j g st S st' σ lim ws 13)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 21) (gN k C j σ g st.data 45))
    (hP : P173 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 13 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  have hg := grps_le c
  have hof := hP.off
  have h0 : c.t.mask ≠ 0 := by have := hP.ip.m3 he; omega
  refine L.go he.ok cut173 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero h31.symm, trivial⟩ ⟨align16 ?_, trivial⟩ hP hμ
  · show Win c st'.data (gN k C j σ g st.data 31) 16
    rw [h31]
    exact hP.ip.at he (L.kept he.ok) (by decide) (by omega)
  · show (gN k C j σ g st.data 31).toNat % 16 = 0
    rw [h31, add64, hP.ip.base.ctrl, ← ofNat_self (gN k C j σ g st.data 45), (old_blkN he h0).ctrlN (by omega)]
    have := he.tab.align
    omega

variable (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hp W he

/-- **The preparation's last group** (links' 173). -/
theorem step173 (hA : AtC k c 13 g st) : Goal k c 13 g st := by
  have hP : P173 c g st.data := hA.p
  have hg := grps_le c
  have hof := hP.off
  have h0 : c.t.mask ≠ 0 := by have := hP.ip.m3 he; omega
  have h31 : g 31 = c.ctrl + BitVec.ofNat 64 (g 45).toNat := by
    rw [ofNat_self, ← hP.ip.base.ctrl]
    exact (base0 (hA.m.aliases (.bin .add .W64 (v 21) (v 45)) 5 0 rfl)).trans add64
  obtain ⟨S0, hw, hok⟩ := W.w173
  simp only [Bool.and_eq_true] at hok
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hin : ∀ a, InRegions ((wOf [(5, (0, 16))] [(31, 16)]).map fun q => (g q.1, q.2)) a → InRegions [(g 31, 16)] a :=
    fun a h => by simpa [wOf] using h
  have L : Leave k c 13 g st S0 st' [] [(5, (0, 16))] [(31, 16)] 14 :=
    ⟨cut173, hA, hm, hpc, hok.1, fun a h => by
      obtain ⟨r, hr, hin'⟩ := hin a h
      rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨i, hi, rfl⟩ := inRange_off hin'
      refine ⟨_, by rw [blk_eq he h0]; exact List.mem_singleton_self _, ?_⟩
      simp only at hi ⊢
      rw [h31, addr_add]
      exact (old_blkN he h0).in_ctrl (by omega), fun a h => h⟩
  obtain ⟨hI', hP'⟩ := prep_leaf he hm rfl h31 hok.2 hA.kept hP.ip hP.prep (by omega) ((L.wr he.ok).mono hin)
  rw [hof] at hP'
  refine L.go he.ok cut178 trivial trivial trivial trivial ⟨hI', hP.bk, hP'⟩ ?_
  show 6 * TT + 1 < 6 * TT + 2
  omega

/-- **The preparation's two groups** (links' 161). -/
theorem step161 (hA : AtC k c 12 g st) : Goal k c 12 g st := by
  have hP : P161 c g st.data := hA.p
  have hg := grps_le c
  have hof := hP.off
  have hpr := hP.pairs
  have hev := hP.even
  have hmo := hP.more
  have h0 : c.t.mask ≠ 0 := by have := hP.ip.m3 he; omega
  have hsz := (old_blkN he h0).sz
  have hT := TT_pos
  have h31 : g 31 = c.ctrl + BitVec.ofNat 64 (g 45).toNat := by
    rw [ofNat_self, ← hP.ip.base.ctrl]
    exact (base0 (hA.m.aliases (.bin .add .W64 (v 21) (v 45)) 5 0 rfl)).trans add64
  have h45 : (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 45)).toNat = (g 45).toNat + 32 := by
    rw [add64, toNat_add_of (by rw [toNat_lt64 (by decide)]; omega), toNat_lt64 (by decide), Nat.add_comm]
  have h46 : (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 46)).toNat = (g 46).toNat - 2 := by
    have := (g 46).isLt
    rw [add64, BitVec.toNat_add, toNat_lt64 (by decide)]
    omega
  have hin : ∀ a, InRegions ((wOf [(5, (0, 32))] [(31, 32)]).map fun q => (g q.1, q.2)) a → InRegions [(g 31, 32)] a :=
    fun a h => by simpa [wOf] using h
  have hhw : ∀ a, InRegions ((wOf [(5, (0, 32))] [(31, 32)]).map fun q => (g q.1, q.2)) a → InRegions c.blk a := fun a h => by
    obtain ⟨r, hr, hin'⟩ := hin a h
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := inRange_off hin'
    refine ⟨_, by rw [blk_eq he h0]; exact List.mem_singleton_self _, ?_⟩
    simp only at hi ⊢
    rw [h31, addr_add]
    exact (old_blkN he h0).in_ctrl (by omega)
  have hodd : (SBool.cmp .eq .W8 (.bin .and .W8 (v 44) (.lit 1)) (.lit 0)).eval ((node C 12).envAt k g st.data) =
      decide (grps c % 2 = 0) := by
    rw [← hP.grps]
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 44) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    generalize g 44 = x
    simp only [CmpOp.apply, BinOp.apply]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
    simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [show 1 % 2 ^ 64 % 2 ^ 8 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w161
  simp only [Bool.and_eq_true] at hok1 hok2
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hz : ¬(BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 46)).toNat = 0 :=
      of_decide_eq_false (eq0.symm.trans (not_cond hc.1))
    rw [h46] at hz
    have L : Leave k c 12 g st S0 st' Copy.σ161 [(5, (0, 32))] [(31, 32)] 12 :=
      ⟨cut161, hA, hm, hpc, hok1.1, hhw, fun a h => h⟩
    obtain ⟨hI', hP'⟩ := prep_leaf he hm rfl h31 hok1.2 hA.kept hP.ip hP.prep (by omega) ((L.wr he.ok).mono hin)
    refine to161 he L rfl ⟨hI', hP.bk, hP.grps, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · show (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 45)).toNat % 16 = 0
      omega
    · show (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 45)).toNat / 16 +
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 46)).toNat = _
      omega
    · show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 46)).toNat % 2 = 0
      omega
    · show 2 ≤ (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 46)).toNat
      omega
    · show Prep c st'.data (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 45)).toNat
      rw [h45]; exact hP'
    · show 7 * TT + (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 46)).toNat < 7 * TT + (g 46).toNat
      omega
  all_goals
    have hz : (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 46)).toNat = 0 :=
      of_decide_eq_true (eq0.symm.trans (not_cond hc.2.1))
    rw [h46] at hz
  · have h44 := of_decide_eq_true (hodd.symm.trans hc.1)
    have L : Leave k c 12 g st S1 st' [] [(5, (0, 32))] [(31, 32)] 14 :=
      ⟨cut161, hA, hm, hpc, hok2.1.1, hhw, fun a h => h⟩
    obtain ⟨hI', hP'⟩ := prep_leaf he hm rfl h31 hok2.2 hA.kept hP.ip hP.prep (by omega) ((L.wr he.ok).mono hin)
    rw [show (g 45).toNat + 32 = 16 * grps c by omega] at hP'
    refine L.go he.ok cut178 trivial trivial trivial trivial ⟨hI', hP.bk, hP'⟩ ?_
    show 6 * TT + 1 < 7 * TT + (g 46).toNat
    omega
  · have h44 := of_decide_eq_false (hodd.symm.trans hc.1)
    have L : Leave k c 12 g st S1 st' Copy.σ161 [(5, (0, 32))] [(31, 32)] 13 :=
      ⟨cut161, hA, hm, hpc, hok2.1.2, hhw, fun a h => h⟩
    obtain ⟨hI', hP'⟩ := prep_leaf he hm rfl h31 hok2.2 hA.kept hP.ip hP.prep (by omega) ((L.wr he.ok).mono hin)
    refine to173 he L rfl ⟨hI', hP.bk, ?_, ?_⟩ ?_
    · show (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 45)).toNat + 16 = _
      omega
    · show Prep c st'.data (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 45)).toNat
      rw [h45]; exact hP'
    · show 6 * TT + 2 < 7 * TT + (g 46).toNat
      omega

end

end

end ProverX64V3Clmul.Hash
