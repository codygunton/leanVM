module

public import ProverX64V3Clmul.Hash.Leave

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the resize's probe

The new table's insert slot for an entry: the steps from links' 73 (the first group), 103 (the next
group), 77 (a group with a special byte: the slot, fixed up when it is full), 83 (the slot's control
byte written) and 90 (its mirror and the entry written, the scan resumed).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

/-! ## Values -/

theorem and_le (x m : BitVec 64) : (BinOp.apply .and .W64 x m).toNat ≤ m.toNat := by
  rw [and64, BitVec.toNat_and]; exact Nat.and_le_right

theorem shr57 (x : BitVec 64) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 57)).toNat = x.toNat / 2 ^ 57 := by
  have : BinOp.apply .shr .W64 x (BitVec.ofNat 64 57) = x >>> 57 := by
    simp only [BinOp.apply, low_W64, ext_W64]; rfl
  rw [this, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- A value's low byte, written. -/
theorem byteOf_trunc8 (x : BitVec 64) : byteOf (UnOp.apply .trunc .W8 x) 0 = UInt8.ofNat x.toNat := by
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, UInt8.toNat_ofNat', Nat.mul_zero,
    Nat.pow_zero, Nat.div_one]
  omega

section
variable [Kraken.Labels] {C : Copy} {c : Ctx C} {d d' : MachineData}

/-- **The new table's group at `p`**: its mask's bits. -/
theorem new_bits {x1 x2 x3 nc nk ng : BitVec 64} {nx : Nat} (h : Cp c x1 x2 x3 nc nk ng d nx) {env : Env}
    (hmem : env.mem0 = d.dmem) {r p : Nat} (hp : p ≤ nk.toNat) (hb : env.base r = nc + BitVec.ofNat 64 p) (q : Nat) :
    ((msk r).eval env).toNat.testBit q =
      (decide (q < 16) && decide (0x80 ≤ ((cur c.t nk.toNat nx).ctrl (p + q)).toNat)) := by
  have h1 := h.tab.1
  rw [cur_mask, ← hmem] at h1
  exact msk_ctrl hb h1 (by omega) q

/-- A window over the new table's control bytes. -/
theorem NewT.at (he : Entry c) {nc x : BitVec 64} {nm n : Nat} (h : NewT c nc nm d) (hn : 0 < n)
    (hx : x.toNat + n ≤ nm + 17) : Win c d (BinOp.apply .add .W64 nc x) n := by
  rw [add64, ← ofNat_self x]
  exact win_ctrl (h.win he) (h.blkN he) hn hx

/-- **A block live next to the caller's is apart from the old table's.** -/
theorem RtNow.apart (he : Entry c) {σ' : RtState} {x : Region} (hrt : RtNow c σ' c.σ.live [x] d)
    (h0 : c.t.mask ≠ 0) : Apart x.1 x.2 (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 := by
  have := hrt.at'.2.1.2.1
  rw [LiveDisjoint, hrt.live] at this
  exact (List.pairwise_cons.1 this).1 _ (he.live _ (by
    rw [blk_eq he h0]; exact List.mem_singleton_self _)).1

/-- **The new table's block and the old one's are apart.** -/
theorem NewT.apart (he : Entry c) {nc : BitVec 64} {nm : Nat} (h : NewT c nc nm d) (h0 : c.t.mask ≠ 0) :
    Apart (blkOf C.esz nc nm).1 (blkOf C.esz nc nm).2 (blkOf C.esz c.ctrl c.t.mask).1
      (blkOf C.esz c.ctrl c.t.mask).2 := by
  obtain ⟨σ', hrt⟩ := h.rt
  exact hrt.apart he h0

end

section
variable {E : Nat} {ctrl : BitVec 64} {m : Nat}

/-- Control bytes are a sub-range of the block. -/
theorem BlkN.ctrl_sub (h : BlkN E ctrl m) {o n : Nat} (hn : 0 < n) (hx : o + n ≤ m + 17) :
    (blkOf E ctrl m).1.toNat ≤ (ctrl + BitVec.ofNat 64 o).toNat ∧
      (ctrl + BitVec.ofNat 64 o).toNat + n ≤ (blkOf E ctrl m).1.toNat + (blkOf E ctrl m).2 := by
  have h1 := h.le
  rw [h.fst, h.ctrlN (by omega)]
  simp only [blkOf]
  omega

/-- A bucket is a sub-range of the block. -/
theorem BlkN.bk_sub (h : BlkN E ctrl m) {i : Nat} (hi : i ≤ m) :
    (blkOf E ctrl m).1.toNat ≤ (HashTable.bucketAt ctrl E i).toNat ∧
      (HashTable.bucketAt ctrl E i).toNat + E ≤ (blkOf E ctrl m).1.toNat + (blkOf E ctrl m).2 := by
  have h1 := h.le
  have h2 := h.bk_le hi
  have h3 := h.bkN hi (Nat.zero_le E)
  rw [BitVec.add_zero] at h3
  rw [h.fst]
  simp only [blkOf]
  omega

/-- Two ranges apart, their sub-ranges. -/
theorem apart_in {a b x y : BitVec 64} {n m k l : Nat} (h : Apart a n b m)
    (hx : a.toNat ≤ x.toNat ∧ x.toNat + k ≤ a.toNat + n) (hy : b.toNat ≤ y.toNat ∧ y.toNat + l ≤ b.toNat + m) :
    Apart x k y l := by
  unfold Apart at *; omega

/-- A control byte is apart from a bucket. -/
theorem BlkN.ap_ctrl (h : BlkN E ctrl m) {i j : Nat} (hi : i ≤ m) (hj : j < m + 17) :
    Apart (ctrl + BitVec.ofNat 64 j) 1 (HashTable.bucketAt ctrl E i) E := by
  have h3 := h.bkN hi (Nat.zero_le E)
  rw [BitVec.add_zero] at h3
  unfold Apart
  rw [h.ctrlN hj]
  omega

end

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## The cuts' windows -/

theorem cut103 : CutOk C (node C 6) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut77 : CutOk C (node C 7) [(31, 1), (24, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut83 : CutOk C (node C 8) [(31, 1)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut90 : CutOk C (node C 9) [(31, 1), (32, C.esz), (33, C.esz)] := ⟨rfl, rfl, rfl, rfl⟩

section
variable {j : Nat} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
  {ws : List (Nat × Nat)}

/-- **A step's end at the probe's next group** (links' 103). -/
theorem to103 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 6)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 24)
      (BinOp.apply .and .W64 (BinOp.apply .add .W64 (gN k C j σ g st.data 35) (gN k C j σ g st.data 34))
        (gN k C j σ g st.data 25)))
    (hP : P103 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 6 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  refine L.go he.ok cut103 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero h31.symm, trivial⟩ trivial hP hμ
  show Win c st'.data (gN k C j σ g st.data 31) 16
  rw [h31]
  refine hP.cp.newt.at he (by decide) ?_
  have := and_le (BinOp.apply .add .W64 (gN k C j σ g st.data 35) (gN k C j σ g st.data 34)) (gN k C j σ g st.data 25)
  omega

/-- **A step's end at a group with a special byte** (links' 77). -/
theorem to77 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 7)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 24)
      (BinOp.apply .and .W64 (BinOp.apply .add .W64 (gN k C j σ g st.data 34)
        (UnOp.apply .ctz .W32 (gN k C j σ g st.data 37))) (gN k C j σ g st.data 25)))
    (hP : P77 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 7 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  refine L.go he.ok cut77 ⟨?_, ?_, trivial⟩
    ⟨⟨fun h => absurd h (by simp [node, Copy.c77]), trivial⟩, trivial, trivial⟩
    ⟨alias_zero h31.symm, alias_zero rfl, trivial⟩ ⟨align16 hP.cp.newt.al, trivial⟩ hP hμ
  · show Win c st'.data (gN k C j σ g st.data 31) 1
    rw [h31]
    refine hP.cp.newt.at he (by decide) ?_
    have := and_le (BinOp.apply .add .W64 (gN k C j σ g st.data 34)
      (UnOp.apply .ctz .W32 (gN k C j σ g st.data 37))) (gN k C j σ g st.data 25)
    omega
  · exact win_ctrl0 (hP.cp.newt.win he) (hP.cp.newt.blkN he)

/-- **A step's end at the slot** (links' 83). -/
theorem to83 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 8)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 24) (gN k C j σ g st.data 38))
    (hP : P83 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 8 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  refine L.go he.ok cut83 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero h31.symm, trivial⟩ trivial hP hμ
  show Win c st'.data (gN k C j σ g st.data 31) 1
  rw [h31]
  refine hP.cp.newt.at he (by decide) ?_
  obtain ⟨hs, hne⟩ := hP.cp.newt.free he (gN k C j σ g st.data 39).toNat
  have := (slotOf_spec hs hne (gN k C j σ g st.data 36).toNat).1
  rw [cur_mask, ← hP.slot] at this
  omega

end

/-! ## The steps -/

section
variable (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hp W he

/-- **The probe's first group** (links' 73). -/
theorem step73 (hA : AtC k c 5 g st) : Goal k c 5 g st := by
  have hP : P73 c g st.data := hA.p
  have hTm := cur_mask c.t (g 25).toNat (g 39).toNat
  have hpm : (g 34).toNat ≤ (g 25).toNat := by rw [hP.pos]; exact Nat.and_le_right
  have hb5 : ((node C 5).envAt k g st.data).base 5 = g 24 + BitVec.ofNat 64 (g 34).toNat := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 24) (v 34)) 5 0 rfl), ofNat_self]
    exact add64
  have hbits := new_bits hP.cp (env := (node C 5).envAt k g st.data) rfl hpm hb5
  have hnx := probe_next (t := cur c.t (g 25).toNat (g 39).toNat) (h := (g 36).toNat) (pos := (g 34).toNat) (st := 0)
    (F := (g 25).toNat) (by rw [hTm]; exact hpm) rfl (by rw [hTm]) (by
      unfold Look; rw [hTm, hP.pos]) hbits (msk_lt 5)
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w73
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h0 : _ = 0 := of_decide_eq_true ((eval_test32 5).symm.trans hc.1)
    have L : Leave k c 5 g st S0 st' Copy.σ73_103 _ [(31, 16)] 6 :=
      ⟨cut73, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    refine to103 he L rfl ⟨hP.cp.frame he hA.kept (L.fr he.ok rfl), hP.scan, hP.ent, hnx.1 h0⟩ ?_
    show (g 29).toNat * 2 ^ 70 + 3 + (2 ^ 64 - (BitVec.ofNat 64 16).toNat) < (g 29).toNat * 2 ^ 70 + 2 ^ 65
    omega
  · have h0 : ¬_ = 0 := of_decide_eq_false ((eval_test32 5).symm.trans hc.1)
    have L : Leave k c 5 g st S1 st' Copy.σ73_77 _ [(31, 16)] 7 :=
      ⟨cut73, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    refine to77 he L rfl ⟨hP.cp.frame he hA.kept (L.fr he.ok rfl), hP.scan, hP.ent, hnx.2 h0⟩ ?_
    show (g 29).toNat * 2 ^ 70 + 2 < (g 29).toNat * 2 ^ 70 + 2 ^ 65
    omega

/-- **The probe's next group** (links' 103). -/
theorem step103 (hA : AtC k c 6 g st) : Goal k c 6 g st := by
  have hP : P103 c g st.data := hA.p
  have hTm := cur_mask c.t (g 25).toNat (g 39).toNat
  obtain ⟨hs, hne⟩ := hP.cp.newt.free he (g 39).toNat
  obtain ⟨hst, F, hF, hl⟩ := hP.prob.fuel (look_ne_none hs hne _)
  have h16 := hP.prob.2.1
  have hpm := hP.prob.1
  rw [hTm] at hst hpm
  have hsz := (hP.cp.newt.blkN he).sz
  have hpos : (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 35) (g 34)) (g 25)).toNat =
      ((g 34).toNat + (g 35).toNat) &&& (cur c.t (g 25).toNat (g 39).toNat).mask := by
    rw [hTm, and64, add64, BitVec.toNat_and, toNat_add_of (by omega), Nat.add_comm]
  have hb5 : ((node C 6).envAt k g st.data).base 5 = g 24 +
      BitVec.ofNat 64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 35) (g 34)) (g 25)).toNat := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 35) (v 34)) (v 25))) 5 0 rfl),
      ofNat_self]
    exact add64
  have hbits := new_bits hP.cp (env := (node C 6).envAt k g st.data) rfl (and_le _ _) hb5
  have hnx := probe_next (t := cur c.t (g 25).toNat (g 39).toNat) (h := (g 36).toNat) (st := (g 35).toNat) (F := F)
    (by rw [hTm]; exact and_le _ _) h16 hF (by rw [hpos]; exact hl) hbits (msk_lt 5)
  have h35 : (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 35)).toNat = (g 35).toNat + 16 := by
    rw [add64, toNat_add_of (by rw [toNat_lt64 (by decide)]; omega), toNat_lt64 (by decide), Nat.add_comm]
  obtain ⟨S0, hw, hok1, hok2⟩ := W.w103
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h0 : ¬_ = 0 := of_decide_eq_false ((eval_test32 5).symm.trans (not_cond hc.1))
    have L : Leave k c 6 g st S0 st' Copy.σ103_77 _ [(31, 16)] 7 :=
      ⟨cut103, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    refine to77 he L rfl ⟨hP.cp.frame he hA.kept (L.fr he.ok rfl), hP.scan, hP.ent, hnx.2 h0⟩ ?_
    show (g 29).toNat * 2 ^ 70 + 2 < (g 29).toNat * 2 ^ 70 + 3 + (2 ^ 64 - (g 35).toNat)
    omega
  · have h0 : _ = 0 := of_decide_eq_true ((eval_test32 5).symm.trans (not_cond hc.1))
    have L : Leave k c 6 g st S0 st' Copy.σ103_103 _ [(31, 16)] 6 :=
      ⟨cut103, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    refine to103 he L rfl ⟨hP.cp.frame he hA.kept (L.fr he.ok rfl), hP.scan, hP.ent, ?_⟩ ?_
    · show Probing _ _ _ (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 35)).toNat
      rw [h35]
      exact hnx.1 h0
    · show (g 29).toNat * 2 ^ 70 + 3 + (2 ^ 64 - (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 35)).toNat) <
        (g 29).toNat * 2 ^ 70 + 3 + (2 ^ 64 - (g 35).toNat)
      rw [h35]
      omega

/-- **The search's bucket** (links' 77): the slot when it is not full, else the first special byte of
the first group. -/
theorem step77 (hA : AtC k c 7 g st) : Goal k c 7 g st := by
  have hP : P77 c g st.data := hA.p
  have hTm := cur_mask c.t (g 25).toNat (g 39).toNat
  obtain ⟨hs, hne⟩ := hP.cp.newt.free he (g 39).toNat
  have hsz := (hP.cp.newt.blkN he).sz
  have hpm := hP.hit.1
  rw [hTm] at hpm
  have h16 := (ctz16 (x := g 37) (by have := hP.hit.2.1; have := hP.hit.2.2.1; omega)).2.2
  have hsl : (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 34) (UnOp.apply .ctz .W32 (g 37))) (g 25)).toNat =
      ((g 34).toNat + low1 (g 37)) &&& (cur c.t (g 25).toNat (g 39).toNat).mask := by
    have := scanB_toNat (x := g 34) (y := g 37) (by omega)
    rw [hTm, and64, add64, ctz32, BitVec.toNat_and]
    unfold scanB at this
    rw [this]
  have hsm := and_le (BinOp.apply .add .W64 (g 34) (UnOp.apply .ctz .W32 (g 37))) (g 25)
  have hb5 : ((node C 7).envAt k g st.data).base 5 = g 24 + BitVec.ofNat 64
      (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 34) (UnOp.apply .ctz .W32 (g 37))) (g 25)).toNat := by
    rw [base0 (hA.m.aliases slotAddr 5 0 rfl), ofNat_self]
    exact add64
  have hb6 : ((node C 7).envAt k g st.data).base 6 = g 24 + BitVec.ofNat 64 0 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
  have hbits := new_bits hP.cp (env := (node C 7).envAt k g st.data) rfl (Nat.zero_le _) hb6
  have hbyte : (((node C 7).envAt k g st.data).mem0.get? (((node C 7).envAt k g st.data).base 5)).getD 0 =
      (cur c.t (g 25).toNat (g 39).toNat).ctrl
        (((g 34).toNat + low1 (g 37)) &&& (cur c.t (g 25).toNat (g 39).toNat).mask) := by
    rw [hb5, ← hsl]
    exact hP.cp.tab.1.byte (by rw [hTm]; omega)
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w77
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hf := of_decide_eq_true (fullS_eval.symm.trans hc.1)
    rw [hbyte] at hf
    have L : Leave k c 7 g st S0 st' Copy.σ77_83f _ [(31, 1), (24, 16)] 8 :=
      ⟨cut77, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    refine to83 he L rfl ⟨hP.cp.frame he hA.kept (L.fr he.ok rfl), hP.scan, hP.ent, ?_⟩ ?_
    · show (UnOp.apply .ctz .W32 ((msk 6).eval ((node C 7).envAt k g st.data))).toNat = _
      rw [ctz32, ctz32_toNat]
      exact slot_fix hP.hit hs hne hf hbits (msk_lt 6)
    · show (g 29).toNat * 2 ^ 70 + 1 < (g 29).toNat * 2 ^ 70 + 2
      omega
  · have hf := of_decide_eq_false (fullS_eval.symm.trans hc.1)
    rw [hbyte] at hf
    have L : Leave k c 7 g st S1 st' Copy.σ77_83 _ [(31, 1), (24, 16)] 8 :=
      ⟨cut77, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    refine to83 he L rfl ⟨hP.cp.frame he hA.kept (L.fr he.ok rfl), hP.scan, hP.ent, ?_⟩ ?_
    · exact hsl.trans (slot_free hP.hit hf)
    · show (g 29).toNat * 2 ^ 70 + 1 < (g 29).toNat * 2 ^ 70 + 2
      omega

/-- **The slot's control byte** (links' 83): `h2` there, the scan past the bucket. -/
theorem step83 (hA : AtC k c 8 g st) : Goal k c 8 g st := by
  have hP : P83 c g st.data := hA.p
  have hTm := cur_mask c.t (g 25).toNat (g 39).toNat
  obtain ⟨hs, hne⟩ := hP.cp.newt.free he (g 39).toNat
  have hsp := (slotOf_spec hs hne (g 36).toNat).1
  rw [hTm, ← hP.slot] at hsp
  obtain ⟨lo, hsc⟩ := hP.scan.scan
  obtain ⟨-, -, -, -, h0, hl⟩ := hP.scan.bucket he
  have hN := hP.cp.newt.blkN he
  have hWn := hP.cp.newt.win he
  have hNo := old_blkN he h0
  have hb5 : ((node C 8).envAt k g st.data).base 5 = g 24 + BitVec.ofNat 64 (g 38).toNat := by
    rw [base0 (hA.m.aliases (.bin .add .W64 (v 24) (v 38)) 5 0 rfl), ofNat_self]
    exact add64
  have h31 : g 31 = g 24 + BitVec.ofNat 64 (g 38).toNat := hb5
  have h29 : (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat + 1 = (g 29).toNat := by
    rw [sub64, toNat_sub_ofNat (by omega)]; omega
  have hmir := mirror_eval (x := g 38) hP.cp.newt.pow2 rfl
  have hml := mirror_lt (g 25).toNat (g 38).toNat
  obtain ⟨S0, hw, hok1, hw1⟩ := W.w83
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have L : Leave k c 8 g st S0 st' C.σ83_90 [(5, (0, 1))] [(31, 1)] 9 :=
    ⟨cut83, hA, hm, hpc, hok1, fun a ⟨r, hr, hin⟩ => by
      have hr' : r = (g 31, 1) := by simpa [wOf] using hr
      subst hr'
      obtain ⟨i, hi, rfl⟩ := inRange_off hin
      show InRange (blkOf C.esz (g 24) (g 25).toNat).1 (blkOf C.esz (g 24) (g 25).toNat).2 _
      simp only at hi ⊢
      rw [h31, addr_add, show i = 0 by omega, Nat.add_zero]
      exact hN.in_ctrl (by omega), fun a h => h⟩
  have hWr : Wr c (WB C.esz (g 24) [(g 38).toNat] []) st.data st'.data := (L.wr he.ok).mono fun a ⟨r, hr, hin⟩ => by
    have hr' : r = (g 31, 1) := by simpa [wOf] using hr
    subst hr'
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    simp only at hi ⊢
    refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    rw [h31, addr_add, show i = 0 by omega, Nat.add_zero]
  have hbyte : st'.data.dmem.get? (g 24 + BitVec.ofNat 64 (g 38).toNat) = some (h2 (g 36).toNat) := by
    have := leaf_byte hm (r := 5) (n := 1) (i := 0) (b := g 31) rfl (by decide) (of_decide_eq_true hw1)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h31] at this
    rw [this]
    show some (byteOf (UnOp.apply .trunc .W8 (BinOp.apply .shr .W64 (g 36) (BitVec.ofNat 64 57))) 0) = _
    rw [byteOf_trunc8, shr57]
    rfl
  have hctrl := hP.cp.tab.1
  have hel := hP.cp.tab.2
  rw [hTm] at hctrl
  have hnw := hP.cp.newt.wr he hA.kept hWr fun a h => h.blk hN
    (by simp only [List.mem_singleton, forall_eq]; omega) (by simp)
  have hP' : P90 c (gN k C 8 C.σ83_90 g st.data) st'.data := by
    refine ⟨hWr.base hP.cp.base, hP.cp.cap, hnw, ⟨low1 (g 28) + 1,
      hsc.adv he hP.scan.nz (fun q hq => clear_testBit hP.scan.nz hq) h29, ?_⟩, hP.ent.full, hP.ent.le, hP.ent.hash,
      hP.slot, shr57 _, ?_, ?_, fun i hi hf => ?_⟩
    · show (g 39).toNat + 1 = (g 27).toNat + (low1 (g 28) + 1)
      rw [hP.ent.nx]; omega
    · show (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 18446744073709551600)) (g 25)).toNat + 16 = _
      rw [and64, add64]
      exact hmir
    · refine hctrl.wr hWr he.frame_clean.1 hWn hN (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)
        (by simp) (fun x _ hx => ?_) fun x hx _ => ?_
      · simp only [List.mem_singleton] at hx
        exact ite_eq_right hx
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [hbyte]
        exact congrArg some (ite_eq_left rfl).symm
    · have hi' : i ≤ (g 25).toNat := by rw [cur_mask] at hi; exact hi
      exact bytes_wr (hel i hi hf) (he.ok.len _ _) hWr he.frame_clean.1 hWn hN hi'
        (by simp only [List.mem_singleton, forall_eq]; omega) (by simp) (by simp)
  have g31 : gN k C 8 C.σ83_90 g st.data 31 =
      g 24 + BitVec.ofNat 64 (mirrorPos (g 25).toNat (g 38).toNat) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 24)
      (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 38) (BitVec.ofNat 64 18446744073709551600)) (g 25)))
      (BitVec.ofNat 64 16) = _
    rw [add64, add64, and64, add64, ← hmir, ← addr_add, ofNat_self]
  have g32 : gN k C 8 C.σ83_90 g st.data 32 = HashTable.bucketAt (g 24) C.esz (g 38).toNat :=
    bkS_eval he.ok (a := v 24) (x := v 38)
  have g33 : gN k C 8 C.σ83_90 g st.data 33 = HashTable.bucketAt c.ctrl C.esz (g 39).toNat :=
    (bkS_eval he.ok (a := v 21) (x := v 39)).trans (by rw [← hP.cp.base.ctrl]; rfl)
  have hWn' := hnw.win he
  have hWo := win_oldBlk he (L.kept he.ok) h0
  have hap := hnw.apart he h0
  have hle := hP.ent.le
  have s5 := hN.ctrl_sub (o := mirrorPos (g 25).toNat (g 38).toNat) (n := 1) (by decide) (by omega)
  have s6 := hN.bk_sub hsp
  have s7 := hNo.bk_sub hle
  refine L.go he.ok cut90 ⟨?_, ?_, ?_, trivial⟩ ⟨⟨fun _ => ?_, fun _ => ?_, trivial⟩, ⟨fun _ => ?_, trivial⟩, trivial, trivial⟩
    ⟨?_, alias_zero ?_, alias_zero ?_, trivial⟩ trivial hP' ?_
  · show Win c st'.data (gN k C 8 C.σ83_90 g st.data 31) 1
    rw [g31]
    exact win_ctrl hWn' hN (by decide) (by omega)
  · show Win c st'.data (gN k C 8 C.σ83_90 g st.data 32) C.esz
    rw [g32]
    exact win_bk hWn' hN hsp le_rfl
  · show Win c st'.data (gN k C 8 C.σ83_90 g st.data 33) C.esz
    rw [g33]
    exact win_bk hWo hNo hle le_rfl
  · show Apart (gN k C 8 C.σ83_90 g st.data 31) 1 (gN k C 8 C.σ83_90 g st.data 32) C.esz
    rw [g31, g32]
    exact hN.ap_ctrl hsp hml
  · show Apart (gN k C 8 C.σ83_90 g st.data 31) 1 (gN k C 8 C.σ83_90 g st.data 33) C.esz
    rw [g31, g33]
    exact apart_in hap s5 s7
  · show Apart (gN k C 8 C.σ83_90 g st.data 32) C.esz (gN k C 8 C.σ83_90 g st.data 33) C.esz
    rw [g32, g33]
    exact apart_in hap s6 s7
  · show BinOp.apply .add .W64 (g 24) (gN k C 8 C.σ83_90 g st.data 40) =
      gN k C 8 C.σ83_90 g st.data 31 + BitVec.ofInt 64 (-16)
    rw [show gN k C 8 C.σ83_90 g st.data 31 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 24)
      (gN k C 8 C.σ83_90 g st.data 40)) (BitVec.ofNat 64 16) from rfl, add64 (y := BitVec.ofNat 64 16)]
    exact alias16 _
  · exact (bkS_eval he.ok (a := v 24) (x := v 38)).trans g32.symm
  · exact (bkS_eval he.ok (a := v 21) (x := v 39)).trans
      (bkS_eval (env := (node C 8).envAt k g st.data) he.ok (a := v 21) (x := v 39)).symm
  · show (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat * 2 ^ 70 + 2 ^ 68 < (g 29).toNat * 2 ^ 70 + 1
    omega

end

/-! ## The entry placed -/

/-- The new table's entries' writes (links' 90) are in its block. -/
theorem heap90 (hb : g 31 = g 24 + BitVec.ofNat 64 (mirrorPos (g 25).toNat (g 38).toNat))
    (hb6 : g 32 = HashTable.bucketAt (g 24) C.esz (g 38).toNat) (a : BitVec 64)
    (h : InRegions ((wOf [(6, (0, C.esz)), (5, (0, 1))] [(31, 1), (32, C.esz), (33, C.esz)]).map
      fun q => (g q.1, q.2)) a) :
    WB C.esz (g 24) [mirrorPos (g 25).toNat (g 38).toNat] [(g 38).toNat] a := by
  obtain ⟨r, hr, hin⟩ := h
  have hr' : r = (g 32, C.esz) ∨ r = (g 31, 1) := by simpa [wOf] using hr
  rcases hr' with rfl | rfl
  · exact .inr ⟨_, List.mem_singleton_self _, by rw [← hb6]; exact hin⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_off hin
    simp only at hi ⊢
    refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    rw [hb, addr_add, show i = 0 by omega, Nat.add_zero]

/-- **The entry placed**: the new table with one more entry. -/
theorem place90 (he : Entry c) (hP : P90 c g st.data) (hA : AtC k c 9 g st)
    (hb5 : g 31 = g 24 + BitVec.ofNat 64 (mirrorPos (g 25).toNat (g 38).toNat))
    (hb6 : g 32 = HashTable.bucketAt (g 24) C.esz (g 38).toNat)
    (hb7 : g 33 = HashTable.bucketAt c.ctrl C.esz (g 39).toNat)
    {S : SState} (hm : Match ((node C 9).envAt k g st.data) S st'.data)
    (hWr : Wr c (WB C.esz (g 24) [mirrorPos (g 25).toNat (g 38).toNat] [(g 38).toNat]) st.data st'.data)
    (hcp : cpOk S 6 7 C.esz = true) (hw1 : w1Ok S 5 0 (.un .trunc .W8 (v 41)) = true) :
    Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) st'.data ((g 39).toNat + 1) := by
  have hTm := cur_mask c.t (g 25).toNat (g 39).toNat
  obtain ⟨hs, hne⟩ := hP.newt.free he (g 39).toNat
  obtain ⟨hsp, hnf⟩ := slotOf_spec hs hne (g 36).toNat
  rw [← hP.slot] at hsp hnf
  have hsp' := hsp
  rw [hTm] at hsp'
  have h0 : c.t.mask ≠ 0 := fun hm0 => by
    have := (he.rep.empty hm0).2.2 (g 39).toNat (by have := hP.le; omega)
    have hf := hP.full
    unfold RawTable.Full at hf
    rw [this] at hf
    exact empty_not_full hf
  have hN := hP.newt.blkN he
  have hWn := hP.newt.win he
  have hml := mirror_lt (g 25).toNat (g 38).toNat
  have hjs : ∀ j ∈ [mirrorPos (g 25).toNat (g 38).toNat], j < (g 25).toNat + 17 := by
    simp only [List.mem_singleton, forall_eq]; exact hml
  have his : ∀ i ∈ [(g 38).toNat], i ≤ (g 25).toNat := by simp only [List.mem_singleton, forall_eq]; exact hsp'
  have hbyte : st'.data.dmem.get? (g 24 + BitVec.ofNat 64 (mirrorPos (g 25).toNat (g 38).toNat)) =
      some (h2 (g 36).toNat) := by
    have := leaf_byte hm (r := 5) (n := 1) (i := 0) (b := g 31) rfl (by decide) (of_decide_eq_true hw1)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb5] at this
    rw [this]
    show some (byteOf (UnOp.apply .trunc .W8 (g 41)) 0) = _
    rw [byteOf_trunc8, hP.top]
    rfl
  have hentry := leaf_copy hm hA.wf (r := 6) (s := 7) (b := g 32) (b2 := g 33) rfl rfl hcp (he.ok.len _ _)
    (by rw [hb7]; exact (hP.newt.old h0).2 _ hP.le hP.full)
  rw [hb6] at hentry
  have hnext : cur c.t (g 25).toNat ((g 39).toNat + 1) = (cur c.t (g 25).toNat (g 39).toNat).setSlot (g 38).toNat
      (c.t.key (g 39).toNat) (c.t.val (g 39).toNat) (h2 (g 36).toNat) := by
    rw [cur_succ c.t _ hP.full hP.le, hP.slot, hP.hash]
    rfl
  refine ⟨hWr.base hP.base, hP.cap, hP.newt.wr he hA.kept hWr fun a h => h.blk hN hjs his, ?_⟩
  rw [hnext]
  refine ⟨?_, fun i hi hf => ?_⟩
  · show CtrlAt _ _ _ ((cur c.t (g 25).toNat (g 39).toNat).mask + 16)
    rw [hTm]
    refine hP.ctrl.wr hWr he.frame_clean.1 hWn hN (by omega) hjs his (fun x _ hx => ?_) fun x hx _ => ?_
    · simp only [List.mem_singleton] at hx
      simp only [setSlot, set1, hTm, hx, or_false]
    · simp only [List.mem_singleton] at hx
      subst hx
      rw [hbyte]
      simp [setSlot, hTm]
  · have hi' : i ≤ (cur c.t (g 25).toNat (g 39).toNat).mask := hi
    by_cases his' : i = (g 38).toNat
    · subst his'
      simpa [setSlot] using hentry
    · have hf' : (cur c.t (g 25).toNat (g 39).toNat).Full i := by
        have hne' := (hs.mirrorPos_ne hsp hi' (Ne.symm his')).1
        unfold RawTable.Full at hf ⊢
        simpa [setSlot, his', Ne.symm hne'] using hf
      have := bytes_wr (hP.elems i hi' hf') (he.ok.len _ _) hWr he.frame_clean.1 hWn hN (by rw [← hTm]; exact hi')
        hjs his (by simpa using his')
      simpa [setSlot, his'] using this

section
variable (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hp W he

/-- **The slot's mirror and entry** (links' 90): the scan resumed, or the copy done. -/
theorem step90 (hA : AtC k c 9 g st) : Goal k c 9 g st := by
  have hP : P90 c g st.data := hA.p
  have hTm := cur_mask c.t (g 25).toNat (g 39).toNat
  obtain ⟨hs, hne⟩ := hP.newt.free he (g 39).toNat
  have hsp := (slotOf_spec hs hne (g 36).toNat).1
  rw [hTm, ← hP.slot] at hsp
  obtain ⟨lo, hsc, hlo⟩ := hP.bk
  have hN := hP.newt.blkN he
  have hb5 : g 31 = g 24 + BitVec.ofNat 64 (mirrorPos (g 25).toNat (g 38).toNat) := by
    have := base16 (hA.m.aliases (.bin .add .W64 (v 24) (v 40)) 5 (-16) rfl)
    refine Eq.trans (show g 31 = _ from this) ?_
    show BinOp.apply .add .W64 (g 24) (g 40) + _ = _
    rw [add64, ← hP.mir, ← addr_add, ofNat_self]
  have hb6 : g 32 = HashTable.bucketAt (g 24) C.esz (g 38).toNat :=
    (base0 (hA.m.aliases (C.bkS (v 24) (v 38)) 6 0
      (look_tl (fun h => he.ok.mulV _ _ (Sym.bin.inj h).2.2.2) look_hd))).trans (bkS_eval he.ok)
  have hb7 : g 33 = HashTable.bucketAt c.ctrl C.esz (g 39).toNat := by
    rw [← hP.base.ctrl]
    exact (base0 (hA.m.aliases (C.bkS (v 21) (v 39)) 7 0
      (look_tl (fun h => absurd (Sym.var.inj (Sym.bin.inj h).2.2.1) (by decide))
        (look_tl (fun h => absurd (Sym.var.inj (Sym.bin.inj h).2.2.1) (by decide)) look_hd)))).trans (bkS_eval he.ok)
  have hhw := heap90 hb5 hb6
  have hbl : ∀ a, WB C.esz (g 24) [mirrorPos (g 25).toNat (g 38).toNat] [(g 38).toNat] a → heapN C g a := fun a h =>
    h.blk hN (by simp only [List.mem_singleton, forall_eq]; exact mirror_lt _ _)
      (by simp only [List.mem_singleton, forall_eq]; exact hsp)
  have hpl := fun (st' : MachineState) (S : SState) => place90 (st' := st') (S := S) he hP hA hb5 hb6 hb7
  obtain ⟨S0, S1, S2, hw, hok1, hok2, hok3⟩ := W.w90
  simp only [Bool.and_eq_true] at hok1 hok2 hok3
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hnz : ¬_ := of_decide_eq_false (tst16.symm.trans (not_cond hc.1))
    have L : Leave k c 9 g st S0 st' C.σ90_61 [(6, (0, C.esz)), (5, (0, 1))]
        [(31, 1), (32, C.esz), (33, C.esz)] 4 :=
      ⟨cut90, hA, hm, hpc, hok1.1.1, fun a h => hbl a (hhw a h), fun a h => h⟩
    have hcp := hpl st' _ hm ((L.wr he.ok).mono hhw) hok1.1.2 hok1.2
    rw [hlo] at hcp
    obtain ⟨hL, hcp⟩ := hsc.toL hnz hcp
    refine to61 he L rfl rfl rfl rfl ⟨hcp, hL⟩ ?_
    show (g 29).toNat * 2 ^ 70 + 2 ^ 65 + 1 < (g 29).toNat * 2 ^ 70 + 2 ^ 68
    omega
  · have hz : _ = _ := of_decide_eq_true (tst16.symm.trans (not_cond hc.1))
    have h29 : ¬(g 29).toNat = 0 := of_decide_eq_false (tst64.symm.trans (not_cond hc.2.1))
    have L : Leave k c 9 g st S1 st' Copy.σ90_54 [(6, (0, C.esz)), (5, (0, 1))]
        [(31, 1), (32, C.esz), (33, C.esz)] 3 :=
      ⟨cut90, hA, hm, hpc, hok2.1.1, fun a h => hbl a (hhw a h), fun a h => h⟩
    have hcp := hpl st' _ hm ((L.wr he.ok).mono hhw) hok2.1.2 hok2.2
    rw [hlo] at hcp
    obtain ⟨hg, hs'⟩ := hsc.fin hz
    refine to54 he L rfl ⟨hcp.gap (show _ ≤ (g 27).toNat + 16 by have := hsc.lo16; omega) hg, hs', Nat.pos_of_ne_zero h29⟩ ?_
    show (g 29).toNat * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - (g 27).toNat) < (g 29).toNat * 2 ^ 70 + 2 ^ 68
    omega
  · have h29 : (g 29).toNat = 0 := of_decide_eq_true (tst64.symm.trans (not_cond hc.1))
    have L : Leave k c 9 g st S2 st' [] [(6, (0, C.esz)), (5, (0, 1))]
        [(31, 1), (32, C.esz), (33, C.esz)] 10 :=
      ⟨cut90, hA, hm, hpc, hok3.1.1, fun a h => hbl a (hhw a h), fun a h => h⟩
    have hcp := hpl st' _ hm ((L.wr he.ok).mono hhw) hok3.1.2 hok3.2
    have hl := hsc.left
    rw [h29, Nat.zero_add, ← hlo] at hl
    refine L.go he.ok cut131 trivial trivial trivial trivial (hcp.all he hl) ?_
    show 2 < (g 29).toNat * 2 ^ 70 + 2 ^ 68
    omega

end

end

end ProverX64V3Clmul.Hash
