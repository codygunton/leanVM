module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainA2
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainEdge

/-!
# The segment worker (x86-64): loop B (nodes 19 to 24)

The `retain` loop of the first segment (`LoopB`, `cc = 0`), whose own cells `retain` leaves:

- `headB_step` (node 19): no full bucket left in the group, the next (`groupB`); else the first
  left (`bucketB`);
- `groupB_step` (node 20): the next group's load; no full bucket in it, the one after; else its
  first;
- `bucketB_step` (node 21): a seed below `LOW` kept, to the head or, the last bucket,
  `Prediction::own`'s call (`rt_own`); else `erase` (`eraseB`);
- `eraseB_step` (node 22): `erase`'s group loads, to the control byte's store (`delB`) with the
  byte and the `growth_left` after (`RtDel`);
- `delB_step` (node 23), `mirB_step` (node 24): the byte and its mirror written (`Worker.RetainA2`'s
  `Rt.write1`, `body_erase`), to the head or, after the last full bucket, `Prediction::own`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock Within)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-! ## The iterator's bucket under new ghosts -/

section
variable {t0 : RawTable Nat Cell} {g g' : Nat → BitVec 64}

theorem RtCur.congr {G j0 v j : Nat} (h : RtCur t0 g G j0 v j) (h79 : g' 79 = g 79) :
    RtCur t0 g' G j0 v j :=
  { h with g79 := h79.trans h.g79 }

theorem RtErase.congr {i : Nat} (h : RtErase t0 g i) (h88 : g' 88 = g 88) (h89 : g' 89 = g 89) :
    RtErase t0 g' i :=
  { h with idx := h88.trans h.idx, before := h89.trans h.before }

end

/-- `inner`'s step from loop B's head to its next group. -/
theorem inner_grpB (a x : Nat) : a + 4 * 2 ^ 68 + (2 ^ 64 - x) < a + 5 * 2 ^ 68 := by
  have h : (2 : Nat) ^ 64 < 2 ^ 68 := Nat.pow_lt_pow_right (by decide) (by decide)
  have := Nat.sub_le (2 ^ 64) x
  generalize (2 : Nat) ^ 68 = P at *
  generalize (2 : Nat) ^ 64 = Q at *
  omega

/-- **The first set bit from `j0`** is unique. -/
theorem first_eq {F j0 a b : Nat} (ha : j0 ≤ a) (hb : j0 ≤ b) (hfa : F.testBit a = true)
    (hfb : F.testBit b = true) (hla : ∀ j', j0 ≤ j' → j' < a → F.testBit j' = false)
    (hlb : ∀ j', j0 ≤ j' → j' < b → F.testBit j' = false) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [hlb a ha h] at hfa; cases hfa
  · exact h
  · rw [hla b hb h] at hfb; cases hfb

/-- **A seed kept**: `retain` after one more full bucket leaves the table. -/
theorem retainTo_keep {t0 : RawTable Nat Cell} {m : Nat → Option Cell} (hr : t0.Rep foldHash m)
    {v i : Nat} (h : t0.fullList[v]? = some i) (hk : keepSeed (t0.key i) (t0.val i) = true) :
    retainTo t0 (v + 1) = retainTo t0 v := by
  rw [retainTo_succ h]
  unfold retainStep
  rw [(retainTo_rep hr v).2.1, (retainTo_rep hr v).2.2.1]
  simp only [hk, ↓reduceIte]

/-- The first segment's own cells: `retain` writes none. -/
theorem retCells_first {T : Type} (c : Call T) (t0 : RawTable Nat Cell) (v v' : Nat) :
    retCells c 0 t0 v = retCells c 0 t0 v' := rfl

/-- **The key's test** (`cmp $65536`; `jb`): below `LOW`. -/
theorem cond_key [Kraken.Labels] {E : Env} {x : Nat} (hx : x < 2 ^ 32)
    (hl : E.load 16 0 4 = BitVec.ofNat 64 x) {bb : Bool}
    (h : (SBool.cmp .ult .W32 (.load 16 0 4) (.lit 65536)).eval E = bb) :
    x < ProverAsm.Model.Segments.low ↔ bb = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, hl, ProverAsm.Model.Segments.low, BitVec.ult, low,
    Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt hx]

/-- **`decq`; `je`**: the full buckets left, less one, zero. -/
theorem cond_left [Kraken.Labels] {E : Env} {bb : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 72) (.lit 1)) (.lit 0)).eval E = bb) :
    E.vars 72 - 1#64 = 0#64 ↔ bb = true := by
  rw [← cond_eqf h]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- `x - 1 = 0`: `x` is one. -/
theorem eq_one_of_sub {x : BitVec 64} (h : x - 1#64 = 0#64) : x = 1#64 := by
  rw [← BitVec.sub_add_cancel x 1#64, h]
  rfl

/-- A ghost `x` with `x.toNat = n` is `n`. -/
theorem eq_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

/-- `beforeOf` is a bucket. -/
theorem beforeOf_le (m i : Nat) : RawTable.beforeOf m i ≤ m := by
  unfold RawTable.beforeOf
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **Loop B's head** (node 19): no full bucket left in the group, the next (`groupB`); else
the first left (`bucketB`). -/
theorem headB_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 19) headB (LoopB (Prt c)) g st) :
    Goal k ρ c 19 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, hR⟩, h26⟩ := hA.p
  set E := headB.envAt k g st.data with hE
  have h0 := region0 (B := headB) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (headB.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦
    absurd (regions_lt16 (B := headB) rfl hb) (by simp only [List.length_nil]; omega)
  -- the loop's facts after either leaf, which writes only the frame
  have hleaf : ∀ {S : SState} {st1 : MachineState}, writesWithin S lim0 = true →
      Match E S st1.data → Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 v)
        st1.data := fun hwr hm ↦
    Rt.leaf he hR (fun _ _ ↦ rfl) (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf hwr) hm.df
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hR.seg.gh hR.seg.hi) wHeadB ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the group done: the next
    have hm : Match E wHeadB.S0 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + groupB.i) := hpc
    have hz : (g 77).toNat % 2 ^ 16 = 0 := (cond_eq16 hc.1).mpr rfl
    set g' := gOf (σOf headB groupB wHeadB.S0) E with hg'
    have hid : ∀ j ∈ rtIdx ++ [77], g' j = g j := gOf_ids (l := rtIdx ++ [77]) sig_hBgB (by decide)
    have hid' : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
    have hR1 := (hleaf wr_hBS0 hm).ghosts (fun j hj ↦ hid' j (rtIdx0_sub j hj))
      (hR.iter.congr fun j hj ↦ hid' j (iterIdx_sub j hj)) rfl
    have hB := to_group (B := groupB) (j' := 20) (L := (· = 0#64)) he rfl rfl rfl rfl rfl hA rfl hm hpc edge_hBgB (hbg.keep fun j hj ↦ hid' j (keepIdx_sub j hj)) hR1
      (show (g' 77).toNat % 2 ^ 16 = 0 by rw [hid 77 (by decide)]; exact hz) (show g' 26 = 0#64 by rw [hid 26 (by decide)]; exact h26)
      (show g' 78 = g' 75 by
        rw [hid 75 (by decide), hg', gOf_ch sig_hBgB (show σHG.lookup 78 = some (.var 75) from rfl)]
        rfl)
      (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨20, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_B (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    rw [(inner_B g').2.2.2.2.2, (inner_B g).1, hid 72 (by decide)]
    exact inner_grpB _ _
  · -- a full bucket left in the group: the first
    have hm : Match E wHeadB.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + bucketB.i) := hpc
    have h77 : (g 77).toNat % 2 ^ 16 ≠ 0 := fun h ↦ absurd ((cond_eq16 hc.1).mp h) (by decide)
    obtain ⟨b, hb0, hb16, hbit, hfirst, h79, hend, -⟩ :=
      iter_eval (env := E) (x := .var 77) hR.iter.bits h77
    set g' := gOf (σOf headB bucketB wHeadB.S1) E with hg'
    have hid : ∀ j ∈ rtIdx, g' j = g j := gOf_ids (l := rtIdx) sig_hBbB (by decide)
    have hR1 := (hleaf wr_hBS1 hm).ghosts (fun j hj ↦ hid j (rtIdx0_sub j hj))
      (hR.iter.congr fun j hj ↦ hid j (iterIdx_sub j hj)) rfl
    have hcur : RtCur t0 g' G j0 v b := cur_of hR.iter hb0 hb16 hbit hfirst
      (by rw [hg', gOf_ch sig_hBbB (show σHB.lookup 79 = some (step79S (.var 77)) from rfl)]; exact h79)
    have e80 : g' 80 = g' 76 - BitVec.ofNat 64 (40 * b) + BitVec.ofNat 64 18446744073709551576 := by
      rw [hid 76 (by decide), hg', gOf_ch sig_hBbB (show σHB.lookup 80 = some (bucketWinS (.var 76) (.var 77)) from rfl)]
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.var 76)
        (.bin .mul .W64 (step79S (.var 77)) (.lit 8))).eval E) (BitVec.ofNat 64 18446744073709551576) = _
      rw [hend (.var 76), add_W64]
      rfl
    have hB := to_bucket (B := bucketB) (j' := 21) (L := (· = 0#64)) he rfl rfl rfl rfl rfl hA rfl hm hpc edge_hBbB (hbg.keep fun j hj ↦ hid j (keepIdx_sub j hj)) hR1 hcur
      (show g' 26 = 0#64 by rw [hid 26 (by decide)]; exact h26) e80 (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨21, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_B (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    rw [(inner_B g').2.1, (inner_B g).1, hid 72 (by decide)]
    exact Nat.add_lt_add_left (by norm_num) _

/-- **Loop B's next group** (node 20): its load; no full bucket in it, the one after (`groupB`);
else its first (`bucketB`). -/
theorem groupB_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 20) groupB (LoopB (PrG c)) g st) :
    Goal k ρ c 20 g st := by
  obtain ⟨⟨⟨cc, cb, sb, t0, G, j0, v, hR⟩, hz⟩, h26⟩ := hA.p
  set E := groupB.envAt k g st.data with hE
  have h0 := region0 (B := groupB) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  have hI := hR.iter
  have hrep := hR.rep
  have hj0 := hI.j0le
  have hz' : fullBits t0 G >>> j0 <<< j0 = 0 := by rw [← hI.bits]; exact hz
  have hng := next_grp hI hrep hz'
  obtain ⟨-, hhi, hg, -, σ', bl, hmid⟩ := hR.seg
  obtain ⟨-, hbm, hnw, -⟩ := blk_live hmid hR.seeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, -⟩ := Args.blk_bounds hnw
  -- the next group's window: `t0`'s control bytes, not yet visited
  have h16 : E.regions[16]? = some (g 78, 16) := by
    show (groupB.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have hb16 : E.base 16 = g 61 + BitVec.ofNat 64 (16 * (G + 1)) := by
    have := hA.m.aliases (.var 75) 16 0 rfl
    simp only [Sym.eval] at this
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    exact hI.next
  have h78 : g 78 = g 61 + BitVec.ofNat 64 (16 * (G + 1)) := by rw [← hb16, Env.base_eq h16]
  have hctrl : CtrlAt E 16 t0 (16 * (G + 1)) :=
    ctrlAt_of hb16 hR.body (by rw [(retainTo_rep hrep v).2.2.2]; simp only [ctrlLen]; omega)
      fun j hj ↦ retainTo_ctrl hrep (by omega) (not_mem_take hI.vis (by omega))
  have hm16 : ((mergeGrpS 16).eval E).toNat % 2 ^ 16 = fullBits t0 (G + 1) :=
    mergeGrp_low16 hrep.shape (by omega) hctrl
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (groupB.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := groupB) rfl hr hb
    rw [List.mem_singleton] at hp
    subst hp
    rw [h78]
    exact Args.blk_ctrl hnw (by omega) (by decide)
  have h75 : (g 75).toNat = (g 61).toNat + 16 * (G + 1) := by
    rw [hI.next]; exact toNat_add_ofNat _ _ (by omega)
  have hleaf : ∀ {S : SState} {st1 : MachineState}, writesWithin S lim0 = true →
      Match E S st1.data → Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 v)
        st1.data := fun hwr hm ↦
    Rt.leaf he hR (fun _ _ ↦ rfl) (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf hwr) hm.df
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hsrc r hr b n hb) hi⟩) wGroupB ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no full bucket in the next group: the one after
    have hm : Match E wGroupB.S0 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + groupB.i) := hpc
    have hz1 : fullBits t0 (G + 1) = 0 := by rw [← hm16]; exact (cond_merge16 hc.1).mpr rfl
    set g' := gOf (σOf groupB groupB wGroupB.S0) E with hg'
    have hid : ∀ j ∈ grpIdx, g' j = g j := gOf_ids (l := grpIdx) sig_gBgB (by decide)
    have e75 : g' 75 = BitVec.ofNat 64 16 + g 75 := by
      rw [hg', gOf_ch sig_gBgB (show σGG.lookup 75 = some nextPtrS from rfl)]
      exact add_W64 _ _
    have e76 : g' 76 = BitVec.ofNat 64 18446744073709550976 + g 76 := by
      rw [hg', gOf_ch sig_gBgB (show σGG.lookup 76 = some nextBaseS from rfl)]
      exact add_W64 _ _
    have e77 : (g' 77).toNat % 2 ^ 16 = fullBits t0 (G + 1) := by
      rw [hg', gOf_ch sig_gBgB (show σGG.lookup 77 = some (mergeGrpS 16) from rfl)]
      exact hm16
    have hI1 := iter_next hI hrep hz' e77 e75 e76 (hid 72 (by decide)) (hid 70 (by decide))
      (hid 71 (by decide))
    have hR1 := (hleaf wr_gBS0 hm).ghosts (fun j hj ↦ hid j (grpIdx_sub0 j hj)) hI1 rfl
    have hB := to_group (B := groupB) (j' := 20) (L := (· = 0#64)) he rfl rfl rfl rfl rfl hA rfl hm hpc edge_gBgB (hbg.keep fun j hj ↦ hid j (grpIdx_keep j hj))
      hR1 (show (g' 77).toNat % 2 ^ 16 = 0 by rw [e77, hz1]) (show g' 26 = 0#64 by rw [hid 26 (by decide)]; exact h26)
      (show g' 78 = g' 75 by
        rw [hg', gOf_ch sig_gBgB (show σGG.lookup 78 = some nextPtrS from rfl),
          gOf_ch sig_gBgB (show σGG.lookup 75 = some nextPtrS from rfl)])
      (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨20, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_B (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    have hng2 := next_grp hI1 hrep (by rw [hz1]; rfl)
    have h75' : (g' 75).toNat = (g 75).toNat + 16 := by
      rw [e75, BitVec.add_comm, toNat_add_ofNat _ _ (by omega)]
    rw [(inner_B g').2.2.2.2.2, (inner_B g).2.2.2.2.2, hid 72 (by decide), h75']
    have := (g' 75).isLt
    omega
  · -- a full bucket in the next group: its first
    have hm : Match E wGroupB.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + bucketB.i) := hpc
    have hnz : fullBits t0 (G + 1) ≠ 0 := fun h ↦
      absurd ((cond_merge16 hc.1).mp (hm16.trans h)) (by decide)
    obtain ⟨b, -, hb16', hbit, hfirst, h79, hend, -⟩ :=
      iter_eval (env := E) (x := mergeGrpS 16) (F := fullBits t0 (G + 1)) (j0 := 0)
        (by rw [hm16]; simp) (by rw [hm16]; exact hnz)
    set g' := gOf (σOf groupB bucketB wGroupB.S1) E with hg'
    have hid : ∀ j ∈ grpIdx, g' j = g j := gOf_ids (l := grpIdx) sig_gBbB (by decide)
    have e75 : g' 75 = BitVec.ofNat 64 16 + g 75 := by
      rw [hg', gOf_ch sig_gBbB (show σGB.lookup 75 = some nextPtrS from rfl)]
      exact add_W64 _ _
    have e76 : g' 76 = nextBaseS.eval E := gOf_ch sig_gBbB (show σGB.lookup 76 = some nextBaseS from rfl)
    have e77 : (g' 77).toNat % 2 ^ 16 = fullBits t0 (G + 1) := by
      rw [hg', gOf_ch sig_gBbB (show σGB.lookup 77 = some (mergeGrpS 16) from rfl)]
      exact hm16
    have hI1 := iter_next hI hrep hz' e77 e75 (e76.trans (add_W64 _ _)) (hid 72 (by decide))
      (hid 70 (by decide)) (hid 71 (by decide))
    have hR1 := (hleaf wr_gBS1 hm).ghosts (fun j hj ↦ hid j (grpIdx_sub0 j hj)) hI1 rfl
    have hcur : RtCur t0 g' (G + 1) 0 v b := cur_of hI1 (Nat.zero_le _) hb16' hbit hfirst (by
      rw [hg', gOf_ch sig_gBbB (show σGB.lookup 79 = some (step79S (mergeGrpS 16)) from rfl)]
      exact h79)
    have e80 : g' 80 = g' 76 - BitVec.ofNat 64 (40 * b) + BitVec.ofNat 64 18446744073709551576 := by
      rw [e76, hg', gOf_ch sig_gBbB (show σGB.lookup 80 = some (bucketWinS nextBaseS (mergeGrpS 16)) from rfl)]
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 nextBaseS
        (.bin .mul .W64 (step79S (mergeGrpS 16)) (.lit 8))).eval E)
          (BitVec.ofNat 64 18446744073709551576) = _
      rw [hend nextBaseS, add_W64]
    have hB := to_bucket (B := bucketB) (j' := 21) (L := (· = 0#64)) he rfl rfl rfl rfl rfl hA rfl hm hpc edge_gBbB (hbg.keep fun j hj ↦ hid j (grpIdx_keep j hj))
      hR1 hcur (show g' 26 = 0#64 by rw [hid 26 (by decide)]; exact h26) e80 (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨21, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_B (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    rw [(inner_B g').2.1, (inner_B g).2.2.2.2.2, hid 72 (by decide)]
    have : (4 : Nat) * 2 ^ 68 = 3 * 2 ^ 68 + 2 ^ 68 := by norm_num
    omega

/-- **Loop B's bucket** (node 21): a seed below `LOW` kept, to the head or, the last bucket,
`Prediction::own`'s call (`rt_own`); else `erase`'s group loads (`eraseB`). -/
theorem bucketB_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hS : ownFrame ≤ c.S)
    (hown : OwnE (A := ProverAsm.Model.Segments.Arg) ρ c.rt (c.S - ownFrame))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 21) bucketB (LoopB (PrB c)) g st) :
    Goal k ρ c 21 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hR, hcur⟩, h26⟩ := hA.p
  set E := bucketB.envAt k g st.data with hE
  have h0 := region0 (B := bucketB) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩ := hR.seg
  have hcc : cc = 0 := by
    have h := hg.c26
    rw [h26] at h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hhi (reg c.m0 .rdx).isLt)] at this
    exact this.symm
  subst hcc
  have hI := hR.iter
  have hrep := hR.rep
  obtain ⟨-, hbm, hnw, hlt63⟩ := blk_live hmid hR.seeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, -⟩ := Args.blk_bounds hnw
  have hil := (of_mem_fullList (List.mem_of_getElem? hcur.nth)).1
  have hmv : (retainTo t0 v).mask = t0.mask := (retainTo_rep hrep v).2.2.2
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) j hj
  -- the bucket's end and its window
  have hend : (bucketEnd 76 79).eval E = g 61 - BitVec.ofNat 64 (640 * G) - BitVec.ofNat 64 (40 * j) := by
    show BinOp.apply .add .W64 (g 76) (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 8)) = _
    rw [hcur.g79, neg5, end_apply, hI.base]
  have hb16 : E.base 16 = HashTable.bucketAt (g 61) 40 (16 * G + j) := by
    have ha := hA.m.aliases (bucketEnd 76 79) 16 40 rfl
    rw [← bwin_eq, ← hend, ha, BitVec.add_assoc,
      show BitVec.ofInt 64 40 + BitVec.ofNat 64 18446744073709551576 = 0#64 by decide,
      BitVec.add_zero]
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (bucketB.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    have hlt := regions_lt16 (B := bucketB) rfl hb
    simp only [List.length_cons, List.length_nil] at hlt
    obtain rfl : r = 16 := by omega
    have h : (bucketB.regions g)[16]? = some (g 80, 40) := by rw [Cut.regions_get]; rfl
    rw [h, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g 80 = E.base 16 from (Env.base_eq h).symm, hb16]
    exact (Args.blk_bucket hnw hil).1
  -- the seed's key
  have hent := hR.body.elems _ (by rw [hmv]; exact hil) (retainTo_fullAt hrep hcur.nth).2
  rw [(retainTo_rep hrep v).2.1, (retainTo_rep hrep v).2.2.1] at hent
  have hk32 : t0.key (16 * G + j) < 2 ^ 32 := by
    have := ProverX64V3Clmul.Pool.Fixups.wordOfN_lt st.data.dmem
      (HashTable.bucketAt (g 61) 40 (16 * G + j)) 4
    rw [hent.1.2] at this
    simpa using this
  have hload : E.load 16 0 4 = BitVec.ofNat 64 (t0.key (16 * G + j)) :=
    load_of hb16 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hent.1)
  have hleaf : ∀ {S : SState} {st1 : MachineState}, writesWithin S lim0 = true →
      Match E S st1.data → Rt c g 0 cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c 0 t0 v)
        st1.data := fun hwr hm ↦
    Rt.leaf he hR (fun _ _ ↦ rfl) (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf hwr) hm.df
  have hleft := hI.left
  have hmore := hI.more
  rw [← items_eq hrep] at hmore
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hsrc r hr b n hb) hi⟩) wBucketB ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- kept, the last bucket: `Prediction::own`
    have hm : Match E wBucketB.S0 st1.data := hm
    have hkeep : keepSeed (t0.key (16 * G + j)) (t0.val (16 * G + j)) = true :=
      decide_eq_true ((cond_key hk32 hload hc.2.1).mpr rfl)
    have hT := retainTo_keep hrep hcur.nth hkeep
    have h1 : g 72 = 1#64 := eq_one_of_sub ((cond_left hc.1).mpr rfl)
    have hlen : v + 1 = t0.fullList.length := by
      rw [h1] at hleft
      rw [← items_eq hrep]
      simp at hleft
      omega
    have hR1 := hleaf wr_bBS0 hm
    have hok := ok_own
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, -, -, hσ, -, hargs, -⟩ := ok_own2
    simp only [Bool.and_eq_true] at hargs
    exact rt_own he hρ hS hown (j := 21) ⟨by decide, by decide⟩ hA rfl rfl rfl hm hpc hok.1.2 hσ
      hargs.1.2 (by rw [Call.F1, retCells_first c t0 _ v]; exact hR1.seg) hR1.pred hR1.spill
      hR1.curs hR1.seeds hrep (cf := (retainTo t0 v).ctrl) (by rw [← hlen, hT]; exact hR1.body)
      (fun _ _ ↦ by rw [← hlen, hT])
      (by rw [← hlen, hT]; exact eq_ofNat hI.growth) (by rw [← hlen, hT]; exact eq_ofNat hI.items)
      (hmid.vecHdr he hhi Call.pv_mem (o := 0) (BitVec.add_zero _).symm (by simp) he.pages)
      (fun r b n hr hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hsrc r hr b n hb) hi⟩)
      (fun a h ↦ (lim_blk rfl hnw hsrc h).imp id (hheap a))
  · -- kept: the head
    have hm : Match E wBucketB.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + headB.i) := hpc
    have hkeep : keepSeed (t0.key (16 * G + j)) (t0.val (16 * G + j)) = true :=
      decide_eq_true ((cond_key hk32 hload hc.2.1).mpr rfl)
    have hT := retainTo_keep hrep hcur.nth hkeep
    have hne : g 72 - 1#64 ≠ 0#64 := fun h ↦ absurd ((cond_left hc.1).mp h) (by decide)
    have h72pos : 2 ≤ (g 72).toNat := by
      by_contra hlt
      have h1 : (g 72).toNat = 1 := by omega
      apply hne
      rw [eq_ofNat h1]
      rfl
    have hmore1 : v + 1 < t0.fullList.length := by rw [← items_eq hrep]; omega
    have h77 : (g 77).toNat % 2 ^ 16 ≠ 0 := fun h0 ↦ by
      have := testBit_shr_shl (fullBits t0 G) j0 j
      rw [← hI.bits, h0] at this
      simp [hcur.ge, hcur.bit] at this
    obtain ⟨b, hb0, -, hbit, hfirst, -, -, hbl⟩ := iter_eval (env := E) (x := .var 77) hI.bits h77
    obtain rfl : b = j := first_eq hb0 hcur.ge hbit hcur.bit hfirst hcur.first
    set g' := gOf (σOf bucketB headB wBucketB.S1) E with hg'
    have hid : ∀ j ∈ rtIdx0 ++ [70, 71, 75, 76], g' j = g j :=
      gOf_ids (l := rtIdx0 ++ [70, 71, 75, 76]) sig_bBhB (by decide)
    have hid0 : ∀ j ∈ rtIdx0, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
    have e72 : g' 72 = g 72 - 1#64 := by
      rw [hg', gOf_ch sig_bBhB (show σBH.lookup 72 = some (.bin .sub .W64 (.var 72) (.lit 1)) from rfl)]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    have e77 : g' 77 = (blsrS (.var 77)).eval E :=
      gOf_ch sig_bBhB (show σBH.lookup 77 = some (blsrS (.var 77)) from rfl)
    have hI1 : Iter t0 (g 61) g' G (b + 1) (v + 1) :=
      iter_after hI hrep hcur hmore1 (by rw [e77]; exact hbl) e72 (hid 75 (by decide))
        (hid 76 (by decide)) (by rw [hid 70 (by decide), hT]; exact hI.items)
        (by rw [hid 71 (by decide), hT]; exact hI.growth)
    have hR1 := (hleaf wr_bBS1 hm).ghosts hid0 hI1 hT
    have h26' : g' 26 = g 26 := hid 26 (by decide)
    have hB : At2 k c.m0 frameSize c.Out (heap c 19) headB (LoopB (Prt c)) g' st1 :=
      rt_next (winB := []) (al := []) (bd := []) rfl rfl rfl rfl rfl hA hm hpc edge_bBhB
        hR1.seg.gh hR1.pred (fresh2_none (by decide)) (fun _ h ↦ nomatch h)
        (fun _ h ↦ nomatch h) hnw hsrc hheap
        ⟨⟨0, cb, sb, t0, G, b + 1, v + 1, by rw [hT]; exact hR1⟩, h26'.trans h26⟩
    have hin : inner 19 g' < inner 21 g := by
      rw [(inner_B g').1, (inner_B g).2.1, e72,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
      have e : ((g 72).toNat - (1#64).toNat) * 2 ^ 80 + 2 ^ 80 = (g 72).toNat * 2 ^ 80 := by
        rw [← Nat.succ_mul]; congr 1; simp; omega
      have : 2 * 2 ^ 68 < 2 ^ 80 := by norm_num
      omega
    exact .done _ (.inr ⟨19, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_B (by decide) (by decide)) h26' hin⟩)
  · -- dropped: `erase`
    have hm : Match E wBucketB.S2 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + eraseB.i) := hpc
    have hdrop : keepSeed (t0.key (16 * G + j)) (t0.val (16 * G + j)) = false := by
      have := (cond_key hk32 hload hc.1)
      unfold keepSeed
      exact decide_eq_false fun h ↦ absurd (this.mp h) (by decide)
    set g' := gOf (σOf bucketB eraseB wBucketB.S2) E with hg'
    have hid : ∀ j ∈ rtIdx ++ [26, 79], g' j = g j :=
      gOf_ids (l := rtIdx ++ [26, 79]) sig_bBeB (by decide)
    have hid' : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
    have hR1 := Rt.leaf he hR hid' (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf wr_bBS2)
      hm.df
    obtain ⟨-, -, hg1, -, σ1, bl1, hmid1⟩ := hR1.seg
    have h61 : g' 61 = g 61 := hid' 61 (by decide)
    have hbend : bendS.eval E = E.vars 61 - BitVec.ofNat 64 (40 * (16 * G + j)) := by
      show (bucketEnd 76 79).eval E = _
      rw [hend, BitVec.sub_sub, ← BitVec.ofNat_add,
        show 640 * G + 40 * j = 40 * (16 * G + j) by ring]
      rfl
    have hi63 : 40 * (16 * G + j) < 2 ^ 63 := by
      simp only [cellTableBlock] at hlt63; omega
    obtain ⟨n, hn⟩ := hrep.pow2
    have hn64 : n ≤ 64 := by
      by_contra h
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 65 ≤ n by omega)
      simp only [cellTableBlock] at hlt63
      omega
    have e88 : g' 88 = BitVec.ofNat 64 (16 * G + j) := by
      rw [hg', gOf_ch sig_bBeB (show (σE bendS).lookup 88 = some (idxS bendS) from rfl)]
      exact idx_eval hi63 hbend
    have e89 : g' 89 = BitVec.ofNat 64 (RawTable.beforeOf t0.mask (16 * G + j)) := by
      rw [hg', gOf_ch sig_bBeB (show (σE bendS).lookup 89 = some (beforeS bendS) from rfl)]
      exact before_eval hi63 hbend hn hn64 hR.seeds.mask
    have e94 : g' 94 = g 61 + BitVec.ofNat 64 (RawTable.beforeOf t0.mask (16 * G + j)) := by
      rw [hg', gOf_ch sig_bBeB
        (show (σE bendS).lookup 94 = some (.bin .add .W64 (.var 61) (beforeS bendS)) from rfl)]
      show BinOp.apply .add .W64 (g 61) ((beforeS bendS).eval E) = _
      rw [before_eval hi63 hbend hn hn64 hR.seeds.mask, add_W64]
    have e95 : g' 95 = g 61 + BitVec.ofNat 64 (16 * G + j) := by
      rw [hg', gOf_ch sig_bBeB
        (show (σE bendS).lookup 95 = some (.bin .add .W64 (.var 61) (idxS bendS)) from rfl)]
      show BinOp.apply .add .W64 (g 61) ((idxS bendS).eval E) = _
      rw [idx_eval hi63 hbend, add_W64]
    have hbef := beforeOf_le t0.mask (16 * G + j)
    have hbg' : BaseG c g' := hbg.keep fun j hj ↦ hid' j (keepIdx_sub j hj)
    have h16 : (eraseB.regions g')[16]? = some (g' 94, 16) := by rw [Cut.regions_get]; rfl
    have h17 : (eraseB.regions g')[17]? = some (g' 95, 16) := by rw [Cut.regions_get]; rfl
    have h26' : g' 26 = g 26 := hid 26 (by decide)
    have hB : At2 k c.m0 frameSize c.Out (heap c 22) eraseB (LoopB (PrE c)) g' st1 := by
      refine rt_next (winB := [(94, 16), (95, 16)])
        (al := [(.bin .add .W64 (.var 61) (.var 89), 16, 0),
          (.bin .add .W64 (.var 61) (.var 88), 17, 0)]) (bd := [])
        rfl rfl rfl rfl rfl hA hm hpc edge_bBeB hg1 hR1.pred
        (fresh_blk he rfl hbg' hg1 hhi hmid1.rt hbm
          (fun p hp ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · refine ⟨by decide, ?_⟩
              show Within (g' 94) 16 _
              rw [e94]
              exact Args.blk_ctrl hnw (by omega) (by decide)
            · refine ⟨by decide, ?_⟩
              show Within (g' 95) 16 _
              rw [e95]
              exact Args.blk_ctrl hnw (by omega) (by decide))
          (by decide) (by decide))
        (fun q hq ↦ ?_) (fun _ h ↦ nomatch h) hnw hsrc hheap
        ⟨⟨0, cb, sb, t0, G, j0, v, j, hR1, hcur.congr (hid 79 (by decide)),
          ⟨e88, e89, hdrop⟩⟩, h26'.trans h26⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (g' 61) (g' 89) =
          (eraseB.envAt k g' st1.data).base 16 + BitVec.ofInt 64 0
        rw [Env.base_eq h16, e94, h61, e89, add_W64, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero]
      · show BinOp.apply .add .W64 (g' 61) (g' 88) =
          (eraseB.envAt k g' st1.data).base 17 + BitVec.ofInt 64 0
        rw [Env.base_eq h17, e95, h61, e88, add_W64, show BitVec.ofInt 64 0 = 0#64 from rfl,
          BitVec.add_zero]
    have hin : inner 22 g' < inner 21 g := by
      rw [(inner_B g').2.2.1, (inner_B g).2.1, hid' 72 (by decide)]
      exact Nat.add_lt_add_left (by norm_num) _
    exact .done _ (.inr ⟨22, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_B (by decide) (by decide)) h26' hin⟩)

/-- **`erase`'s group loads** (node 22): the group before bucket `i` (region 16) and the group at
it (17) give the byte `erase` writes (ghost 92) and the `growth_left` after (93), to the control
byte's store (`delB`). -/
theorem eraseB_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 22) eraseB (LoopB (PrE c)) g st) :
    Goal k ρ c 22 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hR, hcur, her⟩, h26⟩ := hA.p
  set E := eraseB.envAt k g st.data with hE
  have h0 := region0 (B := eraseB) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hlo, hhi, hg, -, σ', bl, hmid⟩ := hR.seg
  obtain ⟨-, hbm, hnw, hlt63⟩ := blk_live hmid hR.seeds.blk (hR.iter.items_ne hR.rep)
  obtain ⟨b1, b2, -⟩ := Args.blk_bounds hnw
  obtain ⟨hil, -⟩ := of_mem_fullList (List.mem_of_getElem? hcur.nth)
  have hmv : (retainTo t0 v).mask = t0.mask := (retainTo_rep hR.rep v).2.2.2
  have hbef := beforeOf_le t0.mask (16 * G + j)
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) j hj
  -- the two groups' windows, at the control bytes
  have hb16 : E.base 16 = g 61 + BitVec.ofNat 64 (RawTable.beforeOf t0.mask (16 * G + j)) := by
    have := hA.m.aliases (.bin .add .W64 (.var 61) (.var 89)) 16 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this, show E.vars 89 = g 89 from rfl, her.before]
    rfl
  have hb17 : E.base 17 = g 61 + BitVec.ofNat 64 (16 * G + j) := by
    have := hA.m.aliases (.bin .add .W64 (.var 61) (.var 88)) 17 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this, show E.vars 88 = g 88 from rfl, her.idx]
    rfl
  have hc16 : CtrlAt E 16 (retainTo t0 v) (RawTable.beforeOf (retainTo t0 v).mask (16 * G + j)) :=
    ctrlAt_of (by rw [hmv]; exact hb16) hR.body (by simp only [ctrlLen, hmv]; omega)
      fun _ _ ↦ rfl
  have hc17 : CtrlAt E 17 (retainTo t0 v) (16 * G + j) :=
    ctrlAt_of hb17 hR.body (by simp only [ctrlLen, hmv]; omega) fun _ _ ↦ rfl
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (eraseB.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    have hlt := regions_lt16 (B := eraseB) rfl hb
    simp only [List.length_cons, List.length_nil] at hlt
    rcases (by omega : r = 16 ∨ r = 17) with rfl | rfl
    · have h : (eraseB.regions g)[16]? = some (g 94, 16) := by rw [Cut.regions_get]; rfl
      rw [h, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show g 94 = E.base 16 from (Env.base_eq h).symm, hb16]
      exact Args.blk_ctrl hnw (by omega) (by decide)
    · have h : (eraseB.regions g)[17]? = some (g 95, 16) := by rw [Cut.regions_get]; rfl
      rw [h, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show g 95 = E.base 17 from (Env.base_eq h).symm, hb17]
      exact Args.blk_ctrl hnw (by omega) (by decide)
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hsrc r hr b n hb) hi⟩) wEraseB ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wEraseB.S0 st1.data := hm
  have hpc : st1.pc = Host.addrOf (k + delB.i) := hpc
  set g' := gOf (σOf eraseB delB wEraseB.S0) E with hg'
  have hid : ∀ j ∈ rtIdx ++ [26, 79, 88, 89], g' j = g j := fun j hj ↦
    gOf_id sig_eBdB (Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp (show (rtIdx ++ [26, 79, 88, 89]).all
        (fun j ↦ (σED.lookup j).isNone) = true by decide) j hj))
  have hid' : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hR1 := Rt.leaf he hR hid' (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf wr_eBS0) hm.df
  -- the byte `erase` writes and the `growth_left` after
  have hdel : RtDel t0 g' v (16 * G + j) := by
    refine ⟨?_, ?_⟩
    · rw [hg', gOf_ch sig_eBdB (show σED.lookup 92 = some (ctrlS 16 17) from rfl)]
      exact ctrl_eval hc16 hc17
    · rw [hg', gOf_ch sig_eBdB (show σED.lookup 93 = some (growS 16 17 (.var 71)) from rfl),
        grow_eval _ hc16 hc17]
      have h71 : (g 71).toNat = (retainTo t0 v).growth := hR.iter.growth
      obtain ⟨⟨m', hr'⟩, -⟩ := retainTo_rep hR.rep v
      have hgl := (growth_items_le hr').1
      rw [hmv] at hgl
      simp only [Sym.eval, RawTable.erase]
      cases (retainTo t0 v).eraseDel (16 * G + j)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.toNat_add, show E.vars 71 = g 71 from rfl, h71]
        simp only [BitVec.toNat_ofNat]
        omega
      · exact h71
  have hbg' : BaseG c g' := hbg.keep fun j hj ↦ hid' j (by
    simp only [rtIdx, List.mem_append]; exact .inl hj)
  obtain ⟨-, -, hg1, -, σ1, bl1, hmid1⟩ := hR1.seg
  have h61 : g' 61 = g 61 := hid' 61 (by decide)
  have e96 : g' 96 = g 61 + BitVec.ofNat 64 (16 * G + j) := by
    rw [hg', gOf_ch sig_eBdB
      (show σED.lookup 96 = some (.bin .add .W64 (.var 61) (.var 88)) from rfl)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.vars 88 = g 88 from rfl, her.idx]
    rfl
  have h16 : (delB.regions g')[16]? = some (g' 96, 1) := by rw [Cut.regions_get]; rfl
  have hB : At2 k c.m0 frameSize c.Out (heap c 23) delB (LoopB (PrD c)) g' st1 := by
    refine rt_next (winB := [(96, 1)]) (al := [(.bin .add .W64 (.var 61) (.var 88), 16, 0)])
      (bd := []) rfl rfl rfl rfl rfl hA hm hpc edge_eBdB hg1 hR1.pred
      (fresh_blk he rfl hbg' hg1 hhi hmid1.rt hbm
        (fun p hp ↦ by
          rw [List.mem_singleton] at hp
          subst hp
          refine ⟨by decide, ?_⟩
          show Within (g' 96) 1 _
          rw [e96]
          exact Args.blk_ctrl hnw (by omega) (by decide))
        (fun t ht ↦ by
          simp only [List.length_cons, List.length_nil] at ht
          obtain rfl : t = 0 := by omega
          decide)
        fun _ _ _ ↦ rfl)
      (fun q hq ↦ ?_) (fun _ h ↦ nomatch h) hnw hsrc hheap
      ⟨⟨cc, cb, sb, t0, G, j0, v, j, hR1, hcur.congr (hid 79 (by decide)),
        her.congr (hid 88 (by decide)) (hid 89 (by decide)), hdel⟩,
        (hid 26 (by decide)).trans h26⟩
    rw [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 61) (g' 88) =
      (delB.envAt k g' st1.data).base 16 + BitVec.ofInt 64 0
    rw [Env.base_eq h16, e96, h61, hid 88 (by decide), her.idx,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h26' : g' 26 = g 26 := hid 26 (by simp)
  have hin : inner 23 g' < inner 22 g := by
    rw [(inner_B g').2.2.2.1, (inner_B g).2.2.1, hid 72 (by simp [rtIdx])]
    exact Nat.add_lt_add_left (by norm_num) _
  exact .done _ (.inr ⟨23, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
    (by simp [phOf]) h26' hin⟩)


/-- **The bucket's control byte** (node 23): written, to its mirror (`mirB`). -/
theorem delB_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 23) delB (LoopB (PrD c)) g st) :
    Goal k ρ c 23 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt, hcur, her, hdel⟩, h26⟩ := hA.p
  have hrt0 := hrt
  obtain ⟨⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, -, -, -, hseeds, hrep, hI, hbody, -⟩ := hrt0
  set E := delB.envAt k g st.data with hE
  set i := 16 * G + j with hi
  have h0 := region0 (B := delB) rfl hA
  obtain ⟨hsb, hbm, hnw, hlt63⟩ := blk_live hmid hseeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  obtain ⟨hil, -⟩ := retainTo_fullAt hrep hcur.nth
  have hbl : RawTable.beforeOf t0.mask i ≤ t0.mask :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have h16 : E.regions[16]? = some (g 96, 1) := by
    show (delB.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have hb16 : g 96 = g 61 + BitVec.ofNat 64 i := by
    have ha := hA.m.aliases (.bin .add .W64 (.var 61) (.var 88)) 16 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ha
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq h16] at ha
    rw [← ha]
    show g 61 + g 88 = _
    rw [her.idx]
  have hwin : ∀ r, 16 ≤ r → ∀ b n, (delB.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := delB) rfl hr hb
    simp only [List.mem_singleton] at hp
    subst hp
    rw [hb16]; exact Args.blk_ctrl hnw (by omega) (by decide)
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) t ht
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hwin r hr b n hb) hi⟩) wDelB ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _hc, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wDelB.S0 st1.data := hm
  have hpc : st1.pc = Host.addrOf (k + mirB.i) := hpc
  have hs : SameOutside st.data.dmem st1.data.dmem fun a ↦
      InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 i :=
    (hm.sameOutside_within hA.wf wr_dBS0).mono fun a ha ↦ .inr (by rw [← hb16]; exact inLim_one h16 ha)
  have hu : st1.data.dmem.get? (g 61 + BitVec.ofNat 64 i) = some ((retainTo t0 v).eraseCtrl i) := by
    have := hm.mem 16 (g 96) 1 h16 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [← hb16, this, ok_retainLeaves.2.2.2.2.1]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (g 92)) 0) = _
    rw [byteOf_trunc8 hdel.byte]
  set g' := gOf (σOf delB mirB wDelB.S0) E with hg'
  have cid : ∀ j ∈ rtIdx ++ [79, 88, 89, 92, 93], σDM.lookup j = none := by decide
  have hid : ∀ j ∈ rtIdx ++ [79, 88, 89, 92, 93], g' j = g j := fun j hj ↦
    gOf_id sig_dBmB (cid j hj)
  have hidR : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hrt1 := Rt.write1 he hrt hidR (hm.kept_ro hA.wf) h0 (p := i) (by omega) hs hu hm.df
  obtain ⟨-, -, hg1, -, σ1, bl1, hmid1⟩ := hrt1.seg
  have g97 : g' 97 = g 61 + BitVec.ofNat 64 (RawTable.beforeOf t0.mask i + 16) := by
    rw [hg', gOf_ch sig_dBmB rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show g 61 + g 89 + BitVec.ofNat 64 16 = _
    rw [her.before, addr_add]
  have hbg : BaseG c g' := (base_of rfl rfl he hA).keep fun j hj ↦
    hidR j (List.mem_append_left _ hj)
  have hfr : Fresh2 c.m0 st1.data c.Out mirB g' 16 :=
    fresh_blk he rfl hbg hg1 hhi hmid1.rt hbm (by
      simp only [List.mem_singleton]
      rintro p rfl
      exact ⟨by decide, by rw [g97]; exact Args.blk_ctrl hnw (by omega) (by decide)⟩)
      (by decide) (fun _ _ _ ↦ rfl)
  have hB := rt_next (A := delB) (B := mirB) (winB := [(97, 1)])
    (al := [(.bin .add .W64 (.var 61) (.var 89), 16, -16)]) (bd := []) (j' := 24)
    (P' := LoopB (PrM c)) rfl rfl rfl rfl rfl hA hm hpc edge_dBmB hg1 hrt1.pred hfr
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx
      subst hx
      show g' 61 + g' 89 = _
      rw [Env.base_eq (show (mirB.regions g')[16]? = some (g' 97, 1) by
        rw [Cut.regions_get]; rfl), hid 61 (by decide), hid 89 (by decide), g97, her.before,
        ← addr_add, BitVec.add_assoc,
        show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 from rfl, BitVec.add_zero])
    (fun _ h ↦ nomatch h) hnw hwin hheap
    ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt1,
      ⟨hcur.ge, hcur.lt, hcur.bit, hcur.first, hcur.nth, (hid 79 (by decide)).trans hcur.g79⟩,
      ⟨(hid 88 (by decide)).trans her.idx, (hid 89 (by decide)).trans her.before,
        her.drop⟩,
      ⟨(congrArg (BitVec.setWidth 8) (hid 92 (by decide))).trans hdel.byte,
        (congrArg BitVec.toNat (hid 93 (by decide))).trans hdel.growth⟩⟩,
      (hid 26 (by decide)).trans h26⟩
  exact .done _ (.inr ⟨24, g', hB, μ_inner (j := 23) (j' := 24) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hid 26 (by decide)) (by
      rw [(inner_B g').2.2.2.2.1, (inner_B g).2.2.2.1, hid 72 (by decide)]
      have : (2 : Nat) ^ 68 > 0 := Nat.two_pow_pos _
      generalize (2 : Nat) ^ 68 = B at *
      omega)⟩)

/-- **The mirror's byte** (node 24): written, bucket `i` erased (`retainTo t0 (v + 1)`); to the
head with the iterator past it, or after the last full bucket to `Prediction::own`. -/
theorem mirB_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hS : ownFrame ≤ c.S)
    (hown : OwnE (A := ProverAsm.Model.Segments.Arg) ρ c.rt (c.S - ownFrame))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 24) mirB (LoopB (PrM c)) g st) :
    Goal k ρ c 24 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hrt, hcur, her, hdel⟩, h26⟩ := hA.p
  have hrt0 := hrt
  obtain ⟨⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hsp, hcurs, hseeds, hrep, hI, hbody, -⟩ := hrt0
  set E := mirB.envAt k g st.data with hE
  set i := 16 * G + j with hi
  have h0 := region0 (B := mirB) rfl hA
  obtain ⟨hsb, hbm, hnw, hlt63⟩ := blk_live hmid hseeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  have hmask63 : t0.mask < 2 ^ 63 := by simp only [cellTableBlock] at hlt63; omega
  obtain ⟨hil, -⟩ := retainTo_fullAt hrep hcur.nth
  obtain ⟨⟨m', hrep'⟩, hkey', hval', hmv⟩ := retainTo_rep hrep v
  have hbl : RawTable.beforeOf t0.mask i ≤ t0.mask :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  set p := RawTable.beforeOf t0.mask i + 16 with hpdef
  have h16 : E.regions[16]? = some (g 97, 1) := by
    show (mirB.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have hb16 : g 97 = g 61 + BitVec.ofNat 64 p := by
    have ha := hA.m.aliases (.bin .add .W64 (.var 61) (.var 89)) 16 (-16) rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ha
    rw [Env.base_eq h16] at ha
    have e : g 97 = (g 97 + BitVec.ofInt 64 (-16)) + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc, show BitVec.ofInt 64 (-16) + BitVec.ofNat 64 16 = 0#64 from rfl,
        BitVec.add_zero]
    rw [e, ← ha]
    show g 61 + g 89 + _ = _
    rw [her.before, addr_add]
  have hwinW : ∀ r, 16 ≤ r → ∀ b n, (mirB.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨q, hq, rfl, rfl⟩ := win_of (B := mirB) rfl hr hb
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hb16]; exact Args.blk_ctrl hnw (by omega) (by decide)
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) t ht
  -- the table after the bucket: `retainTo t0 (v + 1)`, `erase i`
  have hstep : retainTo t0 (v + 1) = (retainTo t0 v).erase i := by
    rw [retainTo_succ hcur.nth]
    unfold retainStep
    rw [hkey', hval', her.drop]
    rfl
  have hmp : RawTable.beforeOf (retainTo t0 v).mask i + 16 = p := by rw [hmv]
  -- after either leaf: the mirror's byte written, the body `retainTo t0 (v + 1)`'s
  have after : ∀ {st1 : MachineState}, Kept st.data.dmem st1.data.dmem →
      st1.data.df = st.data.df →
      SameOutside st.data.dmem st1.data.dmem
        (fun a ↦ InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 p) →
      st1.data.dmem.get? (g 61 + BitVec.ofNat 64 p) = some ((retainTo t0 v).eraseCtrl i) →
      Rt c g cc cb sb t0 G j0 v (Function.update (Function.update (retainTo t0 v).ctrl i
          ((retainTo t0 v).eraseCtrl i)) p ((retainTo t0 v).eraseCtrl i))
        (retCells c cc t0 (v + 1)) st1.data ∧
      BodyAt st1.data.dmem (g 61) (retainTo t0 (v + 1)) (retainTo t0 (v + 1)).ctrl := by
    intro st1 hk hdf1 hs hu
    have h1 := Rt.write1 he hrt (fun _ _ ↦ rfl) hk h0 (p := p) (by omega) hs hu hdf1
    refine ⟨h1, ?_⟩
    have hb := h1.body
    rw [← hmp] at hb
    rw [hstep]
    exact body_erase hb
  have hbyte : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data →
      findWrite 16 0 S.mem = some (.un .trunc .W8 (.var 92), 0) →
      st1.data.dmem.get? (g 61 + BitVec.ofNat 64 p) = some ((retainTo t0 v).eraseCtrl i) := by
    intro S st1 hm hf
    have := hm.mem 16 (g 97) 1 h16 0 (by decide)
    rw [BitVec.add_zero, hb16] at this
    rw [this]
    unfold memByte
    rw [hf]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (g 92)) 0) = _
    rw [byteOf_trunc8 hdel.byte]
  -- the buckets left: ghost 72, `items - v`
  have hL := items_eq hrep
  have hleft := hI.left
  have hmore := hI.more
  have h72pos : 1 ≤ (g 72).toNat := by omega
  have hsub72 : (Sym.bin .sub .W64 (.var 72) (.lit 1)).eval E = g 72 - 1#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
  have h72sub : (g 72 - 1#64).toNat = (g 72).toNat - 1 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h72pos)
  have hcond : ∀ {bb : Bool},
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 72) (.lit 1)) (.lit 0)).eval E = bb →
      (v + 1 = t0.fullList.length ↔ bb = true) := fun h ↦ by
    rw [← cond_eqf h, hsub72]
    show _ ↔ g 72 - 1#64 = BitVec.ofNat 64 0
    rw [← BitVec.toNat_inj, h72sub, BitVec.toNat_ofNat]
    omega
  have hgr' := (growth_items_le (retainTo_rep hrep (v + 1)).1.choose_spec).1
  have hmv1 : (retainTo t0 (v + 1)).mask = t0.mask := (retainTo_rep hrep (v + 1)).2.2.2
  have hipos := retainTo_items_pos hrep hcur.nth
  have h70 := hI.items
  have hsub70 : (Sym.bin .sub .W64 (.var 70) (.lit 1)).eval E = g 70 - 1#64 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
  have h70sub : (g 70 - 1#64).toNat = (retainTo t0 (v + 1)).items := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 1 ≤ _; omega), h70, hstep,
      RawTable.erase_items]
    rfl
  have h93 : (g 93).toNat = (retainTo t0 (v + 1)).growth := by rw [hstep]; exact hdel.growth
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hwinW r hr b n hb) hi⟩) wMirB ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the last full bucket: `Prediction::own`
    have hm : Match E wMirB.S0 st1.data := hm
    have hlen : v + 1 = t0.fullList.length := (hcond hc.1).mpr rfl
    have hs : SameOutside st.data.dmem st1.data.dmem
        (fun a ↦ InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 p) :=
      (hm.sameOutside_within hA.wf wr_mBS0).mono fun a ha ↦ by
        change InLim E (lim0 ++ [(16, 0, 1)]) a at ha
        rw [inLim_append] at ha
        rcases ha with ha | ha
        · exact .inl ha
        · exact .inr (by rw [← hb16]; exact inLim_one h16 ha)
    have hf : findWrite 16 0 wMirB.S0.mem = some (.un .trunc .W8 (.var 92), 0) := by
      rw [← findWrite_filter (fun w ↦ w.r == 16) _ fun w _ hw h ↦ by
        rw [h.1] at hw; exact absurd hw (by decide), mem_mBS0]
      rfl
    obtain ⟨hrtA, hbodyA⟩ := after (hm.kept_ro hA.wf) hm.df hs (hbyte hm hf)
    have hok : callEdge mirB postOwn wMirB.S0 [] ownRes ownLim = true := by
      have := ok_own; simp only [Bool.and_eq_true] at this; exact of_decide_eq_true this.2
    have hargs : ownArgs wMirB.S0 = true := by
      have := ok_own2.2.2.2.2.2.1; simp only [Bool.and_eq_true] at this; exact this.2
    have hseg : InSeg c g cc (sb ++ cb) (c.F1 cc t0) st1.data := by
      show InSeg c g cc (sb ++ cb) (retCells c cc t0 t0.fullList.length) st1.data
      rw [← hlen]; exact hrtA.seg
    rw [hlen] at hbodyA hgr' h93 h70sub hmv1
    exact rt_own he hρ hS hown (j := 24) ⟨by decide, by decide⟩ hA rfl rfl rfl hm hpc hok
      ok_own2.2.2.2.2.1 hargs hseg hrtA.pred hrtA.spill hrtA.curs hrtA.seeds hrep hbodyA
      (fun _ _ ↦ rfl)
      (by
        apply BitVec.eq_of_toNat_eq
        show (g 93).toNat = _
        rw [h93, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hmv1] at hgr'; omega)])
      (by
        apply BitVec.eq_of_toNat_eq
        rw [hsub70, h70sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have := (growth_items_le (retainTo_rep hrep t0.fullList.length).1.choose_spec).2
          rw [(retainTo_rep hrep t0.fullList.length).2.2.2] at this; omega)])
      (hmid.vecHdr he hhi Call.pv_mem (o := 0) (BitVec.add_zero _).symm (by simp) he.pages)
      (fun r b n hr hb ↦ ⟨_, hbm, fun o ho ↦ Args.within_inRange hnw (hwinW r hr b n hb) ho⟩)
      (fun a ha ↦ lim_win rfl (R := c.fr.Heapish) (fun r hr b n hb o ho ↦
        hheap _ (Args.within_inRange hnw (hwinW r hr b n hb) ho)) ha)
  · -- a full bucket left: the head
    have hm : Match E wMirB.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + headB.i) := hpc
    have hmore1 : v + 1 < t0.fullList.length := by
      have := (hcond hc.1).not.mpr (by decide)
      omega
    have hs : SameOutside st.data.dmem st1.data.dmem
        (fun a ↦ InLim E lim0 a ∨ a = g 61 + BitVec.ofNat 64 p) :=
      (hm.sameOutside_within hA.wf wr_mBS1).mono fun a ha ↦
        .inr (by rw [← hb16]; exact inLim_one h16 ha)
    have hf : findWrite 16 0 wMirB.S1.mem = some (.un .trunc .W8 (.var 92), 0) := by
      rw [ok_retainLeaves.2.2.2.2.2.1]; rfl
    obtain ⟨hrtA, hbodyA⟩ := after (hm.kept_ro hA.wf) hm.df hs (hbyte hm hf)
    set g' := gOf (σOf mirB headB wMirB.S1) E with hg'
    have cid : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74,
        75, 76], σMH.lookup j = none := by decide
    have hid : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74,
        75, 76], g' j = g j := fun j hj ↦ gOf_id sig_mBhB (cid j hj)
    -- the iterator past the bucket
    have h0b : (g 77).toNat % 2 ^ 16 ≠ 0 := by
      rw [hI.bits]
      intro h
      have := testBit_shr_shl (fullBits t0 G) j0 j
      rw [h, Nat.zero_testBit, hcur.bit] at this
      simp [hcur.ge] at this
    obtain ⟨b, hb0, hb16', hbit, hfirst, -, -, hblsr⟩ :=
      iter_eval (env := E) (x := .var 77) hI.bits h0b
    have hbj : b = j := by
      rcases Nat.lt_trichotomy b j with h | h | h
      · have := hcur.first b hb0 h; rw [hbit] at this; cases this
      · exact h
      · have := hfirst j hcur.ge h; rw [hcur.bit] at this; cases this
    subst hbj
    have hI1 : Iter t0 (g 61) g' G (b + 1) (v + 1) :=
      iter_after hI hrep hcur hmore1 (by rw [hg', gOf_ch sig_mBhB rfl]; exact hblsr)
        (by rw [hg', gOf_ch sig_mBhB rfl]; exact hsub72) (hid 75 (by decide)) (hid 76 (by decide))
        (by rw [hg', gOf_ch sig_mBhB rfl, hsub70]; exact h70sub)
        (by rw [hg', gOf_ch sig_mBhB rfl]; exact h93)
    have hsub : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74],
        j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74, 75, 76] := by
      intro j hj
      simp only [List.mem_append] at hj ⊢
      rcases hj with hj | hj
      · exact .inl hj
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
        omega
    have hrtN := hrtA.reiter (fun j hj ↦ hid j (hsub j hj)) hI1 hbodyA
    have h26' : g' 26 = g 26 := hid 26 (by decide)
    have hB := rt_next (A := mirB) (B := headB) (winB := []) (al := []) (bd := []) (j' := 19)
      (P' := LoopB (Prt c)) rfl rfl rfl rfl rfl hA hm hpc edge_mBhB hrtN.seg.gh hrtN.pred
      (fresh2_none (by decide)) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) hnw hwinW hheap
      ⟨⟨cc, cb, sb, t0, G, b + 1, v + 1, hrtN⟩, h26'.trans h26⟩
    have e72 : (g' 72).toNat + 1 = (g 72).toNat := by
      rw [hg', gOf_ch sig_mBhB rfl, hsub72, h72sub]; omega
    exact .done _ (.inr ⟨19, g', hB, μ_inner (j := 24) (j' := 19) (by decide) (by decide) (by decide) (by decide) (by decide)
      h26' (by
        rw [(inner_B g').1, (inner_B g).2.2.2.2.1, ← e72, Nat.add_mul]
        have : 5 * 2 ^ 68 < 2 ^ 80 := by norm_num
        generalize (2 : Nat) ^ 68 = B at *
        generalize (2 : Nat) ^ 80 = A at *
        omega)⟩)

end

end

#guard_axioms headB_step
#guard_axioms groupB_step
#guard_axioms bucketB_step
#guard_axioms eraseB_step
#guard_axioms delB_step
#guard_axioms mirB_step

end ProverX64V3Clmul.Execute.SegRun.Worker
