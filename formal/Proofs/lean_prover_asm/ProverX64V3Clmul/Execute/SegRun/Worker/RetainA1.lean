module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainEdge
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainOwn

/-!
# The segment worker (x86-64): loop A's iterator (nodes 11 to 14)

The `retain` loop of a segment but the first (`LoopA`), from its head to the page's slot:

- `headA_step` (node 11): a full bucket left in the group, to it (`bucketA`); else the next group
  (`groupA`);
- `groupA_step` (node 12): the next group's load; no full bucket in it, the one after (`groupA`);
  else its first (`bucketA`);
- `bucketA_step` (node 13): a seed below `LOW` kept, to the head or, the last bucket,
  `Prediction::own`'s call (`rt_own`); else its page checked (a stop past the pages) and its slot
  (`slotA`);
- `slotA_step` (node 14): the page's pointer, to the seed's copy (`copyA`).

The edges into `bucketA` and `groupA` are `RetainEdge`'s `to_bucket` and `to_group`.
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

/-! ## The bucket's facts -/

section
variable {t0 : RawTable Nat Cell} {ctrl : BitVec 64} {g : Nat → BitVec 64} {G j0 v j : Nat}

/-- **The first full bucket from `j0` is unique**: the iterator's `tzcnt` is the cursor's `j`. -/
private theorem first_unique {F b : Nat} (hb0 : j0 ≤ b) (hbit : F.testBit b = true)
    (hfirst : ∀ j', j0 ≤ j' → j' < b → F.testBit j' = false) (hj0 : j0 ≤ j)
    (hjbit : F.testBit j = true) (hjfirst : ∀ j', j0 ≤ j' → j' < j → F.testBit j' = false) :
    b = j := by
  rcases Nat.lt_trichotomy b j with h | h | h
  · rw [hjfirst b hb0 h] at hbit; cases hbit
  · exact h
  · rw [hfirst j hj0 h] at hjbit; cases hjbit

/-- The iterator's mask has the cursor's bit: not zero. -/
private theorem bits_ne (hI : Iter t0 ctrl g G j0 v) (hc : RtCur t0 g G j0 v j) :
    (g 77).toNat % 2 ^ 16 ≠ 0 := by
  rw [hI.bits]
  intro h0
  have := testBit_shr_shl (fullBits t0 G) j0 j
  rw [h0, hc.bit, Nat.zero_testBit] at this
  simp [hc.ge] at this

/-- **A seed kept**: `retain`'s table after the bucket is as before. -/
private theorem retainTo_keep {m : Nat → Option Cell} (hr : t0.Rep foldHash m) {i : Nat}
    (h : t0.fullList[v]? = some i) (hk : t0.key i < ProverAsm.Model.Segments.low) :
    retainTo t0 (v + 1) = retainTo t0 v := by
  obtain ⟨-, hkey, hval, -⟩ := retainTo_rep hr v
  rw [retainTo_succ h]
  unfold retainStep
  rw [hkey, hval]
  simp [keepSeed, hk]

end

/-- A word's toNat from its value. -/
private theorem wordAt_lt4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) :
    v < 2 ^ 32 := by
  rw [← h.2]
  exact digitSum_lt _ (fun _ ↦ UInt8.toNat_lt _) 4

private theorem sub_W64 (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **`cmp`; `jb` on 64 bits**. -/
private theorem cond_ult64 [Kraken.Labels] {E : Env} {x y : Sym} {bb : Bool}
    (h : (SBool.cmp .ult .W64 x y).eval E = bb) :
    (x.eval E).toNat < (y.eval E).toNat ↔ bb = true := by
  subst h
  simp [SBool.eval, CmpOp.apply, BitVec.ult]

/-- **The seed's page**: `key >> 16` on 32 bits, the key below `2 ^ 32`. -/
private theorem shr16_eval {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    BinOp.apply .shr .W32 x (BitVec.ofNat 64 16) = BitVec.ofNat 64 (x.toNat / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, shiftCount, shiftMask]
  simp [BitVec.toNat_ushiftRight, pageCells, Nat.shiftRight_eq_div_pow]
  omega

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **Loop A's head** (node 11): a full bucket left in the group, to it (`bucketA`); else the next
group (`groupA`). -/
theorem headA_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 11) headA (LoopA (Prt c)) g st) :
    Goal k c 11 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, hR⟩, h26⟩ := hA.p
  set E := headA.envAt k g st.data with hE
  have h0 := region0 (B := headA) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (headA.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦
    absurd (regions_lt16 (B := headA) rfl hb) (by simp only [List.length_nil]; omega)
  -- the loop's facts after either leaf, which writes only the frame
  have hleaf : ∀ {S : SState} {st1 : MachineState}, writesWithin S lim0 = true →
      Match E S st1.data → Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 v)
        st1.data := fun hwr hm ↦
    Rt.leaf he hR (fun _ _ ↦ rfl) (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf hwr) hm.df
  refine At2.walk hp hA wHeadA ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- a full bucket left in the group
    have hm : Match E wHeadA.S0 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + bucketA.i) := hpc
    have h77 : (g 77).toNat % 2 ^ 16 ≠ 0 := (cond_ne16 hc.1).mpr rfl
    obtain ⟨b, hb0, hb16, hbit, hfirst, h79, hend, -⟩ :=
      iter_eval (env := E) (x := .var 77) hR.iter.bits h77
    set g' := gOf (σOf headA bucketA wHeadA.S0) E with hg'
    have hid : ∀ j ∈ rtIdx, g' j = g j := gOf_ids (l := rtIdx) sig_hAbA (by decide)
    have hR1 := (hleaf wr_hAS0 hm).ghosts (fun j hj ↦ hid j (rtIdx0_sub j hj))
      (hR.iter.congr fun j hj ↦ hid j (iterIdx_sub j hj)) rfl
    have hcur : RtCur t0 g' G j0 v b := cur_of hR.iter hb0 hb16 hbit hfirst
      (by rw [hg', gOf_ch sig_hAbA (show σHB.lookup 79 = some (step79S (.var 77)) from rfl)]; exact h79)
    have e80 : g' 80 = g' 76 - BitVec.ofNat 64 (40 * b) + BitVec.ofNat 64 18446744073709551576 := by
      rw [hid 76 (by decide), hg', gOf_ch sig_hAbA (show σHB.lookup 80 = some (bucketWinS (.var 76) (.var 77)) from rfl)]
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.var 76)
        (.bin .mul .W64 (step79S (.var 77)) (.lit 8))).eval E) (BitVec.ofNat 64 18446744073709551576) = _
      rw [hend (.var 76), add_W64]
      rfl
    have hB := to_bucket (B := bucketA) (j' := 13) (L := (· ≠ 0#64)) he rfl rfl rfl rfl rfl hA rfl hm
      hpc edge_hAbA (hbg.keep fun j hj ↦ hid j (keepIdx_sub j hj)) hR1 hcur
      (show g' 26 ≠ 0#64 by rw [hid 26 (by decide)]; exact h26) e80 (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨13, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_A (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    rw [(inner_A g').2.1, (inner_A g).1, hid 72 (by decide)]
    exact Nat.add_lt_add_left (by norm_num) _
  · -- the group done: the next
    have hm : Match E wHeadA.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + groupA.i) := hpc
    have hz : (g 77).toNat % 2 ^ 16 = 0 := by
      by_contra h
      exact absurd ((cond_ne16 hc.1).mp h) (by decide)
    set g' := gOf (σOf headA groupA wHeadA.S1) E with hg'
    have hid : ∀ j ∈ rtIdx ++ [77], g' j = g j := gOf_ids (l := rtIdx ++ [77]) sig_hAgA (by decide)
    have hid' : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
    have hR1 := (hleaf wr_hAS1 hm).ghosts (fun j hj ↦ hid' j (rtIdx0_sub j hj))
      (hR.iter.congr fun j hj ↦ hid' j (iterIdx_sub j hj)) rfl
    have hB := to_group (B := groupA) (j' := 12) (L := (· ≠ 0#64)) he rfl rfl rfl rfl rfl hA rfl hm
      hpc edge_hAgA (hbg.keep fun j hj ↦ hid' j (keepIdx_sub j hj)) hR1
      (show (g' 77).toNat % 2 ^ 16 = 0 by rw [hid 77 (by decide)]; exact hz) (show g' 26 ≠ 0#64 by rw [hid 26 (by decide)]; exact h26)
      (show g' 78 = g' 75 by
        rw [hid 75 (by decide), hg', gOf_ch sig_hAgA (show σHG.lookup 78 = some (.var 75) from rfl)]
        rfl)
      (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨12, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_A (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    rw [(inner_A g').2.2.2.2.2.2.2, (inner_A g).1, hid 72 (by decide)]
    exact inner_grp _ _

/-- **Loop A's next group** (node 12): its load; no full bucket in it, the one after (`groupA`);
else its first (`bucketA`). -/
theorem groupA_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 12) groupA (LoopA (PrG c)) g st) :
    Goal k c 12 g st := by
  obtain ⟨⟨⟨cc, cb, sb, t0, G, j0, v, hR⟩, hz⟩, h26⟩ := hA.p
  set E := groupA.envAt k g st.data with hE
  have h0 := region0 (B := groupA) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  have hI := hR.iter
  have hrep := hR.rep
  have hj0 := hI.j0le
  have hz' : fullBits t0 G >>> j0 <<< j0 = 0 := by rw [← hI.bits]; exact hz
  have hng := next_grp hI hrep hz'
  obtain ⟨-, hhi, -, -, σ', bl, hmid⟩ := hR.seg
  obtain ⟨-, -, hnw, -⟩ := blk_live hmid hR.seeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, -⟩ := Args.blk_bounds hnw
  -- the next group's window: `t0`'s control bytes, not yet visited
  have h16 : E.regions[16]? = some (g 78, 16) := by
    show (groupA.regions g)[16]? = _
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
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (groupA.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := groupA) rfl hr hb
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
  refine At2.walk hp hA wGroupA ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no full bucket in the next group: the one after
    have hm : Match E wGroupA.S0 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + groupA.i) := hpc
    have hz1 : fullBits t0 (G + 1) = 0 := by rw [← hm16]; exact (cond_merge16 hc.1).mpr rfl
    set g' := gOf (σOf groupA groupA wGroupA.S0) E with hg'
    have hid : ∀ j ∈ grpIdx, g' j = g j := gOf_ids (l := grpIdx) sig_gAgA (by decide)
    have e75 : g' 75 = BitVec.ofNat 64 16 + g 75 := by
      rw [hg', gOf_ch sig_gAgA (show σGG.lookup 75 = some nextPtrS from rfl)]
      exact add_W64 _ _
    have e76 : g' 76 = BitVec.ofNat 64 18446744073709550976 + g 76 := by
      rw [hg', gOf_ch sig_gAgA (show σGG.lookup 76 = some nextBaseS from rfl)]
      exact add_W64 _ _
    have e77 : (g' 77).toNat % 2 ^ 16 = fullBits t0 (G + 1) := by
      rw [hg', gOf_ch sig_gAgA (show σGG.lookup 77 = some (mergeGrpS 16) from rfl)]
      exact hm16
    have hI1 := iter_next hI hrep hz' e77 e75 e76 (hid 72 (by decide)) (hid 70 (by decide))
      (hid 71 (by decide))
    have hR1 := (hleaf wr_gAS0 hm).ghosts (fun j hj ↦ hid j (grpIdx_sub0 j hj)) hI1 rfl
    have hB := to_group (B := groupA) (j' := 12) (L := (· ≠ 0#64)) he rfl rfl rfl rfl rfl hA rfl hm
      hpc edge_gAgA (hbg.keep fun j hj ↦ hid j (grpIdx_keep j hj))
      hR1 (show (g' 77).toNat % 2 ^ 16 = 0 by rw [e77, hz1]) (show g' 26 ≠ 0#64 by rw [hid 26 (by decide)]; exact h26)
      (show g' 78 = g' 75 by
        rw [hg', gOf_ch sig_gAgA (show σGG.lookup 78 = some nextPtrS from rfl),
          gOf_ch sig_gAgA (show σGG.lookup 75 = some nextPtrS from rfl)])
      (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨12, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_A (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    have hng2 := next_grp hI1 hrep (by rw [hz1]; rfl)
    have h75' : (g' 75).toNat = (g 75).toNat + 16 := by
      rw [e75, BitVec.add_comm, toNat_add_ofNat _ _ (by omega)]
    rw [(inner_A g').2.2.2.2.2.2.2, (inner_A g).2.2.2.2.2.2.2, hid 72 (by decide), h75']
    have := (g' 75).isLt
    omega
  · -- a full bucket in the next group: its first
    have hm : Match E wGroupA.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + bucketA.i) := hpc
    have hnz : fullBits t0 (G + 1) ≠ 0 := fun h ↦
      absurd ((cond_merge16 hc.1).mp (hm16.trans h)) (by decide)
    obtain ⟨b, -, hb16', hbit, hfirst, h79, hend, -⟩ :=
      iter_eval (env := E) (x := mergeGrpS 16) (F := fullBits t0 (G + 1)) (j0 := 0)
        (by rw [hm16]; simp) (by rw [hm16]; exact hnz)
    set g' := gOf (σOf groupA bucketA wGroupA.S1) E with hg'
    have hid : ∀ j ∈ grpIdx, g' j = g j := gOf_ids (l := grpIdx) sig_gAbA (by decide)
    have e75 : g' 75 = BitVec.ofNat 64 16 + g 75 := by
      rw [hg', gOf_ch sig_gAbA (show σGB.lookup 75 = some nextPtrS from rfl)]
      exact add_W64 _ _
    have e76 : g' 76 = nextBaseS.eval E := gOf_ch sig_gAbA (show σGB.lookup 76 = some nextBaseS from rfl)
    have e77 : (g' 77).toNat % 2 ^ 16 = fullBits t0 (G + 1) := by
      rw [hg', gOf_ch sig_gAbA (show σGB.lookup 77 = some (mergeGrpS 16) from rfl)]
      exact hm16
    have hI1 := iter_next hI hrep hz' e77 e75 (e76.trans (add_W64 _ _)) (hid 72 (by decide))
      (hid 70 (by decide)) (hid 71 (by decide))
    have hR1 := (hleaf wr_gAS1 hm).ghosts (fun j hj ↦ hid j (grpIdx_sub0 j hj)) hI1 rfl
    have hcur : RtCur t0 g' (G + 1) 0 v b := cur_of hI1 (Nat.zero_le _) hb16' hbit hfirst (by
      rw [hg', gOf_ch sig_gAbA (show σGB.lookup 79 = some (step79S (mergeGrpS 16)) from rfl)]
      exact h79)
    have e80 : g' 80 = g' 76 - BitVec.ofNat 64 (40 * b) + BitVec.ofNat 64 18446744073709551576 := by
      rw [e76, hg', gOf_ch sig_gAbA (show σGB.lookup 80 = some (bucketWinS nextBaseS (mergeGrpS 16)) from rfl)]
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 nextBaseS
        (.bin .mul .W64 (step79S (mergeGrpS 16)) (.lit 8))).eval E)
          (BitVec.ofNat 64 18446744073709551576) = _
      rw [hend nextBaseS, add_W64]
    have hB := to_bucket (B := bucketA) (j' := 13) (L := (· ≠ 0#64)) he rfl rfl rfl rfl rfl hA rfl hm
      hpc edge_gAbA (hbg.keep fun j hj ↦ hid j (grpIdx_keep j hj))
      hR1 hcur (show g' 26 ≠ 0#64 by rw [hid 26 (by decide)]; exact h26) e80 (hid 61 (by decide)) hsrc
    refine .done _ (.inr ⟨13, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_A (by decide) (by decide))
      (hid 26 (by decide)) ?_⟩)
    rw [(inner_A g').2.1, (inner_A g).2.2.2.2.2.2.2, hid 72 (by decide)]
    have : (6 : Nat) * 2 ^ 68 = 5 * 2 ^ 68 + 2 ^ 68 := by norm_num
    omega

/-- **Loop A's bucket** (node 13): a seed below `LOW` kept, to the head or, the last full bucket,
`Prediction::own`'s call (`rt_own`); a seed at or above `LOW`, a stop past the pages, else the
page's slot (`slotA`). -/
theorem bucketA_step (hp : Placed code k) (he : c.Entry) (hS : ownFrame ≤ c.S)
    (hown : OwnSpec (A := ProverAsm.Model.Segments.Arg) c.rt (c.S - ownFrame))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 13) bucketA (LoopA (PrB c)) g st) :
    Goal k c 13 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hR, hcur⟩, h26⟩ := hA.p
  set E := bucketA.envAt k g st.data with hE
  have h0 := region0 (B := bucketA) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  have hI := hR.iter
  have hrep := hR.rep
  obtain ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩ := hR.seg
  have hcc : cc ≠ 0 := fun h ↦ h26 (by rw [hg.c26, h])
  obtain ⟨g73, g74⟩ := hR.pages hcc
  obtain ⟨-, hbm, hnw, -⟩ := blk_live hmid hR.seeds.blk (hI.items_ne hrep)
  obtain ⟨b1, b2, -⟩ := Args.blk_bounds hnw
  have hnth := hcur.nth
  obtain ⟨hil, hfull⟩ := retainTo_fullAt hrep hnth
  obtain ⟨-, hkey, hval, hmv⟩ := retainTo_rep hrep v
  have hlen : t0.items = t0.fullList.length := items_eq hrep
  have hmore := hI.more
  -- the bucket's window: bucket `i = 16 G + j`
  have h16 : E.regions[16]? = some (g 80, 40) := by
    show (bucketA.regions g)[16]? = _
    rw [Cut.regions_get]; rfl
  have hb16 : E.base 16 = HashTable.bucketAt (g 61) 40 (16 * G + j) := by
    have ha := hA.m.aliases (bucketEnd 76 79) 16 40 rfl
    change BinOp.apply .add .W64 (g 76) (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 8)) =
      E.base 16 + BitVec.ofInt 64 40 at ha
    rw [hcur.g79, neg5, end_apply, hI.base] at ha
    rw [← bwin_eq, ha, BitVec.add_assoc,
      show BitVec.ofInt 64 40 + BitVec.ofNat 64 18446744073709551576 = 0#64 by decide,
      BitVec.add_zero]
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (bucketA.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := bucketA) rfl hr hb
    rw [List.mem_singleton] at hp
    subst hp
    rw [← Env.base_eq h16, hb16]
    exact (Args.blk_bucket hnw hil).1
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) i hi
  -- the seed's key
  have hentry := hR.body.elems _ (by rw [hmv]; exact hil) hfull
  rw [hkey, hval] at hentry
  have hk32 : t0.key (16 * G + j) < 2 ^ 32 := wordAt_lt4 hentry.1
  have hload : (Sym.load 16 0 4).eval E = BitVec.ofNat 64 (t0.key (16 * G + j)) :=
    load_of hb16 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hentry.1)
  have hlow : ∀ {bb : Bool}, (SBool.cmp .ult .W64 (.load 16 0 4) (.lit 65536)).eval E = bb →
      (t0.key (16 * G + j) < ProverAsm.Model.Segments.low ↔ bb = true) := fun h ↦ by
    rw [← cond_ult64 h, hload, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hlast : ∀ {bb : Bool},
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 72) (.lit 1)) (.lit 0)).eval E = bb →
      (v + 1 = t0.fullList.length ↔ bb = true) := fun h ↦ by
    rw [← cond_eqf h]
    show v + 1 = _ ↔ BinOp.apply .sub .W64 (g 72) (BitVec.ofNat 64 1) = BitVec.ofNat 64 0
    rw [sub_W64, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
    have hl := hI.left
    rw [hlen] at hl
    have h1 : (1 : Nat) ≤ (g 72).toNat := by omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h1), hl]
    simp only [BitVec.toNat_ofNat]
    omega
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  obtain ⟨-, hσ, -, -, -, hargs, -⟩ := ok_own2
  simp only [Bool.and_eq_true] at hargs
  have hok := ok_own
  simp only [Bool.and_eq_true] at hok
  refine At2.walk hp hA wBucketA ⟨rfl, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- kept, the last full bucket: `Prediction::own`
    have hm : Match E wBucketA.S0 st1.data := hm
    have hv1 : v + 1 = t0.fullList.length := (hlast hc.1).mpr rfl
    have hkl : t0.key (16 * G + j) < ProverAsm.Model.Segments.low := (hlow hc.2.1).mpr rfl
    have hT := retainTo_keep hrep hnth hkl
    have hF : c.F1 cc t0 = retCells c cc t0 v := by
      show retCells c cc t0 t0.fullList.length = _
      rw [← hv1, retCells_keep hnth hkl]
    have hR1 := Rt.leaf he hR (fun _ _ ↦ rfl) (hk hm) h0
      (hm.sameOutside_within hA.wf wr_bAS0) hm.df
    have hT' : retainTo t0 t0.fullList.length = retainTo t0 v := by rw [← hv1, hT]
    have h64 : ∀ x : BitVec 64, ∀ n : Nat, x.toNat = n → x = BitVec.ofNat 64 n := fun x n h ↦ by
      rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine rt_own (gr := .var 71) (it := .var 70) he hS hown (by decide) hA rfl rfl rfl hm hpc
      hok.1.1.1.2 hσ hargs.1.1.1.2
      (by rw [hF]; exact hR1.seg) hR1.pred hR1.spill hR1.curs hR1.seeds hrep
      (cf := (retainTo t0 v).ctrl) (by rw [hT']; exact hR1.body) (fun _ _ ↦ by rw [hT'])
      (h64 _ _ (by rw [hT']; exact hI.growth)) (h64 _ _ (by rw [hT']; exact hI.items))
      (hmid.vecHdr he hhi Call.pv_mem (o := 0) (BitVec.add_zero _).symm (by simp) he.pages)
      (fun r b n hr hb ↦ ?_) (fun a ha ↦ ?_)
    · obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := bucketA) rfl hr hb
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hsrc r hr _ _ hb) hi⟩
    · rcases lim_blk (A := bucketA) rfl hnw hsrc ha with h | h
      · exact .inl h
      · exact .inr (hheap a h)
  · -- kept, a full bucket left: the head
    have hm : Match E wBucketA.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + headA.i) := hpc
    have hv1 : v + 1 ≠ t0.fullList.length := fun h ↦ absurd ((hlast hc.1).mp h) (by decide)
    have hkl : t0.key (16 * G + j) < ProverAsm.Model.Segments.low := (hlow hc.2.1).mpr rfl
    have hT := retainTo_keep hrep hnth hkl
    set g' := gOf (σOf bucketA headA wBucketA.S1) E with hg'
    have hid : ∀ j ∈ rtIdx0 ++ [70, 71, 75, 76, 79], g' j = g j :=
      gOf_ids (l := rtIdx0 ++ [70, 71, 75, 76, 79]) sig_bAhA (by decide)
    have hid0 : ∀ j ∈ rtIdx0, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
    obtain ⟨b, hb0, hb16', hbit, hfirst, -, -, h77⟩ :=
      iter_eval (env := E) (x := .var 77) hI.bits (bits_ne hI hcur)
    obtain rfl := first_unique hb0 hbit hfirst hcur.ge hcur.bit hcur.first
    have e72 : g' 72 = g 72 - 1#64 := by
      rw [hg', gOf_ch sig_bAhA (show σBH.lookup 72 = some (.bin .sub .W64 (.var 72) (.lit 1)) from rfl)]
      exact sub_W64 _ _
    have hI1 : Iter t0 (g 61) g' G (b + 1) (v + 1) :=
      iter_after hI hrep hcur (by omega)
        (by rw [hg', gOf_ch sig_bAhA (show σBH.lookup 77 = some (blsrS (.var 77)) from rfl)]; exact h77)
        e72 (hid 75 (by decide)) (hid 76 (by decide))
        (by rw [hid 70 (by decide), hT]; exact hI.items)
        (by rw [hid 71 (by decide), hT]; exact hI.growth)
    have hR1 : Rt c g' cc cb sb t0 G (b + 1) (v + 1) (retainTo t0 (v + 1)).ctrl
        (retCells c cc t0 (v + 1)) st1.data := by
      rw [hT, retCells_keep hnth hkl]
      exact (Rt.leaf he hR (fun _ _ ↦ rfl) (hk hm) h0
        (hm.sameOutside_within hA.wf wr_bAS1) hm.df).ghosts hid0 hI1 hT
    have hB : At2 k c.m0 frameSize c.Out (heap c 11) headA (LoopA (Prt c)) g' st1 :=
      rt_next (winB := []) (al := []) (bd := []) rfl rfl rfl rfl rfl hA hm hpc edge_bAhA
        hR1.seg.gh hR1.pred (fresh2_none (by decide)) (fun _ h ↦ nomatch h)
        (fun _ h ↦ nomatch h) hnw hsrc hheap
        ⟨⟨cc, cb, sb, t0, G, b + 1, v + 1, hR1⟩,
          show g' 26 ≠ 0#64 by rw [hid 26 (by decide)]; exact h26⟩
    refine .done _ (.inr ⟨11, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_A (by decide) (by decide)) (hid 26 (by decide)) ?_⟩)
    have hl := hI.left
    have h1 : (1 : Nat) ≤ (g 72).toNat := by omega
    rw [(inner_A g').1, (inner_A g).2.1, e72,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h1)]
    simp only [BitVec.toNat_ofNat]
    have : (g 72).toNat - 1 % 2 ^ 64 + 1 = (g 72).toNat := by simp; omega
    have e : (g 72).toNat * 2 ^ 80 = ((g 72).toNat - 1 % 2 ^ 64) * 2 ^ 80 + 2 ^ 80 := by
      conv_lhs => rw [← this]
      ring
    rw [e]
    omega
  · -- past the pages: a stop
    have hm : Match E wBucketA.S2 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + 651) := hpc
    exact (stop_leaf hp (B := bucketA) rfl hA hm ok_retainLeaves.2.2.2.2.2.2 (by decide)
      hpc).mono fun _ h ↦ .inl (.inr h)
  · -- at or above `LOW`, its page: the slot
    have hm : Match E wBucketA.S3 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + slotA.i) := hpc
    have hge : ProverAsm.Model.Segments.low ≤ t0.key (16 * G + j) := by
      by_contra h
      exact absurd ((hlow hc.2.1).mp (by omega)) (by decide)
    -- the page, below the pages' count
    have hpage : pageS.eval E = BitVec.ofNat 64 (t0.key (16 * G + j) / pageCells) := by
      show BinOp.apply .shr .W32 ((Sym.load 16 0 4).eval E) (BitVec.ofNat 64 16) = _
      rw [hload, shr16_eval (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk32),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpl : t0.key (16 * G + j) / pageCells < c.n := by
      have h1 := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at h1
      have h2 := (cond_ult64 h1).mpr rfl
      change (pageS.eval E).toNat < (g 73).toNat at h2
      rw [hpage, g73, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
      have : t0.key (16 * G + j) / pageCells < 2 ^ 64 := by
        simp only [pageCells]; omega
      rw [Nat.mod_eq_of_lt this] at h2
      exact Nat.lt_of_lt_of_le h2 (Nat.mod_le _ _)
    set pg := t0.key (16 * G + j) / pageCells with hpg
    set g' := gOf (σOf bucketA slotA wBucketA.S3) E with hg'
    have hid : ∀ j ∈ rtIdx ++ [79], g' j = g j := gOf_ids (l := rtIdx ++ [79]) sig_bAsA (by decide)
    have hid' : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
    have e82 : g' 82 = BitVec.ofNat 64 pg := by
      rw [hg', gOf_ch sig_bAsA (show σBS.lookup 82 = some pageS from rfl)]; exact hpage
    have e83 : g' 83 = c.hp.ptr + BitVec.ofNat 64 (8 * pg) := by
      rw [hg', gOf_ch sig_bAsA
        (show σBS.lookup 83 = some (.bin .add .W64 (.var 74) (.bin .mul .W64 pageS (.lit 8))) from rfl)]
      show BinOp.apply .add .W64 (g 74) (BinOp.apply .mul .W64 (pageS.eval E) (BitVec.ofNat 64 8)) = _
      rw [hpage, g74, add_W64]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [mul8]
    have hR1 := Rt.leaf he hR hid' (hk hm) h0 (hm.sameOutside_within hA.wf wr_bAS3) hm.df
    -- the page's slot: in the pages' pointers, a region the worker reads
    have hRp : (c.hp.ptr, 8 * c.n) ∈ c.reads := by simp [Call.reads, workerReads]
    have hcl := (he.read_clean hRp).sub (o := 8 * pg) (n' := 8) (by simp only; omega) (by decide)
    have h16' : (slotA.regions g')[16]? = some (g' 83, 8) := by rw [Cut.regions_get]; rfl
    have hfr : Fresh2 c.m0 st1.data c.Out slotA g' 16 := by
      intro r hr b n hbn
      have hr17 : r < 17 := by
        have := regions_lt16 (B := slotA) rfl hbn; simpa using this
      obtain rfl : r = 16 := by omega
      rw [h16', Option.some.injEq, Prod.mk.injEq] at hbn
      obtain ⟨rfl, rfl⟩ := hbn
      rw [e83]
      refine ⟨fun i hi ↦ (hA.kept.trans (hk hm)) _ (hcl.2.1 i hi), hcl.1,
        fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ i hi ↦ ?_, fun h ↦ absurd h (by decide)⟩
      · have hro2 : r2 ∉ slotA.ro := hro.resolve_left (by decide)
        have hr2 := regions_lt16 (B := slotA) rfl hb2
        have h0' : r2 = 0 := by
          simp only [slotA, rcut, roRs, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false, List.length_cons, List.length_nil] at hro2 hr2
          omega
        subst h0'
        rw [seg_regions (B := slotA) (rs_take15 rfl) g' (by decide), head0_regions,
          (hbg.keep fun j hj ↦ hid' j (keepIdx_sub j hj)).g17] at hb2
        cases hb2
        refine apart_of_pred (P := fun a ↦ ¬scratchRet c.m0 (c.S + workerFrame) a) (by decide)
          (by decide) (fun i hi ↦ ?_) fun i hi h ↦ h (he.ok.frame_scratch (inRange_of_lt _ hi))
        rw [addr_add]
        exact (he.rOk _ (.inl ⟨_, hRp, inRange_of_lt _ (by omega)⟩)).2.2
      · rw [addr_add]
        exact he.read_out hRp (by simp only; omega)
    have hal : ∀ q ∈ [((Sym.bin .add .W64 (.var 74) (.bin .mul .W64 (.var 82) (.lit 8))), 16,
        (0 : Int))], q.1.eval (slotA.envAt k g' st1.data) =
          (slotA.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g' 74) (BinOp.apply .mul .W64 (g' 82) (BitVec.ofNat 64 8)) =
        (slotA.envAt k g' st1.data).base 16 + BitVec.ofInt 64 0
      rw [Env.base_eq h16', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e83, e82,
        hid 74 (by decide), g74, add_W64]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [mul8]
    have hB : At2 k c.m0 frameSize c.Out (heap c 14) slotA (LoopA (PrS c)) g' st1 :=
      rt_next (winB := [(83, 8)])
        (al := [(.bin .add .W64 (.var 74) (.bin .mul .W64 (.var 82) (.lit 8)), 16, 0)]) (bd := [])
        rfl rfl rfl rfl rfl hA hm hpc edge_bAsA hR1.seg.gh hR1.pred hfr hal
        (fun _ h ↦ nomatch h) hnw hsrc hheap
        ⟨⟨cc, cb, sb, t0, G, j0, v, j, hR1,
          ⟨hcur.ge, hcur.lt, hcur.bit, hcur.first, hcur.nth,
            show g' 79 = _ by rw [hid 79 (by decide)]; exact hcur.g79⟩,
          ⟨show g' 81 = _ by
            rw [hg', gOf_ch sig_bAsA (show σBS.lookup 81 = some keyS from rfl)]; exact hload,
            hge, e82, hpl⟩⟩,
          show g' 26 ≠ 0#64 by rw [hid 26 (by decide)]; exact h26⟩
    refine .done _ (.inr ⟨14, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
      (phOf_A (by decide) (by decide)) (hid 26 (by decide)) ?_⟩)
    rw [(inner_A g').2.2.1, (inner_A g).2.1, hid 72 (by decide)]
    omega

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
