module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainEdge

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

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
