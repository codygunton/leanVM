module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainOwn
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainEdge

/-!
# The segment worker (x86-64): loop B (nodes 19 to 24)

The `retain` loop of the first segment (`LoopB`, `cc = 0`), whose own cells `retain` leaves:

- `headB_step` (node 19): no full bucket left in the group, the next (`groupB`); else the first
  left (`bucketB`);
- `groupB_step` (node 20): the next group's load; no full bucket in it, the one after; else its
  first;
- `eraseB_step` (node 22): `erase`'s group loads, to the control byte's store (`delB`) with the
  byte and the `growth_left` after (`RtDel`).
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

/-- `beforeOf` is a bucket. -/
theorem beforeOf_le (m i : Nat) : RawTable.beforeOf m i ≤ m := by
  unfold RawTable.beforeOf
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **Loop B's head** (node 19): no full bucket left in the group, the next (`groupB`); else
the first left (`bucketB`). -/
theorem headB_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 19) headB (LoopB (Prt c)) g st) :
    Goal k c 19 g st := by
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
  refine At2.walk hp hA wHeadB ⟨trivial, trivial, trivial⟩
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
theorem groupB_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 20) groupB (LoopB (PrG c)) g st) :
    Goal k c 20 g st := by
  obtain ⟨⟨⟨cc, cb, sb, t0, G, j0, v, hR⟩, hz⟩, h26⟩ := hA.p
  set E := groupB.envAt k g st.data with hE
  have h0 := region0 (B := groupB) rfl hA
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
  refine At2.walk hp hA wGroupB ⟨trivial, trivial, trivial⟩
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

/-- **`erase`'s group loads** (node 22): the group before bucket `i` (region 16) and the group at
it (17) give the byte `erase` writes (ghost 92) and the `growth_left` after (93), to the control
byte's store (`delB`). -/
theorem eraseB_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 22) eraseB (LoopB (PrE c)) g st) :
    Goal k c 22 g st := by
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
  refine At2.walk hp hA wEraseB ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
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

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
