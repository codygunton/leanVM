module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainStep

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

Shared here: `Rt.ghosts` (a loop's facts under new ghosts, the iterator's given), `to_bucketA` and
`to_groupA` (a leaf into `bucketA` or `groupA`).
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

/-! ## Arithmetic -/

/-- **A bucket's window** from its group's base `x - 640 G`: `- 40 b - 40` is bucket `16 G + b`'s. -/
theorem bwin_eq (x : BitVec 64) (G b : Nat) :
    x - BitVec.ofNat 64 (640 * G) - BitVec.ofNat 64 (40 * b) +
        BitVec.ofNat 64 18446744073709551576 =
      HashTable.bucketAt x 40 (16 * G + b) := by
  unfold HashTable.bucketAt
  rw [show BitVec.ofNat 64 18446744073709551576 = -BitVec.ofNat 64 40 by decide,
    ← BitVec.sub_eq_add_neg, BitVec.sub_sub, BitVec.sub_sub, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, show 640 * G + (40 * b + 40) = 40 * (16 * G + b + 1) by ring]

/-- The bucket's end is its window's plus 40. -/
theorem bend_eq (x : BitVec 64) :
    x = x + BitVec.ofNat 64 18446744073709551576 + BitVec.ofInt 64 40 := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 18446744073709551576 + BitVec.ofInt 64 40 = 0#64 by
    decide, BitVec.add_zero]

/-- Loop A's cuts weigh as its head. -/
theorem phOf_A {j j' : Nat} (h : 11 ≤ j ∧ j ≤ 18) (h' : 11 ≤ j' ∧ j' ≤ 18) : phOf j = phOf j' := by
  simp only [phOf, h.1, h.2, h'.1, h'.2, and_self, ↓reduceIte]

theorem add_W64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `inner`'s step to the next group: the next group's pointer's distance below the head's step. -/
theorem inner_grp (a x : Nat) : a + 6 * 2 ^ 68 + (2 ^ 64 - x) < a + 7 * 2 ^ 68 := by
  have h : (2 : Nat) ^ 64 < 2 ^ 68 := Nat.pow_lt_pow_right (by decide) (by decide)
  have := Nat.sub_le (2 ^ 64) x
  generalize (2 : Nat) ^ 68 = P at *
  generalize (2 : Nat) ^ 64 = Q at *
  omega

/-- **`σ` keeps the ghosts of `l`** none of which `ch` changes. -/
theorem gOf_ids [Kraken.Labels] {σ ch : List (Nat × Sym)} {E : Env} (h : SigIs σ ch = true) {l : List Nat}
    (hl : l.all (fun j ↦ (ch.lookup j).isNone) = true) : ∀ j ∈ l, gOf σ E j = E.vars j :=
  fun j hj ↦ gOf_id h (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hl j hj))

/-- The ghosts a loop's facts read but the iterator's (70 to 72, 75 to 77). -/
@[expose] def rtIdx0 : List Nat :=
  keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74]

theorem rtIdx0_sub : ∀ j ∈ rtIdx0, j ∈ rtIdx := by decide

theorem iterIdx_sub : ∀ j ∈ [70, 71, 72, 75, 76, 77], j ∈ rtIdx := by decide

theorem keepIdx_sub : ∀ j ∈ keepIdx, j ∈ rtIdx := by decide

/-- The ghosts a step to the next group keeps: all a loop's facts read but 75 to 77. -/
@[expose] def grpIdx : List Nat := rtIdx0 ++ [70, 71, 72]

theorem grpIdx_sub0 : ∀ j ∈ rtIdx0, j ∈ grpIdx := by decide

theorem grpIdx_keep : ∀ j ∈ keepIdx, j ∈ grpIdx := by decide

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **A loop's facts under new ghosts**: the iterator's given (`Iter` at `v'`, the same table). -/
theorem Rt.ghosts {g g' : Nat → BitVec 64} {cc : Nat} {cb sb : List Region}
    {t0 : RawTable Nat Cell} {G j0 v G' j0' v' : Nat} {cf : Nat → UInt8} {F : Nat → Cell}
    {d : MachineData} (h : Rt c g cc cb sb t0 G j0 v cf F d) (hid : ∀ j ∈ rtIdx0, g' j = g j)
    (hI : Iter t0 (g 61) g' G' j0' v') (hT : retainTo t0 v' = retainTo t0 v) :
    Rt c g' cc cb sb t0 G' j0' v' cf F d := by
  obtain ⟨⟨hlo, hhi, hg, hdf, hmid⟩, hpg, hsp, hcurs, hseeds, hrep, -, hbody, hpages⟩ := h
  have hkeep : ∀ j ∈ keepIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hi : ∀ j ∈ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111, 73, 74],
      g' j = g j := fun j hj ↦ hid j (List.mem_append_right _ hj)
  refine ⟨⟨hlo, hhi, hg.keep hkeep, hdf, hmid⟩,
    ⟨(hi 39 (by decide)).trans hpg.n, hpg.nlt, (hi 108 (by decide)).trans hpg.nf,
      (hi 109 (by decide)).trans hpg.dnf, (hi 110 (by decide)).trans hpg.fp,
      (hi 111 (by decide)).trans hpg.stride⟩,
    ⟨(hi 106 (by decide)).trans hsp.fp, (hi 107 (by decide)).trans hsp.stride⟩, ?_,
    ⟨(hi 62 (by decide)).trans hseeds.mask, (hi 63 (by decide)).trans hseeds.growth,
      (hi 64 (by decide)).trans hseeds.items, by rw [hi 61 (by decide)]; exact hseeds.blk⟩,
    hrep, by rw [hi 61 (by decide)]; exact hI, by rw [hi 61 (by decide), hT]; exact hbody,
    fun h ↦ ⟨(hi 73 (by decide)).trans (hpages h).1, (hi 74 (by decide)).trans (hpages h).2⟩⟩
  rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
  · exact .inl ⟨hn0, (hi 41 (by decide)).trans h41, (hi 42 (by decide)).trans h42, rfl⟩
  · refine .inr ⟨hpos, by rw [hi 41 (by decide)]; exact h41,
      by rw [hi 42 (by decide)]; exact h42, by rw [hi 41 (by decide), hi 42 (by decide)], ?_⟩
    rw [hi 41 (by decide)]
    exact hfil

end

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **A leaf into `bucketA`**: the loop's facts at the leaf (`Rt`), the bucket `b` of group `G`
(`RtCur`), its window (ghost 80) below the bucket's end `g 76 - 40 b`; the source's windows in
the table's block. -/
theorem to_bucketA (he : c.Entry) {A : Cut2} {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hAd : A.dirty = lim0)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + bucketA.i))
    (hok : loopEdge A bucketA S = true)
    (hbg : BaseG c (gOf (σOf A bucketA S) (A.envAt k g st.data)))
    {cc : Nat} {cb sb : List Region} {t0 : RawTable Nat Cell} {G j0 v b : Nat}
    (hR : Rt c (gOf (σOf A bucketA S) (A.envAt k g st.data)) cc cb sb t0 G j0 v
      (retainTo t0 v).ctrl (retCells c cc t0 v) st1.data)
    (hcur : RtCur t0 (gOf (σOf A bucketA S) (A.envAt k g st.data)) G j0 v b)
    (h26 : gOf (σOf A bucketA S) (A.envAt k g st.data) 26 ≠ 0#64)
    (e80 : gOf (σOf A bucketA S) (A.envAt k g st.data) 80 =
      gOf (σOf A bucketA S) (A.envAt k g st.data) 76 - BitVec.ofNat 64 (40 * b) +
        BitVec.ofNat 64 18446744073709551576)
    (h61 : gOf (σOf A bucketA S) (A.envAt k g st.data) 61 = g 61)
    (hsrc : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask)) :
    At2 k c.m0 frameSize c.Out (heap c 13) bucketA (LoopA (PrB c))
      (gOf (σOf A bucketA S) (A.envAt k g st.data)) st1 := by
  set g' := gOf (σOf A bucketA S) (A.envAt k g st.data) with hg'
  obtain ⟨hlo, hhi, hg, -, σ', bl, hmid⟩ := hR.seg
  obtain ⟨-, hbm, hnw, -⟩ := blk_live hmid hR.seeds.blk (hR.iter.items_ne hR.rep)
  rw [h61] at hbm hnw
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) j hj
  obtain ⟨hil, -⟩ := of_mem_fullList (List.mem_of_getElem? hcur.nth)
  have hwin : Within (g' 80) 40 (cellTableBlock (g 61) t0.mask) := by
    rw [e80, hR.iter.base, h61, bwin_eq]
    exact (Args.blk_bucket hnw hil).1
  have h16 : (bucketA.regions g')[16]? = some (g' 80, 40) := by rw [Cut.regions_get]; rfl
  refine rt_next (winB := [(80, 40)]) (al := [(bucketEnd 76 79, 16, 40)]) (bd := []) hAd rfl rfl
    rfl rfl hA hm hpc hok hg hR.pred
    (fresh_blk he rfl hbg hg hhi hmid.rt hbm
      (fun p hp ↦ by
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨by decide, hwin⟩)
      (fun t ht ↦ by
        simp only [List.length_cons, List.length_nil] at ht
        obtain rfl : t = 0 := by omega
        decide)
      fun _ _ _ ↦ rfl)
    (fun q hq ↦ ?_) (fun _ h ↦ nomatch h) hnw hsrc hheap ⟨⟨cc, cb, sb, t0, G, j0, v, b, hR, hcur⟩, h26⟩
  rw [List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g' 76) (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 8)) =
    (bucketA.envAt k g' st1.data).base 16 + BitVec.ofInt 64 40
  rw [Env.base_eq h16, hcur.g79, neg5, end_apply, e80]
  exact bend_eq _

/-- **A leaf into `groupA`**: the loop's facts at the leaf (`Rt`), no full bucket left in the
iterator's group (ghost 77), the next group's window (ghost 78) at its pointer (75). -/
theorem to_groupA (he : c.Entry) {A : Cut2} {j : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hAd : A.dirty = lim0)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + groupA.i))
    (hok : loopEdge A groupA S = true)
    (hbg : BaseG c (gOf (σOf A groupA S) (A.envAt k g st.data)))
    {cc : Nat} {cb sb : List Region} {t0 : RawTable Nat Cell} {G j0 v : Nat}
    (hR : Rt c (gOf (σOf A groupA S) (A.envAt k g st.data)) cc cb sb t0 G j0 v
      (retainTo t0 v).ctrl (retCells c cc t0 v) st1.data)
    (hz : (gOf (σOf A groupA S) (A.envAt k g st.data) 77).toNat % 2 ^ 16 = 0)
    (h26 : gOf (σOf A groupA S) (A.envAt k g st.data) 26 ≠ 0#64)
    (e78 : gOf (σOf A groupA S) (A.envAt k g st.data) 78 =
      gOf (σOf A groupA S) (A.envAt k g st.data) 75)
    (h61 : gOf (σOf A groupA S) (A.envAt k g st.data) 61 = g 61)
    (hsrc : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask)) :
    At2 k c.m0 frameSize c.Out (heap c 12) groupA (LoopA (PrG c))
      (gOf (σOf A groupA S) (A.envAt k g st.data)) st1 := by
  set g' := gOf (σOf A groupA S) (A.envAt k g st.data) with hg'
  obtain ⟨hlo, hhi, hg, -, σ', bl, hmid⟩ := hR.seg
  obtain ⟨-, hbm, hnw, -⟩ := blk_live hmid hR.seeds.blk (hR.iter.items_ne hR.rep)
  rw [h61] at hbm hnw
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) j hj
  have hng := next_grp hR.iter hR.rep (by rw [← hR.iter.bits]; exact hz)
  obtain ⟨b1, b2, -⟩ := Args.blk_bounds hnw
  have e75 : g' 75 = g 61 + BitVec.ofNat 64 (16 * (G + 1)) := by rw [hR.iter.next, h61]
  have hwin : Within (g' 78) 16 (cellTableBlock (g 61) t0.mask) := by
    rw [e78, e75]
    exact Args.blk_ctrl hnw (by omega) (by decide)
  have h16 : (groupA.regions g')[16]? = some (g' 78, 16) := by rw [Cut.regions_get]; rfl
  have hb16 : (groupA.envAt k g' st1.data).base 16 = g' 78 := Env.base_eq h16
  refine rt_next (winB := [(78, 16)]) (al := [(.var 75, 16, 0)]) (bd := [alignFact 16 16]) hAd rfl
    rfl rfl rfl hA hm hpc hok hg hR.pred
    (fresh_blk he rfl hbg hg hhi hmid.rt hbm
      (fun p hp ↦ by
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨by decide, hwin⟩)
      (fun t ht ↦ by
        simp only [List.length_cons, List.length_nil] at ht
        obtain rfl : t = 0 := by omega
        decide)
      fun _ _ _ ↦ rfl)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hnw hsrc hheap ⟨⟨⟨cc, cb, sb, t0, G, j0, v, hR⟩, hz⟩, h26⟩
  · rw [List.mem_singleton] at hq
    subst hq
    show g' 75 = (groupA.envAt k g' st1.data).base 16 + BitVec.ofInt 64 0
    rw [hb16, e78, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [List.mem_singleton] at hq
    subst hq
    simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [hb16, BitVec.ofInt_ofNat, BitVec.add_zero,
      show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, e78, e75, toNat_add_ofNat _ _ (by omega)]
    have := hR.body.align
    rw [h61] at this
    omega

end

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
    have hB := to_bucketA he hA rfl hm hpc edge_hAbA (hbg.keep fun j hj ↦ hid j (keepIdx_sub j hj)) hR1 hcur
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
    have hB := to_groupA he hA rfl hm hpc edge_hAgA (hbg.keep fun j hj ↦ hid' j (keepIdx_sub j hj)) hR1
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
    have hB := to_groupA he hA rfl hm hpc edge_gAgA (hbg.keep fun j hj ↦ hid j (grpIdx_keep j hj))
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
    have hB := to_bucketA he hA rfl hm hpc edge_gAbA (hbg.keep fun j hj ↦ hid j (grpIdx_keep j hj))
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
