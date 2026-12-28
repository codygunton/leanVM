module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainStep

/-!
# The segment worker (x86-64): the `retain` loops' edges into a bucket or the next group

Shared by loop A (`Worker.RetainA1`) and loop B (`Worker.RetainB`):

- `Rt.ghosts`: a loop's facts under new ghosts, the iterator's given;
- `to_bucket`, `to_group`: a leaf into a bucket cut (`bucketA`, `bucketB`) or a next-group cut
  (`groupA`, `groupB`), the loop's mark `L` on `cc` (ghost 26);
- the arithmetic they share: `bwin_eq`, `bend_eq`, `add_W64`, `inner_grp`.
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

/-- Loop B's cuts weigh as its head. -/
theorem phOf_B {j j' : Nat} (h : 19 ≤ j ∧ j ≤ 24) (h' : 19 ≤ j' ∧ j' ≤ 24) : phOf j = phOf j' := by
  simp only [phOf, show ¬(11 ≤ j ∧ j ≤ 18) by omega, show ¬(11 ≤ j' ∧ j' ≤ 18) by omega, h.1, h.2,
    h'.1, h'.2, and_self, ↓reduceIte]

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

/-- **A leaf into a bucket cut** `B` (`bucketA`, `bucketB`), the loop's mark `L`: the loop's facts at the leaf (`Rt`), the bucket `b` of group `G`
(`RtCur`), its window (ghost 80) below the bucket's end `g 76 - 40 b`; the source's windows in
the table's block. -/
theorem to_bucket (he : c.Entry) {A B : Cut2}
    (hBrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ [(80, 40)]) (hBd : B.dirty = lim0)
    (hBal : B.aliases = preArgs.aliases ++ [(bucketEnd 76 79, 16, 40)])
    (hBbd : B.bounds = (nS, 1152921504606846976) :: []) (hborn : B.born = [16])
    {L : BitVec 64 → Prop} {j j' : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hAd : A.dirty = lim0)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : loopEdge A B S = true)
    (hbg : BaseG c (gOf (σOf A B S) (A.envAt k g st.data)))
    {cc : Nat} {cb sb : List Region} {t0 : RawTable Nat Cell} {G j0 v b : Nat}
    (hR : Rt c (gOf (σOf A B S) (A.envAt k g st.data)) cc cb sb t0 G j0 v
      (retainTo t0 v).ctrl (retCells c cc t0 v) st1.data)
    (hcur : RtCur t0 (gOf (σOf A B S) (A.envAt k g st.data)) G j0 v b)
    (h26 : L (gOf (σOf A B S) (A.envAt k g st.data) 26))
    (e80 : gOf (σOf A B S) (A.envAt k g st.data) 80 =
      gOf (σOf A B S) (A.envAt k g st.data) 76 - BitVec.ofNat 64 (40 * b) +
        BitVec.ofNat 64 18446744073709551576)
    (h61 : gOf (σOf A B S) (A.envAt k g st.data) 61 = g 61)
    (hsrc : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask)) :
    At2 k c.m0 frameSize c.Out (heap c j') B (fun g d ↦ PrB c g d ∧ L (g 26))
      (gOf (σOf A B S) (A.envAt k g st.data)) st1 := by
  set g' := gOf (σOf A B S) (A.envAt k g st.data) with hg'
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
  have h16 : (B.regions g')[16]? = some (g' 80, 40) := by rw [Cut.regions_get, hBrs]; rfl
  refine rt_next (winB := [(80, 40)]) (al := [(bucketEnd 76 79, 16, 40)]) (bd := []) hAd hBd hBrs
    hBal hBbd hA hm hpc hok hg hR.pred
    (fresh_blk he hBrs hbg hg hhi hmid.rt hbm
      (fun p hp ↦ by
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨by decide, hwin⟩)
      (fun t ht ↦ by
        simp only [List.length_cons, List.length_nil] at ht
        obtain rfl : t = 0 := by omega
        rw [hborn]; decide)
      fun _ _ _ ↦ rfl)
    (fun q hq ↦ ?_) (fun _ h ↦ nomatch h) hnw hsrc hheap ⟨⟨cc, cb, sb, t0, G, j0, v, b, hR, hcur⟩, h26⟩
  rw [List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g' 76) (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 8)) =
    (B.envAt k g' st1.data).base 16 + BitVec.ofInt 64 40
  rw [Env.base_eq h16, hcur.g79, neg5, end_apply, e80]
  exact bend_eq _

/-- **A leaf into a next-group cut** `B` (`groupA`, `groupB`), the loop's mark `L`: the loop's facts at the leaf (`Rt`), no full bucket left in the
iterator's group (ghost 77), the next group's window (ghost 78) at its pointer (75). -/
theorem to_group (he : c.Entry) {A B : Cut2}
    (hBrs : B.rs = entryRs ++ envRs ++ [(32, 24)] ++ [(78, 16)]) (hBd : B.dirty = lim0)
    (hBal : B.aliases = preArgs.aliases ++ [(.var 75, 16, 0)])
    (hBbd : B.bounds = (nS, 1152921504606846976) :: [alignFact 16 16]) (hborn : B.born = [16])
    {L : BitVec 64 → Prop} {j j' : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) (hAd : A.dirty = lim0)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : loopEdge A B S = true)
    (hbg : BaseG c (gOf (σOf A B S) (A.envAt k g st.data)))
    {cc : Nat} {cb sb : List Region} {t0 : RawTable Nat Cell} {G j0 v : Nat}
    (hR : Rt c (gOf (σOf A B S) (A.envAt k g st.data)) cc cb sb t0 G j0 v
      (retainTo t0 v).ctrl (retCells c cc t0 v) st1.data)
    (hz : (gOf (σOf A B S) (A.envAt k g st.data) 77).toNat % 2 ^ 16 = 0)
    (h26 : L (gOf (σOf A B S) (A.envAt k g st.data) 26))
    (e78 : gOf (σOf A B S) (A.envAt k g st.data) 78 =
      gOf (σOf A B S) (A.envAt k g st.data) 75)
    (h61 : gOf (σOf A B S) (A.envAt k g st.data) 61 = g 61)
    (hsrc : ∀ r, 16 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask)) :
    At2 k c.m0 frameSize c.Out (heap c j') B (fun g d ↦ PrG c g d ∧ L (g 26))
      (gOf (σOf A B S) (A.envAt k g st.data)) st1 := by
  set g' := gOf (σOf A B S) (A.envAt k g st.data) with hg'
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
  have h16 : (B.regions g')[16]? = some (g' 78, 16) := by rw [Cut.regions_get, hBrs]; rfl
  have hb16 : (B.envAt k g' st1.data).base 16 = g' 78 := Env.base_eq h16
  refine rt_next (winB := [(78, 16)]) (al := [(.var 75, 16, 0)]) (bd := [alignFact 16 16]) hAd hBd
    hBrs hBal hBbd hA hm hpc hok hg hR.pred
    (fresh_blk he hBrs hbg hg hhi hmid.rt hbm
      (fun p hp ↦ by
        rw [List.mem_singleton] at hp
        subst hp
        exact ⟨by decide, hwin⟩)
      (fun t ht ↦ by
        simp only [List.length_cons, List.length_nil] at ht
        obtain rfl : t = 0 := by omega
        rw [hborn]; decide)
      fun _ _ _ ↦ rfl)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hnw hsrc hheap ⟨⟨⟨cc, cb, sb, t0, G, j0, v, hR⟩, hz⟩, h26⟩
  · rw [List.mem_singleton] at hq
    subst hq
    show g' 75 = (B.envAt k g' st1.data).base 16 + BitVec.ofInt 64 0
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


end

end ProverX64V3Clmul.Execute.SegRun.Worker
