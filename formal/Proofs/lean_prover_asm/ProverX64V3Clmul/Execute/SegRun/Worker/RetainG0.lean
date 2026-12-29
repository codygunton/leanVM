module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainStep

/-!
# The segment worker (x86-64): the `retain` loops' first group (node 10)

`group0_step`: from `group0`, the first group's mask (`notGrp_low16`), to loop A's head
(`headA`, a segment but the first) or loop B's (`headB`, the first), `Prt` with the iterator at
the first group (`iter_start`) and no bucket visited.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdrAt Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock Within)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-- No bucket visited: the own cells the run's. -/
theorem retCells_zero {T : Type} (c : Call T) (cc : Nat) (t0 : RawTable Nat Cell) :
    retCells c cc t0 0 = F0 c := by
  funext k
  unfold retCells
  split <;> rfl

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **A loop's head after the first group's load**: the iterator at the first group, no bucket
visited, the table `t0` in memory. -/
theorem rt_start {g : Nat → BitVec 64} {cc : Nat} {cb sb : List Region} {t0 : RawTable Nat Cell}
    {d : MachineData} (hin : InSeg c g cc (sb ++ cb) (F0 c) d) (hpg : PredG c g) (hsp : SpillG c g)
    (hcurs : Curs c g cc cb d.dmem) (hs : SeedsG g t0 sb) (hrep : t0.Rep foldHash (c.args0 cc))
    (hbody : BodyAt d.dmem (g 61) t0 t0.ctrl) (hi0 : t0.items ≠ 0) (hlt : t0.mask < 2 ^ 63)
    (h77 : (g 77).toNat % 2 ^ 16 = fullBits t0 0) (h75 : g 75 = g 61 + BitVec.ofNat 64 16)
    (h76 : g 76 = g 61) (h72 : g 72 = g 64) (h70 : g 70 = g 64) (h71 : g 71 = g 63)
    (hpages : cc ≠ 0 → g 73 = BitVec.ofNat 64 c.n ∧ g 74 = c.hp.ptr) :
    Rt c g cc cb sb t0 0 0 0 (retainTo t0 0).ctrl (retCells c cc t0 0) d := by
  obtain ⟨hgr, hit⟩ := growth_items_le hrep
  refine ⟨by rw [retCells_zero]; exact hin, hpg, hsp, hcurs, hs, hrep,
    iter_start hrep hi0 (by omega) (by omega) h77 h75 h76 (h72.trans hs.items)
      (h70.trans hs.items) (h71.trans hs.growth), by rw [retainTo_zero]; exact hbody, hpages⟩

end

variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **The first group's load** (node 10): to loop A's head for a segment but the first, loop B's
for the first; the iterator at the first group. -/
theorem group0_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 10) group0 (Pg0 c) g st) : Goal k ρ c 10 g st := by
  obtain ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hsp, hcurs, hseeds, hrep,
    hbody, hi0⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  set E := group0.envAt k g st.data with hE
  have h0 := region0 (B := group0) rfl hA
  obtain ⟨hsb, hbm, hnw, hlt63⟩ := blk_live hmid hseeds.blk hi0
  obtain ⟨b1, b2, b3⟩ := Args.blk_bounds hnw
  have hmask63 : t0.mask < 2 ^ 63 := by simp only [cellTableBlock] at hlt63; omega
  have hmask : g 62 = BitVec.ofNat 64 t0.mask := hseeds.mask
  -- the first group's window: the control bytes
  have h16 : (group0.regions g)[16]? = some (g 98, 16) := by rw [Cut.regions_get]; rfl
  have hb16 : E.base 16 = g 61 + BitVec.ofNat 64 0 := by
    have := hA.m.aliases (.var 61) 16 0 rfl
    simp only [Sym.eval] at this
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [BitVec.add_zero]
    exact this.symm
  have h98 : g 98 = g 61 := by
    have := hb16
    rwa [Env.base_eq (show E.regions[16]? = some (g 98, 16) from h16), BitVec.add_zero] at this
  have hctrl : CtrlAt E 16 t0 0 :=
    ctrlAt_of hb16 hbody (by simp only [ctrlLen]; omega) fun _ _ ↦ rfl
  have hshape : t0.Shape := hrep.shape
  have h77 : ((notGrpS 16).eval E).toNat % 2 ^ 16 = fullBits t0 0 :=
    notGrp_low16 hshape (by omega) hctrl
  have hwin : ∀ r, 16 ≤ r → ∀ b n, (group0.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    obtain ⟨p, hp, rfl, rfl⟩ := win_of (B := group0) rfl hr hb
    rw [List.mem_singleton] at hp
    subst hp
    have := Args.blk_ctrl hnw (j := 0) (n := 16) (by omega) (by decide)
    rw [BitVec.add_zero] at this
    rwa [h98]
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) j hj
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  have hn64 : t0.items < 2 ^ 64 ∧ t0.growth < 2 ^ 64 := by
    have := growth_items_le hrep; omega
  have hpv : E.base 15 = c.E.pv := by rw [Env.base_eq (regions15 (B := group0) rfl g), hg.pv]
  have hpages : VecHdrAt st.data.dmem c.E.pv c.hp c.n :=
    hmid.vecHdr he hhi Call.pv_mem (o := 0) (BitVec.add_zero _).symm (by simp) he.pages
  -- a leaf to a loop's head, the loop's mark `L` on `cc` (ghost 26)
  have toHead : ∀ {B : Cut2} {S : SState} {ch : List (Nat × Sym)} {st1 : MachineState} {j' : Nat}
      {L : BitVec 64 → Prop}, L (g 26) →
      B.rs = entryRs ++ envRs ++ [(32, 24)] ++ [] → B.dirty = lim0 →
      B.aliases = preArgs.aliases ++ [] → B.bounds = (nS, 1152921504606846976) :: [] →
      loopEdge group0 B S = true → SigIs (σOf group0 B S) ch = true →
      writesWithin S lim0 = true → Match E S st1.data → st1.pc = Host.addrOf (k + B.i) →
      ch.lookup 77 = some (notGrpS 16) → ch.lookup 75 = some (.bin .add .W64 (.var 61) (.lit 16)) →
      ch.lookup 76 = some (.var 61) → ch.lookup 72 = some (.var 64) →
      ch.lookup 70 = some (.var 64) → ch.lookup 71 = some (.var 63) →
      (∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111],
          ch.lookup j = none) →
      (cc ≠ 0 → gOf (σOf group0 B S) E 73 = BitVec.ofNat 64 c.n ∧
        gOf (σOf group0 B S) E 74 = c.hp.ptr) →
      At2 k c.m0 frameSize c.Out (heap c j') B (fun g d ↦ Prt c g d ∧ L (g 26))
        (gOf (σOf group0 B S) E) st1 := by
    intro B S ch st1 j' L hL hBrs hBd hBal hBbd hok hsig hwr hm hpc c77 c75 c76 c72 c70 c71 cid
      hpg'
    have hid : ∀ j ∈ keepIdx ++ [39, 41, 42, 61, 62, 63, 64, 106, 107, 108, 109, 110, 111],
        gOf (σOf group0 B S) (group0.envAt k g st.data) j = g j := fun j hj ↦ gOf_id hsig (cid j hj)
    have hkeep : ∀ j ∈ keepIdx, gOf (σOf group0 B S) (group0.envAt k g st.data) j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
    have hs := hm.sameOutside_within hA.wf hwr
    have hmid1 := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hg2 : Ghosts c (gOf (σOf group0 B S) (group0.envAt k g st.data)) cc := hg.keep hkeep
    have hpg2 : PredG c (gOf (σOf group0 B S) (group0.envAt k g st.data)) := ⟨(hid 39 (by decide)).trans hpg.n, hpg.nlt,
      (hid 108 (by decide)).trans hpg.nf, (hid 109 (by decide)).trans hpg.dnf,
      (hid 110 (by decide)).trans hpg.fp, (hid 111 (by decide)).trans hpg.stride⟩
    have hsame := same_blk he hmid h0 hbm hs
    refine rt_next rfl hBd hBrs hBal hBbd hA hm hpc hok hg2 hpg2 (fresh2_none (by rw [hBrs]; decide))
      (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) hnw hwin hheap
      ⟨⟨cc, cb, sb, t0, 0, 0, 0, rt_start ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, hmid1⟩ hpg2
        ⟨(hid 106 (by decide)).trans hsp.fp, (hid 107 (by decide)).trans hsp.stride⟩ ?_ ?_ hrep ?_
        hi0 hmask63 ?_ ?_ ?_ ?_ ?_ ?_ hpg'⟩, by rw [hkeep 26 (by decide)]; exact hL⟩
    · rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
      · exact .inl ⟨hn0, (hid 41 (by decide)).trans h41, (hid 42 (by decide)).trans h42, rfl⟩
      · refine .inr ⟨hpos, by rw [hid 41 (by decide)]; exact h41,
          by rw [hid 42 (by decide)]; exact h42, by rw [hid 41 (by decide), hid 42 (by decide)], ?_⟩
        rw [hid 41 (by decide)]
        exact filled_frame he hmid (by simp) h0 hs (le_refl _) hfil
    · exact ⟨(hid 62 (by decide)).trans hseeds.mask, (hid 63 (by decide)).trans hseeds.growth,
        (hid 64 (by decide)).trans hseeds.items, by rw [hid 61 (by decide)]; exact hseeds.blk⟩
    · rw [hid 61 (by decide)]
      exact hbody.keep hnw hsame
    · rw [gOf_ch hsig c77]; exact h77
    · rw [gOf_ch hsig c75, hid 61 (by decide)]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [gOf_ch hsig c76, hid 61 (by decide)]; rfl
    · rw [gOf_ch hsig c72, hid 64 (by decide)]; rfl
    · rw [gOf_ch hsig c70, hid 64 (by decide)]; rfl
    · rw [gOf_ch hsig c71, hid 63 (by decide)]; rfl
  have h26 : g 26 = BitVec.ofNat 64 cc := hg.c26
  have hcc64 : cc < 2 ^ 64 := Nat.lt_trans hhi (reg c.m0 .rdx).isLt
  refine At2.walkE hρ.ok hp hA (hρ.cutB he hA rfl rfl (by decide) hg hhi hmid fun r hr b n hb ↦ ⟨_, hbm, fun i hi ↦ Args.within_inRange hnw (hwin r hr b n hb) hi⟩) wGroup0 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the first segment: loop B
    have hcc : cc = 0 := by
      have := (cond_eqf hc.1).mpr rfl
      simp only [Sym.eval] at this
      rw [show E.vars 26 = g 26 from rfl, h26] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcc64] at this
    have hB := toHead (B := headB) (j' := 19) (L := (· = 0#64))
      (show g 26 = 0#64 by rw [h26, hcc]) rfl rfl rfl rfl edge_g0B sig_g0B wr_g0S0 hm hpc
      rfl rfl rfl rfl rfl rfl (by decide) (fun h ↦ absurd hcc h)
    exact .done _ (.inr ⟨19, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (gOf_id sig_g0B (by decide))⟩)
  · -- a segment but the first: loop A
    have hcc : g 26 ≠ 0#64 := fun h ↦ absurd ((cond_eqf hc.1).mp (h.trans rfl)) (by decide)
    have hB := toHead (B := headA) (j' := 11) (L := (· ≠ 0#64)) hcc
      rfl rfl rfl rfl edge_g0A sig_g0A wr_g0S1 hm hpc
      rfl rfl rfl rfl rfl rfl (by decide) fun _ ↦ ⟨by
        rw [gOf_ch sig_g0A (show σG0A.lookup 73 = some (.load 15 16 8) from rfl)]
        exact load_of hpv hpages.2.2.1, by
        rw [gOf_ch sig_g0A (show σG0A.lookup 74 = some (.load 15 8 8) from rfl)]
        show E.load 15 8 8 = _
        rw [load_of hpv hpages.2.1]; simp⟩
    exact .done _ (.inr ⟨11, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (gOf_id sig_g0A (by decide))⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
