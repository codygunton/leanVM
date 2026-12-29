module

public import ProverX64V3Clmul.Execute.SegRun.Worker.OwnStep

/-!
# The segment worker (x86-64): after `Prediction::args`

`postArgs_step`: from `postArgs`, with no seeds (`items = 0`) `retain` leaves the table and the
own cells as they are, and `Prediction::own`'s call follows (`own_call`); otherwise the first
group's load (`group0`, `Pg0`).

- `sv_var`: a ghost an edge's `σ` maps to itself, or does not map;
- `BodyAt.leaf`: the table's body survives a leaf that writes only the frame.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-- **A ghost `σ` maps to itself**, or does not map, keeps its value. -/
theorem sv_var {σ : List (Nat × Sym)} {j : Nat} (h : ∀ p ∈ σ, p.1 = j → p.2 = .var j) :
    sv σ j = .var j := by
  unfold sv
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨i, e⟩ := p
    by_cases hij : j = i
    · subst hij
      simp only [List.lookup, beq_self_eq_true, Option.getD_some]
      exact h (j, e) (List.mem_cons_self ..) rfl
    · have hb : (j == i) = false := beq_false_of_ne hij
      simp only [List.lookup, hb]
      exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **The table's body survives a leaf that writes only the frame**: its block's bytes are off the
frame; hashbrown's static empty group is read-only. -/
theorem BodyAt.leaf (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F F' : Nat → Cell} {d d' : MachineData} (h : Mid c cc σ' bl xb F d)
    (h' : Mid c cc σ' bl xb F' d') (hhi : cc < c.hi) {g : Nat → BitVec 64}
    {t0 T : RawTable Nat Cell} {sb : List Region} (hs : SeedsG g t0 sb) (hsb : ∀ b ∈ sb, b ∈ xb)
    (hrep : t0.Rep foldHash (c.args0 cc)) (hT : sb = [] → T = t0) (hTm : T.mask = t0.mask)
    {env : Env} (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hsame : SameOutside d.dmem d'.dmem (InLim env lim0)) {cf : Nat → UInt8}
    (hb : BodyAt d.dmem (g 61) T cf) : BodyAt d'.dmem (g 61) T cf := by
  rcases hs.blk with ⟨hm0, hi0, hctrl, rfl⟩ | ⟨-, hsb1⟩
  · have hnil := fullList_nil hrep hi0
    have hT' := hT rfl
    subst hT'
    refine ⟨hb.align, fun j hj ↦ ?_, fun i hi hf ↦ ?_⟩
    · rw [hm0] at hj
      have hj' : j < 16 := by simpa [ProverAsm.Runtime.HashTable.ctrlLen] using hj
      have hR := (Or.inl ⟨_, Call.group_mem, inRange_of_lt _ hj'⟩ :
        WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n _)
      rw [hctrl, h'.read he hhi hR, ← h.read he hhi hR, ← hctrl]
      exact hb.ctrlBytes j (by rw [hm0]; exact hj)
    · exact absurd (mem_fullList hi hf) (by rw [hnil]; simp)
  · have hbm : cellTableBlock (g 61) t0.mask ∈ xb ++ doneBlocks bl c.lo cc :=
      List.mem_append_left _ (hsb _ (by rw [hsb1]; simp))
    have hnw := (h.rt.handed _ hbm).2.1
    refine hb.keep (by rw [hTm]; exact hnw) fun i hi ↦ hsame _ fun hin ↦ ?_
    rw [hTm] at hi
    obtain ⟨-, hr⟩ := frame_write he h0 hin
    obtain ⟨t, ht, hte⟩ := inRange_addr hr
    rw [hTm] at hte
    exact Fr.heapish_not_clean (h.rt.heapish hbm i hi) he.ok.frame_clean ht hte

end

variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **After `Prediction::args`**: no seeds, `Prediction::own`'s call (`own_call`); else the first
group's load (`group0`). -/
theorem postArgs_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hS : ownFrame ≤ c.S)
    (hown : OwnE (A := ProverAsm.Model.Segments.Arg) ρ c.rt (c.S - ownFrame))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 9) postArgs (PpB c) g st) : Goal k ρ c 9 g st := by
  obtain ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hpg, hsp, hcurs, hseed⟩ := hA.p
  obtain ⟨hσ, -, -, -, -, hargs, hwr⟩ := ok_own2
  simp only [Bool.and_eq_true] at hargs
  obtain ⟨⟨⟨⟨hargs, -⟩, -⟩, -⟩, -⟩ := hargs
  have hok := ok_own
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hok, -⟩, -⟩, -⟩, -⟩ := hok
  have hbg : BaseG c g := base_of rfl rfl he hA
  set E := postArgs.envAt k g st.data with hE
  have h0 := region0 (B := postArgs) rfl hA
  have hrep := hseed.at'.2
  have hitems := hseed.at'.1.items
  have hmask := hseed.at'.1.mask
  have hi64 : t0.items < 2 ^ 64 := wordAt_lt8 hitems
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  have hbody : BodyAt st.data.dmem (g 61) t0 t0.ctrl :=
    ⟨hseed.at'.1.align, hseed.at'.1.ctrlBytes, hseed.at'.1.elems⟩
  have hcond : ∀ {bb : Bool},
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 64) (.var 64)) (.lit 0)).eval E = bb →
      (t0.items = 0 ↔ bb = true) := fun h ↦ by
    rw [← cond_eqf h]
    show t0.items = 0 ↔ g 64 &&& g 64 = 0#64
    rw [BitVec.and_self, hseed.g.items]
    constructor
    · intro h; rw [h]
    · intro h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64] at this
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hg hhi) wPostArgs ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no seeds: `Prediction::own`
    have hm : Match E wPostArgs.S0 st1.data := hm
    have hi0 : t0.items = 0 := (hcond hc.1).mpr rfl
    have hnil := fullList_nil hrep hi0
    have hT : t0.retain keepSeed = t0 := retain_nil hnil _
    have hF : F0 c = (c.x0 cc).1.1.cells := by
      rw [← F1_eq he hrep]
      funext x
      simp [Call.F1, retCells, hnil]
    have hs := hm.sameOutside_within hA.wf hwr
    have hmid1 := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hcurs1 : Curs c g cc cb st1.data.dmem := by
      rcases hcurs with h | ⟨hpos, h41, h42, rfl, hfil⟩
      · exact .inl h
      · exact .inr ⟨hpos, h41, h42, rfl,
          filled_frame he hmid (by simp) h0 hs (le_refl _) hfil⟩
    have hbody1 := BodyAt.leaf he hmid hmid1 hhi hseed.g (fun b hb ↦ List.mem_append_left _ hb)
      hrep (fun _ ↦ rfl) rfl h0 hs hbody
    rw [hF] at hmid1
    rw [← hT] at hbody1
    have hpages : VecHdrAt st.data.dmem c.E.pv c.hp c.n :=
      hmid.vecHdr he hhi Call.pv_mem (o := 0) (BitVec.add_zero _).symm (by simp) he.pages
    refine (own_call he hρ hS hown hA rfl rfl rfl hm hpc hok hσ hargs hlo hhi hg
      (hm.df.trans hdf) hmid1 hpg hsp hcurs1 hseed.g hrep hbody1
      (by rw [hT]; exact hseed.g.growth) (by rw [hT]; exact hseed.g.items) hpages
      (fun r b n hr hb ↦ ?_) (fun a h ↦ .inl h)).monoR fun st2 h ↦ ?_
    · have := regions_lt (B := postArgs.toCut) hb
      simp [postArgs, entryRs, envRs] at this
      omega
    · rcases h with ⟨g', hB, h26⟩ | h
      · exact .inr ⟨25, g', hB, μ_lt (by decide) (by decide) (by decide) (by decide)
          (by decide) h26⟩
      · exact .inl (.inr h)
  · -- the first group
    have hm : Match E wPostArgs.S1 st1.data := hm
    have hpc : st1.pc = Host.addrOf (k + group0.i) := hpc
    have hi0 : t0.items ≠ 0 := fun h ↦ absurd ((hcond hc.1).mp h) (by decide)
    have hok2 := ok_postArgs
    unfold loopEdge at hok2
    rw [ok_postArgs2, Bool.and_eq_true] at hok2
    obtain ⟨hok2, hcv⟩ := hok2
    have hs := hm.sameOutside_within hA.wf (edgeOk2_within hok2)
    have hmid1 := hmid.leaf he hlo hhi (hk hm) h0 hs
    set g' := gOf σGroup0 E with hg'
    have hid : ∀ j, j ≠ 98 → g' j = g j := fun j hj ↦ by
      have hσ0 : ∀ p ∈ σGroup0, p.1 = 98 ∨ p.2 = .var p.1 := by decide
      show (sv σGroup0 j).eval E = _
      rw [sv_var fun p hp hpj ↦ by
        rcases hσ0 p hp with h | h
        · exact absurd (hpj ▸ h) hj
        · rw [h, hpj]]
      rfl
    have g98 : g' 98 = g 61 := rfl
    have hkeep : ∀ j ∈ keepIdx, g' j = g j := fun j hj ↦
      hid j (by have : ∀ j ∈ keepIdx, j ≠ 98 := by decide
                exact this j hj)
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hbg2 : BaseG c g' := hbg.keep hkeep
    have hblk : sb = [cellTableBlock (g 61) t0.mask] := by
      rcases hseed.g.blk with ⟨-, h, -⟩ | ⟨-, h⟩
      · exact absurd h hi0
      · exact h
    have hbm : cellTableBlock (g 61) t0.mask ∈ (sb ++ cb) ++ doneBlocks bl c.lo cc := by
      rw [hblk]; simp
    have hnw := (hmid1.rt.handed _ hbm).2.1
    obtain ⟨hb1, hb2, hb3⟩ := Args.blk_bounds hnw
    have hw16 := Args.blk_ctrl hnw (j := 0) (n := 16) (by omega) (by decide)
    have hin : ∀ i < 16, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2
        (g 61 + BitVec.ofNat 64 i) := fun i hi ↦ by
      have := Args.within_inRange hnw hw16 hi
      rwa [BitVec.add_zero] at this
    have hheap : ∀ i < 16, c.fr.Heapish (g 61 + BitVec.ofNat 64 i) := fun i hi ↦ by
      obtain ⟨j, hj, hje⟩ := inRange_addr (hin i hi)
      rw [hje]
      exact hmid1.rt.heapish hbm j hj
    have h16 : (group0.regions g')[16]? = some (g 61, 16) := by
      rw [Cut.regions_get]; rfl
    have hfr : Fresh2 c.m0 st1.data c.Out group0 g' 16 := by
      intro r hr b n hbn
      have hr17 : r < 17 := by
        have := regions_lt (B := group0.toCut) hbn
        simpa [group0, rcut, entryRs, envRs] using this
      have : r = 16 := by omega
      subst this
      rw [h16, Option.some.injEq, Prod.mk.injEq] at hbn
      obtain ⟨rfl, rfl⟩ := hbn
      refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 hro ↦ ?_,
        fun h ↦ absurd (by decide) h, fun _ i hi ↦ ?_⟩
      · obtain ⟨j, hj, hje⟩ := inRange_addr (hin i hi)
        rw [hje]
        exact (hmid1.rt.handed _ hbm).1 j hj
      · have hro2 : r2 ∉ group0.ro := hro.resolve_left (by decide)
        have hr2 : r2 < 17 := by
          have := regions_lt (B := group0.toCut) hb2
          simpa [group0, rcut, entryRs, envRs] using this
        have h0' : r2 = 0 := by
          simp only [group0, rcut, roRs, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hro2
          omega
        subst h0'
        rw [seg_regions (B := group0) rfl g' (by decide), head0_regions, hbg2.g17] at hb2
        cases hb2
        exact Fr.apart_of_heapish (by decide) (by decide) hheap he.ok.frame_clean
      · rcases hheap i hi with h | h
        · exact .inl (.inl (.inl h))
        · exact .inr (Option.isNone_iff_eq_none.mp h)
    have hB : At2 k c.m0 frameSize c.Out (heap c 10) group0 (Pg0 c) g' st1 := by
      have hlim : limOf postArgs = postArgs.dirty := rfl
      refine hA.next hm hpc hok2 hfr ?_ ?_ (fun a h ↦ h.elim (fun h ↦ .inl (covered_all
        (fun _ _ ↦ rfl) hcv (by rw [hlim, inLim_append, or_self] at h; exact h))) .inr) ?_
      · intro q hq
        simp only [group0, rcut, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with hq | rfl
        · exact aliases_preArgs hg2 rfl (by
            show (group0.regions g')[15]? = _
            rw [Cut.regions_get]; rfl) (fun _ ↦ rfl) q (by simpa [preArgs] using hq)
        · show g' 61 = _
          rw [Env.base_eq h16, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rfl
      · intro q hq
        simp only [group0, rcut, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · show (g' 39).toNat < _
          rw [hid 39 (by decide), hpg.n, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := hpg.nlt; omega)]
          exact hpg.nlt
        · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
          rw [Env.base_eq h16, BitVec.ofInt_ofNat, BitVec.add_zero,
            show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
          have := hseed.at'.1.align
          omega
      · show Pg0 c g' st1.data
        refine ⟨cc, cb, sb, t0, ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, hmid1⟩,
          ⟨(hid 39 (by decide)).trans hpg.n, hpg.nlt, (hid 108 (by decide)).trans hpg.nf,
            (hid 109 (by decide)).trans hpg.dnf, (hid 110 (by decide)).trans hpg.fp,
            (hid 111 (by decide)).trans hpg.stride⟩,
          ⟨(hid 106 (by decide)).trans hsp.fp, (hid 107 (by decide)).trans hsp.stride⟩, ?_, ?_,
          hrep, ?_, hi0⟩
        · rcases hcurs with ⟨hn0, h41, h42, rfl⟩ | ⟨hpos, h41, h42, rfl, hfil⟩
          · exact .inl ⟨hn0, (hid 41 (by decide)).trans h41, (hid 42 (by decide)).trans h42, rfl⟩
          · refine .inr ⟨hpos, by rw [hid 41 (by decide)]; exact h41,
              by rw [hid 42 (by decide)]; exact h42, by rw [hid 41 (by decide), hid 42 (by decide)],
              ?_⟩
            rw [hid 41 (by decide)]
            exact filled_frame he hmid (by simp) h0 hs (le_refl _) hfil
        · exact ⟨(hid 62 (by decide)).trans hseed.g.mask, (hid 63 (by decide)).trans hseed.g.growth,
            (hid 64 (by decide)).trans hseed.g.items, by rw [hid 61 (by decide)]; exact hseed.g.blk⟩
        · rw [hid 61 (by decide)]
          exact BodyAt.leaf he hmid hmid1 hhi hseed.g (fun b hb ↦ List.mem_append_left _ hb)
            hrep (fun _ ↦ rfl) rfl h0 hs hbody
    exact .done _ (.inr ⟨10, g', hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
