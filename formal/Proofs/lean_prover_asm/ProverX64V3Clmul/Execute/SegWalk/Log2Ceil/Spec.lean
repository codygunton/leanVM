module

public import ProverX64V3Clmul.Execute.SegWalk.BitsRoom
public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Steps
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Steps
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Put.Start
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64): its contract

`spec`: from the handler's entry (directive 1076) under `HandlerPre`, the hint's fields
(`HintAt`) and the loop's locals (`HintLocals2`), `Spec` (`PutEach.HSpec` of `log2CeilM`), given
its callees' contracts and the hint's `nbits ≤ 128` (the word is a `u128`):

- the bits' base (`Front.entry_run`): its fault to the error exit 9580, else the read loop
  (`Body.loop_run`) or, with `nbits = 0`, the word's end directly;
- from the word's end (`tail_run`): the destination past `MAX_CELLS` to the error exit 9593, else
  `μ` and `g^μ` (`Pow.mu_run`), then `put` (`Put.run`) to the next hint.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx AtP)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done)
open ProverAsm.Model.Execute (Fault maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open LeanVM.Parameters (ofK g)

@[expose] public section

/-- **The put's piece**: the handler's context at the put's entry `m` (runtime `σ1`, tables `h1`,
`TABLE` `tb1`, the machine `s'`), the cell `fp + dst`, the word `g^μ`. -/
def putX (c : HCtx) (dst mu : Nat) (σ1 : RtState) (h1 : SegHdrs) (s' : SegMem GPow)
    (tb1 : Option GPowHdr) (m : MachineData) : PCtx :=
  ⟨c.at σ1 h1 s' tb1 m, c.fp + dst, ofK (g ^ mu), []⟩

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx}

omit [Host] in
theorem putDirty : ObsKit.DirtyIn [(0, 0, 8), (0, 200, 304), (1, 0, 272)] fwRs = true := by decide

omit [Host] in
/-- The put's dirty ranges lie in `[(0, 0, 8), (0, 200, 304), (1, 0, 272)]`. -/
theorem put_inLim {env : Env} {p : BitVec 64} (h : InLim env Put.exit.dirty p) :
    InLim env [(0, 0, 8), (0, 200, 304), (1, 0, 272)] p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [Put.exit, Put.mkCut, Put.dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, b, sz, hb, h1, h2⟩
  · exact ⟨(0, 200, 304), by simp, b, sz, hb, h1, by dsimp only at h2 ⊢; omega⟩
  · exact ⟨_, by simp, b, sz, hb, h1, h2⟩

omit [Host] in
theorem powDDirty : ObsKit.DirtyIn Pow.powD.dirty fwRs = true := by decide

/-- **From `g^μ`'s end** (`powD`, the cell `fp + dst` below `MAX_CELLS`): `put(fp + dst, g^μ)`,
the next hint with the machine `s'.put (fp + dst) (ofK (g^μ))`, or a stop entry. -/
theorem put_done (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HandlerPre c) {w fl dst : Nat} {s' : SegMem GPow}
    (hsr : SegMem.SameRanges c.s s') (hr : Room ρ s' 1 1) (hlt : c.fp + dst < maxCells) {st : MachineState}
    (hD : AtP k (Pow.X c w fl dst) Pow.powD (Pow.PD c w fl dst s' (max (ceilLog w) fl)) st)
    {res : Except Fault (SegMem GPow)}
    (hres : res = .ok (s'.put (c.fp + dst) (ofK (g ^ max (ceilLog w) fl)))) :
    Eventually ρ.tr (Done ρ k c (fw c) res) st := by
  obtain ⟨g2, hA⟩ := hD
  obtain ⟨⟨hg, hdf, σ1, h1, tb1, hs1, -⟩, h28⟩ := hA.p
  have HF := H.toHFrame
  have hown := hsr.1
  have ho := Pow.pgh hg
  have hreg := PutKit.regions_rs (k := k) (B := Pow.powD) (rest := []) rfl (g := g2) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (Pow.powD.envAt k g2 st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1' : (Pow.powD.envAt k g2 st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hb0 : (Pow.powD.envAt k g2 st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have hb1 : (Pow.powD.envAt k g2 st.data).base 1 = c.sa := Env.base_eq h1'
  have E1 : HandlerEnd c (fw c) kept st.data :=
    exit_endG HF hA h0 (by decide)
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; decide) hdf
      (fun _ hd hp ↦ ObsKit.dirty_fw HF powDDirty h0 h1' hd hp)
  have hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s' tb1
      c.m0 st.data :=
    hs1.mono fun _ h ↦ ObsKit.wp_W HF (PutKit.frIn_of (X := Pow.X c w fl dst) HF Pow.fr_ok) h
  have hsa := PutKit.cut_word hA (r := 0) (off := 8) (n := 8) (v := .ptr 1 0) (by decide)
    (x := c.sa.toNat)
    (by
      show ((Pow.powD.envAt k g2 st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (lt_of_lt_of_eq c.sa.isLt (by decide))
  rw [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at hsa
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 1542) := hA.pc
  subst hpc
  set mu := max (ceilLog w) fl
  have HX : HFrame (putX c dst mu σ1 h1 s' tb1 d).d := HFrame.at HF hs E1.rsp hdf hown
  have L : PutKit.LPre (putX c dst mu σ1 h1 s' tb1 d) Put.fr [] :=
    { HX with
      ex := fun _ h ↦ by cases h
      tlt := by unfold maxCells at hlt; exact hlt
      frIn := PutKit.frIn_of HX (by decide)
      osOk := fun _ h ↦ by cases h }
  have S : Put.StartAt (putX c dst mu σ1 h1 s' tb1 d) :=
    { rbx := (hA.m.regs .rbx (.var 74) (by decide)).trans ho.cell
      r14 := (hA.m.regs .r14 (.var 28) (by decide)).trans (h28.trans (PowKit.lane_pow mu).symm)
      segW := hsa
      df := hdf
      ex := rfl
      v1 := rfl
      v2 := rfl }
  refine (Put.run (hp.at H.sites hs hsr hr) hO hG hSp L S).monoR fun st' h ↦ h.elim (fun ⟨g', hB⟩ ↦ .inl ⟨hB.pc, _, hres, ?_⟩)
    fun h ↦ .inr (.inr h)
  obtain ⟨hg', hdf', hst⟩ := hB.p
  have hreg' := PutKit.regions_rs (k := k) (B := Put.exit) (rest := []) rfl (g := g')
    (d := st'.data)
  rw [hg'.base, hg'.sa] at hreg'
  have e0 : (Put.exit.envAt k g' st'.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg']; rfl
  have e1 : (Put.exit.envAt k g' st'.data).regions[1]? = some (c.sa, 272) := by rw [hreg']; rfl
  have E2 : HandlerEnd (putX c dst mu σ1 h1 s' tb1 d).d (fw c) kept st'.data :=
    exit_endG HX hB e0 rfl
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hdf'
      fun _ hd hp ↦ ObsKit.dirty_fw HX putDirty e0 e1 (put_inLim hd) hp
  exact { HandlerEnd.after E1 (c' := (putX c dst mu σ1 h1 s' tb1 d).d) rfl rfl E2 with
    step := PutKit.stepped_trans HF hown hs E1.rsp _ rfl (PutKit.frIn_of HX (by decide)) hst }

/-- **From the word's end** (`Front.AtEnd`, the word `w`, the machine `s'` with the entry's own
ranges and rows): the destination past `MAX_CELLS` to the error exit 9593; else `μ`, `g^μ` and
`put`, to the next hint; or a stop entry. -/
theorem tail_run (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HandlerPre c)
    (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc) {dst fl : Nat}
    (hdst : WordAt c.m0.dmem (c.q + 4#64) 4 dst) (hfl : WordAt c.m0.dmem (c.q + 12#64) 4 fl)
    {w : Nat} {s' : SegMem GPow} (hw : w < 2 ^ 128) (hsr : SegMem.SameRanges c.s s')
    (hr : Room ρ s' 1 1) (hrows : s'.seg.rows = c.s.seg.rows) {res : Except Fault (SegMem GPow)}
    (hok : c.fp + dst < maxCells → res = .ok (s'.put (c.fp + dst) (ofK (g ^ max (ceilLog w) fl))))
    (herr : maxCells ≤ c.fp + dst → res = .error .outOfMemory) {st : MachineState}
    (hA : Front.AtEnd k c w s' st) : Eventually ρ.tr (Done ρ k c (fw c) res) st := by
  obtain ⟨σ', h', tb', hs⟩ := hA.step
  have T : Pow.PCtxOk ρ k c w fl dst s' :=
    ⟨hp, hE, H, hw, lt_of_lt_of_eq (FrameAddress.wordAt_lt hfl) (by decide),
      lt_of_lt_of_eq (FrameAddress.wordAt_lt hdst) (by decide), hsr.1⟩
  refine (Pow.ends_run T (Pow.ends_at hp H hl2 hdst hfl hA.pc hA.rsp hA.df hA.r13 hA.r14 hA.r15
    hA.keep hs)).bindR fun st1 h ↦ ?_
  rcases h with ⟨hlt, g1, hmu⟩ | ⟨hge, hpc, hEo, hR⟩ | h
  · exact (Pow.mu_run T hmu).bindR fun st2 h ↦ h.elim
      (fun hD ↦ put_done hp hO hG hSp H hsr hr hlt hD (hok hlt)) fun h ↦ .done _ (.inr (.inr h))
  · exact .done _ (.inr (.inl ⟨9593, by decide, hpc, _, _, s', herr hge, hrows, hEo,
      fun _ ↦ hR⟩))
  · exact .done _ (.inr (.inr h))

/-- **The read loop's end** as the word's end. -/
theorem atEnd_of {s1 : SegMem GPow} {b nbits : Nat} {st : MachineState}
    (h : Body.EndAt k c s1 b nbits st) :
    Front.AtEnd k c (log2Word s1 b nbits).1 (log2Word s1 b nbits).2 st :=
  ⟨h.pc, h.rsp, h.df, h.r13, h.r14, h.r15, h.keep, h.step⟩

/-- **`Log2Ceil`'s contract**, its code placed at `k`: from its entry (directive 1076),
`PutEach.HSpec` of `log2CeilM`. -/
theorem spec (hp : On ρ k c) {bits : Exec.BitsDest} {dst nbits floor : Nat} (hroom : Room ρ c.s (nbits + 2) 1) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S)
    (hSp : SpreadE ρ c.rt c.S) (hHB : HeapBaseE ρ c.rt c.S) (hcs : CacheSound c.s) (H : HandlerPre c)
    (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q bits dst nbits floor) (hnb : nbits ≤ 128) :
    Spec ρ k c bits dst nbits floor := by
  have T : Front.FCtx ρ k c bits dst nbits floor := ⟨hp, hE, hHB, hcs, Front.opre H hl2 hh⟩
  obtain ⟨-, hdst, -, hfl⟩ := hh
  refine ObsKit.hspec_of ((Front.entry_run T).bindR fun st h ↦ ?_)
  rcases h with hD | ⟨b, s1, hb, -, hrows, hbb, hcase⟩
  · exact .done _ hD
  have hw : (log2Word s1 b nbits).1 < 2 ^ 128 :=
    lt_of_lt_of_le (Body.log2Word_lt s1 b nbits) (Nat.pow_le_pow_right (by decide) hnb)
  have hk := Body.log2Word_keeps s1 b nbits
  have hr1 : Room ρ s1 (nbits + 1) 1 := hroom.bitsBase hb
  have tail := fun {st : MachineState} (hA : Front.AtEnd k c (log2Word s1 b nbits).1
      (log2Word s1 b nbits).2 st) ↦
    tail_run hp hE hO hG hSp H hl2 hdst hfl hw ((bitsBaseS_ranges hb).trans (Body.log2Word_ranges s1 b nbits))
      ((hr1.mono (Nat.le_of_eq (Nat.add_comm 1 nbits)) (Nat.le_refl 1)).uses (r := 1) (j := 0) (log2Word_uses s1 b nbits)) (hk.rows.trans hrows)
      (fun hlt ↦ l2_ok hb hlt) (fun hge ↦ l2_cell_err hb hge) hA
  rcases hcase with ⟨hn0, hH⟩ | ⟨rfl, hA⟩
  · exact (Body.loop_run hp hO hG H.toPieceCore (bitsBaseS_ranges hb) hr1 hnb hbb hn0 hH).bindR fun _ h ↦ h.elim
      (fun hE' ↦ tail (atEnd_of hE')) fun h ↦ .done _ (.inr (.inr h))
  · exact tail hA

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil
