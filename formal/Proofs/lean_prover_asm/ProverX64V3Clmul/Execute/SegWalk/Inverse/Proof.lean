module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Dst
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.VRun
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Put
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the contract

`spec`: `Inverse.Spec` from the handler's precondition, the other copies of the program and the
pc (`HintLocals2`), the hint's fields and the callees' contracts. The handler's path, each piece
over the context at its own entry:

- the observe of `a = fp + value` and the cell `p = fp + dst` (`Inverse.Obs`, `Inverse.Dst`), to
  `vIn` (2019), or the error exit 9593 for either cell;
- the inverse (`Inverse.VRun`), over the context at `vIn` (`vctx`), to `VP` (2147);
- the put (`Inverse.Put`), over the context at `VP` (`putX`), to the next hint (250);

each piece's end the handler's (`HandlerEnd.after`), its step the handler's
(`PutKit.stepped_trans`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh AtP)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OD OW so sl)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (OPre)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The put's piece**: the handler's context at the put's entry `m` (after the observe, in the
runtime `σ1`, tables `h1`, `TABLE` `tb1`), the cell `p`, the word `invOr0 w`. -/
def putX (c : HCtx) (value dst : Nat) (σ1 : RtState) (h1 : SegHdrs) (tb1 : Option GPowHdr)
    (m : MachineData) : PCtx :=
  ⟨c.at σ1 h1 (so (X c value dst)) tb1 m, c.fp + dst,
    invOr0 (c.s.observe (c.fp + value)).1.word, []⟩

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value dst : Nat}

/-- **A step from the entry, then the inverse's step**: one step from the entry. -/
theorem step_trans (H : HFrame c) {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
    {tb1 : Option GPowHdr} {m1 m2 : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m1) (hr : rspOf m1 = c.R) (hown : s1.seg.own = c.s.seg.own)
    (hs2 : SegStep c.rt (c.S + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1
      (c.at σ1 h1 s1 tb1 m1).W σ1 h1 s1 tb1 m1 m2) :
    SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m2 := by
  have hsr : rspOf m1 = rspOf c.m0 := hr.trans H.rsp.symm
  refine (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 hown
    fun p hp hn ↦ absurd (by unfold scratchRet at hp ⊢; rwa [hsr]) hn).mono fun p hp ↦ ?_
  rcases hp with hp | hp | hp
  · exact hp
  · left
    unfold scratchRet at hp ⊢
    rwa [← hsr]
  · exact .inr hp

/-- **From `vIn`**: the inverse and the put, to the next hint with `HandlerNext`, or a stop
entry. -/
theorem from_vIn (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S)
    (hInv : InvE ρ) (hS : Field.Inv.invStack ≤ c.S)
    (H : OPre c 12 (fs value dst)) (ht : c.fp + value < maxCells) (hd : c.fp + dst < maxCells)
    {st : MachineState} (hV : AtP k (X c value dst) vIn (PV c value dst) st) :
    Eventually ρ.tr (fun st' ↦
      (st'.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept
          ((c.s.observe (c.fp + value)).2.put (c.fp + dst)
            (invOr0 (c.s.observe (c.fp + value)).1.word)) st'.data) ∨ ρ.Stp st') st := by
  obtain ⟨g, hA⟩ := hV
  obtain ⟨⟨⟨hg, hdf, σ1, h1, tb1, hsW, -⟩, hw⟩, h49⟩ := hA.p
  have HL := lpre H ht
  have hsr : SegMem.SameRanges c.s (so (X c value dst)) := SegMem.observe_ranges _ _
  have hroom1 : Room ρ (so (X c value dst)) 1 1 := hroom.uses (n := 1) (k := 1) (r := 1) (j := 0) (ProverAsm.Model.Segments.Uses.observe c.s (c.fp + value))
  have hs1 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1
      (so (X c value dst)) tb1 c.m0 st.data :=
    hsW.mono fun _ h ↦ ObsKit.wp_W H.toHFrame HL.frIn h
  have hr1 : rspOf st.data = c.R := PutKit.cut_rsp (rest := []) rfl rfl hA hg
  have hown : (so (X c value dst)).seg.own = c.s.seg.own := GetKit.so_seg_own
  have HF1 : HFrame (c.at σ1 h1 (so (X c value dst)) tb1 st.data) :=
    HFrame.at H.toHFrame hs1 hr1 hdf hown
  -- The handler's end at `vIn`.
  have hreg := PutKit.regions_eq (k := k) (B := vIn) (rest := []) rfl hg (d := st.data)
  have E1 : HandlerEnd c (fw c) kept st.data :=
    exit_endG H.toHFrame hA (by rw [hreg]; rfl) rfl
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hdf
      fun _ h hp ↦ ObsKit.dirty_fw H.toHFrame dirty_ok (by rw [hreg]; rfl) (by rw [hreg]; rfl) h hp
  -- The word read, the cell, the segment's word at `0(%rsp)`.
  have hwo : (c.s.observe (c.fp + value)).1 = (sl (X c value dst)).1 := GetKit.observe_fst (X := X c value dst)
  let v : VPiece.VC := ⟨c.at σ1 h1 (so (X c value dst)) tb1 st.data,
    (c.s.observe (c.fp + value)).1.word, c.fp + dst⟩
  have hb := PutKit.base_rs (k := k) (B := vIn) (rest := []) rfl (g := g) (d := st.data)
  have hsa : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have := PutKit.cut_word hA (r := 0) (off := 8) (n := 8) (v := .ptr 1 0)
      (by simp [vIn, mkCut, frameWords]) (x := c.sa.toNat)
      (by
        show ((vIn.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [hb.2, hg.sa, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl)
      c.sa.isLt
    have e : (X c value dst).d.R - 8#64 + BitVec.ofNat 64 8 = c.R := BitVec.sub_add_cancel _ _
    rwa [hb.1, hg.base, e] at this
  have VP : v.Pre :=
    { HF1 with
      stack := hS
      r13 := (hA.m.regs .r13 _ rfl).trans (hw.1.trans (by
        show _ = (c.s.observe (c.fp + value)).1.word.c0.lane.toBitVec; rw [hwo]))
      r14 := (hA.m.regs .r14 _ rfl).trans (hw.2.1.trans (by
        show _ = (c.s.observe (c.fp + value)).1.word.c1.lane.toBitVec; rw [hwo]))
      r12 := (hA.m.regs .r12 _ rfl).trans (hw.2.2.trans (by
        show _ = (c.s.observe (c.fp + value)).1.word.c2.lane.toBitVec; rw [hwo]))
      rbx := (hA.m.regs .rbx _ rfl).trans h49
      segW := hsa }
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 2019) := hA.pc
  subst hpc
  refine (VP.run (hp.at H.sites hs1 hsr hroom1) hInv).bindR fun st2 ⟨g2, hB⟩ ↦ ?_
  obtain ⟨hpc2, hr2, hdf2, hrbx, h13, h8, h14, h15, hsa2, w48, w56, w192, w200, w208, hk2, hM2⟩ :=
    VPiece.VC.out hB
  -- The inverse's step and end.
  have hsV := VP.step hk2 hM2
  have hs2 := step_trans H.toHFrame hs1 hr1 hown hsV
  have E2 : HandlerEnd (c.at σ1 h1 (so (X c value dst)) tb1 d) (fw c) kept st2.data :=
    { rsp := hr2
      saved := fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; exact h15
      df := hdf2
      keep := fun p hp hfw ↦ hM2 p fun hx ↦ hx.elim (fun h ↦ hfw (VP.wrF_fw h))
        fun h ↦ VP.ob_not_frame h hp }
  -- The put.
  let X' := putX c value dst σ1 h1 tb1 st2.data
  have HX : HFrame X'.d := HFrame.at H.toHFrame hs2 hr2 hdf2 hown
  have L : PutKit.LPre X' Put.fr alOs :=
    { HX with
      ex := fun _ h ↦ by cases h
      tlt := by simp only [X', putX, maxCells] at hd ⊢; omega
      frIn := PutKit.frIn_of HX Put.fr_ok
      osOk := Put.alOs_ok }
  have S : Put.StartAt X' :=
    { rbx := hrbx
      r13 := h13
      r8 := h8
      r14 := h14
      segW := hsa2
      w48 := w48
      w56 := w56
      w192 := w192
      w200 := w200
      w208 := w208
      df := hdf2
      ex := rfl }
  obtain ⟨d2, pc2⟩ := st2
  have hpc2' : pc2 = Host.addrOf (k + 2147) := hpc2
  subst hpc2'
  refine (Put.put_run (hp.at H.sites hs2 hsr hroom1) hO hG hSp L S).monoR fun st' h ↦ h.elim (fun ⟨g', hX⟩ ↦ .inl ⟨hX.pc, ?_⟩)
    .inr
  obtain ⟨hg', hdf', hst⟩ := hX.p
  have hregX := PutKit.regions_eq (k := k) (B := exit) (rest := []) rfl hg' (d := st'.data)
  have E3 : HandlerEnd X'.d (fw c) kept st'.data :=
    exit_endG HX hX (by rw [hregX]; rfl) rfl
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hdf'
      fun _ h hp ↦ ObsKit.dirty_fw HX Put.exit_dirty (by rw [hregX]; rfl) (by rw [hregX]; rfl) h hp
  exact { HandlerEnd.after (HandlerEnd.after E1 (c' := c.at σ1 h1 (so (X c value dst)) tb1 d) rfl rfl E2)
      (c' := X'.d) rfl rfl E3 with
    step := PutKit.stepped_trans H.toHFrame hown hs2 hr2 X' rfl (PutKit.frIn_of HX Put.fr_ok) hst }

/-- **`Inverse`'s contract**, from the handler's precondition, the other copies of the program and
the pc, the hint's fields and the callees' contracts; the segment's lists have room for its look and its store. -/
theorem spec (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S)
    (hInv : InvE ρ) (hS : Field.Inv.invStack ≤ c.S) (H : HandlerPre c)
    (hL : HintLocals2 c.m0.dmem c.R c.prog c.pc) (hh : HintAt c.m0.dmem c.q value dst) :
    Spec ρ k c value dst := by
  have HO := opre_of H hL hh
  refine (entry_run hp hE HO).bindR fun st h ↦ ?_
  rcases h with h | ⟨ht, _, hA⟩ | h
  · exact .done _ (.inr (.inl h))
  · refine (obs_done hp hO hG (lpre HO ht) hA).bindR fun st1 h1 ↦ ?_
    rcases h1 with ⟨_, h1⟩ | h1
    · refine (obs_pD hp HO ht h1).bindR fun st2 ⟨_, h2⟩ ↦ (pD_next hp hE HO ht h2).bindR
        fun st3 h3 ↦ ?_
      rcases h3 with ⟨hd, h3⟩ | ⟨hpc, hge, hEo⟩ | h3
      · exact (from_vIn hp hroom hO hG hSp hInv hS HO ht hd h3).monoR fun st' h ↦ h.elim
          (fun ⟨hpc, hN⟩ ↦ .inl ⟨hpc, ht, hd, hN⟩) fun h ↦ .inr (.inr (.inr h))
      · exact .done _ (.inr (.inr (.inl ⟨hpc, ht, hge, hEo⟩)))
      · exact .done _ (.inr (.inr (.inr h3)))
    · exact .done _ (.inr (.inr (.inr h1)))
  · exact .done _ (.inr (.inr (.inr h)))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.Inverse
