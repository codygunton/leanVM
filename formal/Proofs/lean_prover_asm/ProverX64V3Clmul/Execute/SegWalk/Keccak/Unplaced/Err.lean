module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.ErrWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.HeadRun
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: an output cell past
`MAX_CELLS`

From the cell past `2^28` (`ErrLeaf`, 7348, the machine after `j` writes): the entry cut `eE`
(`ErrKit.entry_at`, the words the program and the pc), `ExecError::new` of `OutOfMemory`
(`ErrKit.err_call_at`, the error at `1536(%rsp)`), the niche's `jne` to `.LBB520_1609` (10166)
with `ErrOut` (`ErrKit.err_out`, RAX and EBX); the model's write `OutOfMemory` (`unplaced_run`,
`base + written` past `MAX_CELLS`); or a stop entry in the call.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells keccakWriteS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (frameBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit (AtL zAt)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **An output cell past `MAX_CELLS`**: from `ErrLeaf` after `j < written` writes, the error exit
10166 with the model's `OutOfMemory`, or a stop entry. -/
theorem err_goal (hp : KOn ρ k c la) (hE : ExecErrorNewE ρ c.rt c.S) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (hpl : flags.place = none) {lanes : KeccakState}
    {w : List Nat × UInt64} {s0 : SegMem GPow} {base j : Nat} (hj : j < flags.written) (hb : base ≤ maxCells)
    (hge : maxCells ≤ base + j)
    (hrm : Room ρ (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) 1 1) {st : MachineState}
    (L : ErrLeaf k c la hk ks lanes (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) st) :
    Eventually ρ.tr (Goal ρ k c la hk ks lanes flags w base s0) st := by
  have H := P.toOpPre
  have herr : keccakWriteS base flags (keccakF1600 lanes) s0 = .error .outOfMemory := by
    rw [unplaced_run _ hpl hb]
    simp only [show ¬ base + flags.written ≤ maxCells by omega, ↓reduceIte]
  set sj := wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j with hsj
  obtain ⟨σ1, h1, tb1, hk', A⟩ := L.mid.atL P
  have HZ := A.hframe H
  have hU := A.under hp P.readsOff hrm
  have hg := CellsKit.gE_gh HZ 0
  have hprog : WordAt st.data.dmem (c.R + BitVec.ofNat 64 128) 8 c.prog :=
    ErrKit.kept_word H L.mid.toOpEnd (by decide) (by decide) (by decide) H.locals.progW
  have hpcW : WordAt st.data.dmem (c.R + BitVec.ofNat 64 136) 4 c.pc :=
    ErrKit.kept_word H L.mid.toOpEnd (by decide) (by decide) (by decide) H.locals.pcW
  have hA := ErrKit.entry_at (k := k) HZ (xo := 1800) (x := 0) (ws := eWords)
    (fun h ↦ absurd h (by decide)) (fun _ ↦ hprog) (fun _ ↦ hpcW) (fun h ↦ absurd h (by decide))
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) (dl := eDl) (i := 7348)
    (ret := 7356) (regs := [(.rsp, .ptr 0 8)]) (fun p hp ↦ .inl (List.mem_singleton.1 hp))
    (fun w hw ↦ by
      simp only [eWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        simp [ErrKit.entryWords, CellsKit.knownWords, CellsKit.frameWords]) []
  have hst : st = ⟨st.data, Host.addrOf (k + 7348)⟩ := by rw [← L.pc]
  rw [hst]
  refine hU.walk hA (hU.cut_rs rfl hg.base _) wEr_leaves ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  obtain ⟨hok, hlim, hcov, hlF, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_eCall
  have hreg : (eE.envAt k (CellsKit.gE (zAt c σ1 h1 sj tb1 st.data) 0) st.data).regions =
      [((zAt c σ1 h1 sj tb1 st.data).R - 8#64, frameBytes + 8)] := by
    rw [CellsKit.regions_rs (k := k) rfl, hg.base]
  have ht := CellsKit.tag_at (z := zAt c σ1 h1 sj tb1 st.data) hm hreg (o := 1936) (t := 6)
    (by decide) (by decide) htag
  refine (ErrKit.err_call_at (z := zAt c σ1 h1 sj tb1 st.data) (Q := fun g ↦ g 17 = c.R - 8#64)
    hU hE HZ (A.errReads H P.readsOff) (A := eE) rfl rfl hA hg.base hg.prog L.mid.df
    (fun _ _ ↦ rfl) (fun _ ↦ hg.base) hm hpc1 hok hlim hcov hlF hrsp hrdi hrcx hrsi
    (by decide) (by decide) (.inl (by decide)) (by decide) (by decide) ht).bindR fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hs
  · obtain ⟨hw0, hr0, h15, hax, hbx, hdlK⟩ := ok_eExit
    refine hU.walk hA2 (hU.cut_rs rfl hA2.p.1 _) wEa_leaves ⟨trivial, trivial, trivial⟩
      ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    · obtain ⟨hm3, -, hpc3⟩ := hl
      have hO := ErrKit.err_out (e := 10166) H P.lanes A (Q := fun g ↦ g 17 = c.R - 8#64)
        (fun h ↦ h) hdlK hA2 hm3 hw0 hr0 h15 rfl (by decide) hax hbx (fun h ↦ h)
      exact .done _ (.inr (.inl ⟨.outOfMemory, herr, 10166, List.mem_singleton_self _, hpc3,
        hO⟩))
    · exact absurd ((FrameAddress.niche_ne hA2.p.2.2.1).symm.trans hl.2.1.1) (by decide)
  · exact .done _ (.inr (.inr hs))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
