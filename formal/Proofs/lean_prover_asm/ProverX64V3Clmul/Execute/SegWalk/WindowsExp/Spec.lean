module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Tail
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Loop
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64): its contract

`spec`: from the handler's entry (directive 423) under `HandlerPre`, the hint's fields (`HintAt`)
and the loop's locals (`HintLocals2`), `Spec` (`PutEach.HSpec` of `windowsExpM`), given its
callees' contracts and the hint's shape: the windows in the word (`WinBound`) and `width ≤ 64`.
Under these the handler's two internal panics (the bound's assert at `.LBB520_1685`, 10592, and
the bit's index past 192 at `.LBB520_1687`, 10600) are dead.

- the value's cell past `MAX_CELLS`: the error exit 9593 (`Obs.entry_run`);
- else the observe (`Obs.obs_done`), the bits' base (9580 on its fault), `count = 0` to the next
  hint, else the windows' loop from its head (`head0_of`, `Loop.loop_run`) to the next hint.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt out_frame)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF regions_rs base_rs cut_rsp)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OW sl)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (bitsTag bitsOff)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value pos start width count : Nat} {dest : Exec.BitsDest}

/-- **`ObsKit`'s precondition** from the handler's, the loop's locals and the hint's fields. -/
theorem opre (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value dest pos start width count) :
    ObsKit.OPre c 32 (Obs.fs value dest pos start width count) where
  toHandlerPre := H
  locals2 := hl2
  fields f hf := by
    obtain ⟨hv, hb, hp, hs, hw, hn⟩ := hh
    have ht : WordAt c.m0.dmem (c.q + 24#64) 4 (bitsTag dest) := by cases dest <;> exact hb.1
    have ho : WordAt c.m0.dmem (c.q + 28#64) 4 (bitsOff dest) := by
      have e : c.q + 28#64 = c.q + 24#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
      rw [e]
      cases dest <;> exact hb.2
    simp only [Obs.fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hv, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hp, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hw, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ht, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ho, by dsimp only; omega, by dsimp only; omega⟩
  nLe := by decide

/-- **At the windows' loop's head on entry** (`Obs.headO`): the loop's head after `0` windows,
the word the observed one, the bits' base `bb`. -/
theorem head0_of (HO : ObsKit.OPre c 32 (Obs.fs value dest pos start width count))
    {s1 : SegMem GPow} {bb : Nat} (hbb : bb + pos + count ≤ maxCells) (hc32 : count < 2 ^ 32)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH Obs.headO (fun g m ↦
      PF (Obs.X c value dest pos start width count) Obs.fr s1 (fun _ ↦ True) g m ∧
        OW (Obs.X c value dest pos start width count) g ∧ g 49 = BitVec.ofNat 64 bb ∧
        g 36 = BitVec.ofNat 64 count) g st) :
    Loop.HeadAt k c s1 ⟨(sl (Obs.X c value dest pos start width count)).1.word, bb, count, start,
      width, pos⟩ 0 st := by
  set XX := Obs.X c value dest pos start width count with hXX
  have H := HO.toHandlerPre
  have HF := H.toHFrame
  obtain ⟨⟨hg, hdf, σ', h', tb', hsW, -⟩, hw, h49, h36⟩ := hA.p
  have ho := ObsKit.ogh hg
  have hA' : At2 k XX.d.m0 8 (Out XX.d) NoH Obs.headO _ g st := hA
  have hb28 : bb ≤ 2 ^ 28 := by unfold maxCells at hbb; omega
  have hreg := regions_rs (k := k) (B := Obs.headO) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (Obs.headO.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1 : (Obs.headO.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hfw : ∀ {off n : Nat} {v : Sym} {x : Nat}, (⟨0, off, n, v⟩ : Write) ∈ Obs.headO.words →
      8 ≤ off → (v.eval (Obs.headO.envAt k g st.data)).toNat = x → x < 256 ^ n →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 (off - 8)) n x :=
    fun hw h8 hx hxn ↦ Loop.frame_word (X := XX) (rest := []) rfl hA' hg hw h8 hx hxn
  refine
    { pc := hA.pc
      rsp := cut_rsp (X := XX) (B := Obs.headO) (rest := []) rfl rfl hA' hg
      df := hdf
      rbp := ?_, r15 := ?_
      segW := ?_
      iW := hfw (off := 32) (v := .lit 0) (by decide) (by decide) rfl (by decide)
      qW := hfw (off := 40) (v := .var 50) (by decide) (by decide)
        (by show (g 50).toNat = _; rw [ho.q]) (lt_of_lt_of_eq c.q.isLt (by decide))
      l0W := hfw (off := 56) (v := .var 24) (by decide) (by decide)
        (by show (g 24).toNat = _; rw [hw.1]; rfl) (lt_of_lt_of_eq (UInt64.toNat_lt _) (by decide))
      l1W := hfw (off := 64) (v := .var 25) (by decide) (by decide)
        (by show (g 25).toNat = _; rw [hw.2.1]; rfl)
        (lt_of_lt_of_eq (UInt64.toNat_lt _) (by decide))
      bbW := hfw (off := 152) (v := .var 49) (by decide) (by decide)
        (by
          show (g 49).toNat = _
          rw [h49]
          exact toNat_ofNat_lt (by omega))
        (by show bb < 256 ^ 8; omega)
      cntW := hfw (off := 168) (v := .un .trunc .W32 (.var 36)) (by decide) (by decide)
        (by
          rw [PutKit.trunc_eval (env := Obs.headO.envAt k g st.data) (e := .var 36) h36 hc32]
          exact toNat_ofNat_lt (by omega))
        (by omega)
      keep := ?_
      step := ⟨σ', h', tb', hsW.mono fun _ h ↦ ObsKit.wp_W (X := XX) HF
        (PutKit.frIn_of HF Obs.fr_ok) h⟩ }
  · show st.data.regs.get64 .rbp = _
    rw [hA.m.regs .rbp (.var 26) (by decide)]
    exact hw.2.2
  · show st.data.regs.get64 .r15 = _
    rw [hA.m.regs .r15 (.var 15) (by decide)]
    exact hA.fixed.regs .r15
  · have := hfw (off := 8) (n := 8) (v := .ptr 1 0) (by decide) (by decide) (x := c.sa.toNat)
      (by
        show ((Obs.headO.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [(base_rs (k := k) (B := Obs.headO) (rest := []) rfl).2, hg.sa,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl)
      (lt_of_lt_of_eq c.sa.isLt (by decide))
    rwa [show BitVec.ofNat 64 (8 - 8) = 0#64 from rfl, BitVec.add_zero] at this
  · intro p hp hn
    refine hA.frame p fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hn (ObsKit.dirty_fw HF Obs.dirty_ok h0 h1 h hp)
    · exact h
    · have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8)
          (by have := H.on.rt.1.1; rw [H.rsp] at this; omega)
      have hpF : c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 2808 := by
        have := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
        rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, e8] at this
        exact this
      obtain ⟨j, hj, hpj⟩ := addr_of_range (b := c.R - 8#64) (n := 2808) (a := p)
        (by rw [e8]; omega) (by rw [e8]; omega)
      rw [hpj] at h
      exact out_frame HF j hj h
    · have hm : (c.m0.dmem.get? p).isSome := mapped_byte H.frame.mapped hp
      unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm

/-- **The loop's continuation** (`Obs.LoopK`): from the loop's head on entry, the windows' loop to
the next hint with the model's result. -/
theorem loopK (T : Obs.TCtx ρ k c value dest pos start width count) (hw64 : width ≤ 64)
    (hwin : WinBound start width count) : Obs.LoopK ρ k c value dest pos start width count := by
  intro bb s1 hres hsr hr1 hbb hn0 g st hA
  have hc32 : count < 2 ^ 32 := T.lt32 (o := 20) (v := count) (by simp [Obs.fs])
  have L : Loop.LCtx ρ k c s1 ⟨(sl (Obs.X c value dest pos start width count)).1.word, bb, count,
      start, width, pos⟩ :=
    { hp := T.hp, hO := T.hO, hG := T.hG, hSp := T.hSp, H := T.H.toHandlerPre
      posW := T.field (o := 8) (by simp [Obs.fs])
      startW := T.field (o := 12) (by simp [Obs.fs])
      widthW := T.field (o := 16) (by simp [Obs.fs])
      cnt32 := hc32, w64 := hw64, win := hwin, cells := hbb, rng := hsr, room := hr1 }
  refine (Loop.loop_run L hn0 (head0_of T.H hbb hc32 hA)).monoR fun st' h ↦ ?_
  rcases h with ⟨hpc, hN⟩ | h
  · exact .inl ⟨hpc, _, hres, hN⟩
  · exact .inr (.inr h)

/-- **`WindowsExp`'s contract**, its code placed at `k`: from its entry (directive 423),
`PutEach.HSpec` of `windowsExpM`, the windows in the word (`WinBound`) and `width ≤ 64`. -/
theorem spec (hp : On ρ k c) (hroom : Room ρ c.s 3 1) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S)
    (hSp : SpreadE ρ c.rt c.S) (hHB : HeapBaseE ρ c.rt c.S) (hcs : CacheSound c.s) (H : HandlerPre c)
    (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value dest pos start width count)
    (hwin : WinBound start width count) (hw64 : width ≤ 64) :
    Spec ρ k c value dest pos start width count := by
  have HO := opre H hl2 hh
  refine ObsKit.hspec_of ((Obs.entry_run hp hE HO hwin).bindR fun st h ↦ ?_)
  rcases h with ⟨hge, hpc, hEo, hR⟩ | ⟨ht, g, hA⟩ | hst
  · exact .done _ (.inr (.inl ⟨9593, by decide, hpc, _, _, c.s, we_cell_err hge, rfl, hEo,
      fun _ ↦ hR⟩))
  · have T : Obs.TCtx ρ k c value dest pos start width count := ⟨hp, hE, hO, hG, hSp, hHB, hcs, HO, ht, hroom⟩
    exact (Obs.obs_done hp hO hG (Obs.lpre HO ht) hA).bindR fun st' h' ↦
      h'.elim (fun ⟨_, hB⟩ ↦ Obs.obs_run T (loopK T hw64 hwin) hB) fun h ↦ .done _ (.inr (.inr h))
  · exact .done _ (.inr (.inr hst))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp
