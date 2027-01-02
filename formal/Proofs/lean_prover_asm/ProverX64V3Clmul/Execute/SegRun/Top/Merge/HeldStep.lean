module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.HeapBaseRun
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldModel
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsStep

/-!
# `merge`'s check of the next segment's first frame in `segments::run` (x86-64): the last segment

From `cHeld0` (`2528`) with the seeds checked (`HeldP`). For the last segment (`j + 1 = segments`)
nothing is held: `held`'s ends are `0` (the frame's words `160` and `36`), and the deltas are next
(`held0_last`, `cDelta0` with `DeltaP`). For any other, `Prediction::args(b)` is called next: not
proved here.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Trace (ofNat_toNat')

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

@[expose] public section

/-- **At `cDelta0`** (`2698`): the first four checks passed; the next output's address at the frame's
word `936`; `held`'s ends in the frame (`HeldW`); the window (ghost `46`) at the overlay's control
bytes. -/
def DeltaP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  SeedsP c s t yp p n j es' bl own tb lines g m ∧ SeedsOk c p n j yp ∧ HeldOk c p n j yp ∧
    WordAt m.dmem (c.R + 936#64) 8 (g 45 + 584#64).toNat ∧ HeldW c p n j yp m.dmem ∧
    WordAt m.dmem (g 45 + BitVec.ofNat 64 408) 8 (g 46).toNat

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-- **The last segment's fourth check** (`2528` to `2698`). -/
theorem held0_last [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hKR : KitRoOff c) (hg : BaseG c it g)
    (hlast : j + 1 = segmentCount n c.threads)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHeld0
      (HeldP c s t yp p n j es' bl own tb lines) g st c.rel) {R : MachineState → Prop}
    (kD : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cDelta0 (DeltaP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hR := regions_of hg (C := cHeld0) (rest := [outR]) rfl
  have hreg0 : (cHeld0.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR]; rfl
  have hreg13 : (cHeld0.regions g)[13]? = some (g 45, 584) := by rw [hR]; rfl
  have hb0 : (cHeld0.envAt c.k g st.data).base 0 = c.R - 8#64 := Env.base_eq (n := 2456) hreg0
  obtain ⟨hS, hsd, h936⟩ := hA.p
  obtain ⟨-, -, -, h176, _, _, hH, -⟩ := id hS
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, h240, -⟩ := hH.model
  obtain ⟨_, -, -, -, -, -, h72⟩ := hH.bounds
  have h72' : WordAt st.data.dmem (c.R + 72#64) 8 (j + 1) := by rw [hlast]; exact h72
  refine At2.walkB hp hA wHeld0 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨hS', k936⟩ := hS.leafHeld hL hA hreg0 hm wHeld0_within (by decide) (by decide) (by decide)
    obtain ⟨-, -, -, h176', _, _, hH', -, -, hEW, -⟩ := id hS'
    obtain ⟨ctrl, T, F⟩ := hH'.overF h176'
    have hcw : WordAt st'.data.dmem (g 45 + BitVec.ofNat 64 408) 8 ctrl.toNat := F.tab.ctrlW
    -- the overlay's control bytes' pointer, a word of output `j` the template knows
    have hc : WordAt st'.data.dmem (g 45 + BitVec.ofNat 64 408) 8 (g 54).toNat := by
      have hsoL := hm.sameOutside_within hA.wf wHeld0_within
      have hb13 : (cHeld0.envAt c.k g st.data).base 13 = g 45 := Env.base_eq (n := 584) hreg13
      refine wordAt_full8 fun i hi ↦ ?_
      have k : st.data.dmem.get? ((cHeld0.envAt c.k g st.data).base 13 + BitVec.ofNat 64 (408 + i)) =
          some (Sym.byteOf (g 54) i) :=
        sc_known hA (show (⟨13, 408, 8, .var 54⟩ : Write) ∈ cHeld0.words by simp [cHeld0,
          Serial.sc, hw, mw, outW]) (j := i) hi
      rw [hb13] at k
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← k]
      exact hsoL _ (not_inLim hA.wf hreg13 (lim := [(0, 44, 48), (0, 168, 172)]) (lo := 0) (hi := 584)
        (by decide) (by decide) (Nat.zero_le _) (by omega))
    have e54 : g 54 = ctrl := BitVec.eq_of_toNat_eq (hc.2.symm.trans hcw.2)
    have e46 : gOf [(46, .var 54)] (cHeld0.envAt c.k g st.data) 46 = ctrl := e54
    have hb14 : (cDelta0.envAt c.k (gOf [(46, .var 54)] (cHeld0.envAt c.k g st.data)) st'.data).base
        14 = ctrl := (Env.base_eq (n := 16) (show (cDelta0.regions
          (gOf [(46, .var 54)] (cHeld0.envAt c.k g st.data)))[14]? = _ from rfl)).trans e46
    have h0 : ∀ {o : Nat}, (∀ i < 4, findWrite 0 (o + 8 + i) wHeld0.S0.mem = some (.lit 0, i)) →
        o + 12 ≤ 2456 → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) 4 0 := fun {o} hf ho ↦ by
      have h := HeapBase.wordAt4_of_byteOf (x := 0#64) (by decide) (hm.bytesAt_write (v := .lit 0)
        (show (cHeld0.envAt c.k g st.data).regions[0]? = _ from hreg0) (o := o + 8) (n := 4)
        (by omega) hf)
      rw [show c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o from frame_add c o] at h
      exact h
    refine kD _ st' (hg.of_gOf (σ := [(46, .var 54)]) (env := cHeld0.envAt c.k g st.data) (by decide)
      fun _ ↦ rfl) (win_next (B := cDelta0) hL hg hA hm (rest := [(46, 16)]) (ro := [14])
      (al := [(ovC, 14, 0)]) (bd := [alignFact 14 16]) rfl rfl rfl rfl (by decide) (by decide) hpc
      (by decide) wHeld0_edges.1 wHeld0_cov h176' (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      ⟨hS'.move rfl rfl rfl rfl, hsd, heldOk_last hlast, WordAt.of_agree h936 k936,
        ⟨hEW, fun s2 gs2 g2 hrs2 _ ↦ ?_⟩, ?_⟩)
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st'.data.dmem (g 45) (gOf [(46, .var 54)] (cHeld0.envAt c.k g st.data) 46) 16
      rw [e46]
      have h := hH'.winGroup hL hKR h176' (a := 408) F.tab hH'.strOff.2.2 (G := 0) (.inl rfl)
      rwa [show ctrl + BitVec.ofNat 64 (16 * 0) = ctrl from BitVec.add_zero ctrl] at h
    · obtain rfl := List.mem_singleton.mp hq
      show g 54 = _ + BitVec.ofInt 64 0
      rw [hb14, e54]
      exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.mp hq
      exact align16 (by rw [hb14]; exact F.tab.align)
    · rw [lastOf_eq (hlast.trans (runSegs_len hrs2).symm)]
      exact ⟨h0 (o := 160) wHeld0_store.2 (by decide), h0 (o := 36) wHeld0_store.1 (by decide)⟩
    · show WordAt st'.data.dmem (g 45 + BitVec.ofNat 64 408) 8
        (gOf [(46, .var 54)] (cHeld0.envAt c.k g st.data) 46).toNat
      rw [e46]
      exact hcw
  · -- `Prediction::args`' call: not the last segment
    have hc1 : (SBool.cmp .eq .W64 (.load 0 248 8) (.load 0 80 8)).eval
        (cHeld0.envAt c.k g st.data) = false := hc.1
    simp only [SBool.eval] at hc1
    rw [show (Sym.load 0 248 8).eval (cHeld0.envAt c.k g st.data) = BitVec.ofNat 64 (j + 1) from
        frame_load hb0 (o := 240) h240,
      show (Sym.load 0 80 8).eval (cHeld0.envAt c.k g st.data) = BitVec.ofNat 64 (j + 1) from
        frame_load hb0 (o := 72) h72', eq64 (wordAt8_lt h240) (wordAt8_lt h240)] at hc1
    simp at hc1

end

#guard_axioms held0_last

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
