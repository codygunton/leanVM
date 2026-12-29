module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAtMore
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWinDef

/-!
# Part of `EnvWin` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWin`:
`toCounts`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

open ProverX64V3Clmul.Execute.SegRun (slot)

public section

variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j L : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st st' : MachineState} {ob : BitVec 64}

/-- **Every event replayed: into the counts** (`3480`), from a leaf without writes of a cut `A` whose words
are the merge's (`mw`; `3022` with `wEvents0_edges.1`, `3064` with `wJ3064_edges.1`). -/
theorem EvAt.toCounts [ObPin] (hL : Layout c) (hK : KitImage c) {m : Mem GPow}
    (h : EvAt c i s t yp p n j es' bl own ab σ tb [] m st) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) (h54 : (⟨13, 408, 8, .var 54⟩ : Write) ∈ A.words)
    (h55 : (⟨13, 416, 8, .var 55⟩ : Write) ∈ A.words) (h176 : WordAt st.data.dmem (c.R + 176#64) 8
      (g 45).toNat) {S : SState} (hm : Match (A.envAt c.k g st.data) S st'.data) (hmem : S.mem = [])
    (hpc : st'.pc = Host.addrOf (c.k + 3480))
    (hok : edgeOk2 [(46, .var 54)] A cCounts0 14 S Serial.writable = true)
    (hcov : (A.dirty ++ Serial.writable).all (covered [(46, .var 54)] [] A cCounts0) = true) :
    ∃ g', BaseG c it g' ∧ EvAt c 3480 s t yp p n j es' bl own ab σ tb [] m st' ∧
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g' st' c.rel := by
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  obtain ⟨s', gs, w, gj, ob, obl, hO, -⟩ := id h.model
  have h45 : g 45 = slot ob j :=
    BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have w54 := out_word hg hA hrs (o := 408) (v := 54) h54
  have w55 := out_word hg hA hrs (o := 416) (v := 55) h55
  rw [h45] at w54 w55
  obtain ⟨hW, hal⟩ := h.env.overGroup hL hK hO w54 w55 (G := 0) (.inl rfl)
  rw [show g 54 + BitVec.ofNat 64 (16 * 0) = g 54 from BitVec.add_zero _] at hW
  set E := A.envAt c.k g st.data
  have e46 : gOf [(46, .var 54)] E 46 = g 54 := rfl
  have hb14 : (cCounts0.envAt c.k (gOf [(46, .var 54)] E) st'.data).base 14 = g 54 :=
    (Env.base_eq (n := 16) (show (cCounts0.regions (gOf [(46, .var 54)] E))[14]? = _ from rfl)).trans
      e46
  have hA' : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True)
      (gOf [(46, .var 54)] E) st' c.rel := by
    refine win_next (B := cCounts0) hL hg hA hm (rest := [(46, 16)]) (ro := [14])
      (al := [(ovC, 14, 0)]) (bd := [alignFact 14 16]) rfl rfl rfl rfl (by decide) (by decide) hpc
      (by decide) hok hcov (by rw [hdm]; exact h176) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      trivial
    · obtain rfl := List.mem_singleton.mp hq
      show WinOk c st'.data.dmem (g 45) (gOf [(46, .var 54)] E 46) 16
      rw [e46, hdm, h45]
      exact hW
    · obtain rfl := List.mem_singleton.mp hq
      show g 54 = _ + BitVec.ofInt 64 0
      rw [hb14]
      exact (BitVec.add_zero _).symm
    · obtain rfl := List.mem_singleton.mp hq
      exact align16 (by rw [hb14]; exact hal)
  exact ⟨_, hg.of_gOf (σ := [(46, .var 54)]) (env := E) (by decide) fun _ ↦ rfl,
    h.atPc hdm (base_of_at2 hA' rfl hL (hm.df.trans h.env.base.df)
      (by rw [hdm]; exact h.env.base.sofar)), hA'⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
