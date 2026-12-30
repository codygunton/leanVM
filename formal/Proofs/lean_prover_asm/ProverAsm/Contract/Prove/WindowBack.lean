module

public import ProverAsm.Contract.Prove.ColdJoin
import ProverAsm.Heavy

/-!
# The window at 1856 for the build's own start

The run with no pool at 118 is taken at the runtime that owns the hole, and after a setup from a moved start. Here its
window
(`Cx.Window`) is turned into one at the runtime `rt`, for the start that the caller has.

- `ColdWindow.unhole`, `StateWindow.unhole`: the two windows at `rt`;
- `Cx.Window.back`: the window of the joined run. After a setup the committed stack is in no block of the caller's
start either.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Runtime

public section

variable [Host] {rt : Runtime} {S n off : Nat} {σ0 σ σw : RtState} {tb pool wp cell : BitVec 64} {line : BitVec 64 ×
    Nat} {T : Nat}
  {sc : Scratches} {a : BuildArgs} {d0 : DataMem} {m0 m : MachineData}

theorem WindowCore.unhole (h : WindowCore (holeRt rt d0) S σ0 (withHole σ d0) a m0 m) (hr : RtPre rt S σ m) :
    WindowCore rt S σ0 σ a m0 m :=
  { h with
    runtime := hr
    frame := { h.frame with own := fun i hi ↦ not_own_of_withHole (h.frame.own i hi) } }

/-- **The window with no pool at `rt`**, from the one with the hole owned. -/
theorem ColdWindow.unhole (h : ColdWindow (holeRt rt d0) S (withHole σ0 d0) σw n tb off line a m0 m) :
    ∃ σ, ColdWindow rt S σ0 σ n tb off line a m0 m := by
  obtain ⟨σ, rfl, hr, -⟩ := rtPre_hole h.runtime
  have hc := h.cold
  have ha : RtAt rt σ m.dmem := by
    obtain ⟨σ2, e, h2, -⟩ := rtAt_hole hc.run
    exact ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩
  exact ⟨σ, {
    toWindowCore := { WindowCore.unhole h.toWindowCore hr with threads := h.threads, stackNew := h.stackNew }
    topology := h.topology
    cold := { hc with
      run := ha
      scratch := tlsScratch_unhole hc.scratch
      image := fun r hr ↦ ⟨(hc.image r hr).1, fun q hq ↦ ⟨not_own_of_withHole ((hc.image r hr).2 q hq).1,
          ((hc.image r hr).2 q hq).2⟩⟩ }
    scratch := h.scratch }⟩

/-- **The window with a pool at `rt`**, from the one with the hole owned. -/
theorem StateWindow.unhole (h : StateWindow (holeRt rt d0) S σ0 σw T pool wp cell tb sc a m0 m) :
    ∃ σ, StateWindow rt S σ0 σ T pool wp cell tb sc a m0 m := by
  obtain ⟨σ, rfl, hr, -⟩ := rtPre_hole h.runtime
  exact ⟨σ, {
    toWindowCore := WindowCore.unhole h.toWindowCore hr
    ready := poolReady_unhole h.ready
    places := fun hT ↦ ⟨(h.places hT).start, (h.places hT).lines, (h.places hT).cells, (h.places hT).words⟩
    placed := ⟨h.placed.scratch, h.placed.starts, h.placed.tables, h.placed.buffers⟩
    scratch := h.scratch
    offPool := h.offPool }⟩

/-- **The window of the joined run, for the caller's start and the runtime `rt`**: with no pool, or with one, from a
moved start `m1`. -/
theorem Cx.Window.back {c : Cx} (hrt : c.rt = holeRt rt c.m0.dmem)
    (hσ : c.σ0 = withHole σ0 c.m0.dmem) {cut : MachineData} (h : c.Window cut) :
    (∃ σ, ColdWindow rt c.S σ0 σ c.n c.tb c.off c.line c.a0 c.m0 cut) ∨
      ∃ σ rt₀ σ1 p wp sc i m1, StateWindow rt c.S σ1 σ c.n p wp c.cell c.tb sc { c.a with inputs := i } m1 cut ∧
        BuildPreAt none rt₀ c.S σ1 c.n p wp c.cell c.tb sc proveBuildLoc { c.a with inputs := i } m1 ∧ rspOf m1 = rspOf
            c.m0 ∧
        sc.tbs 0 = c.tb ∧ sc.off = c.off ∧ (stackBuf cut, 8 * frameWord cut 904) ∉ σ0.live := by
  rcases h with ⟨σw, W⟩ | ⟨rt₀, σ1, T, p, wp, sc, a1, m1, σw, St, hL, W⟩
  · rw [hrt, hσ] at W
    exact .inl (ColdWindow.unhole W)
  · obtain ⟨a2, gone, ha, ⟨i, rfl⟩, -, hln, F, K⟩ := St.kept
    obtain rfl : a2 = c.a := ha.resolve_right fun h ↦ by subst h; exact hL rfl
    obtain rfl := St.count
    rw [hrt] at W
    obtain ⟨σ, W⟩ := StateWindow.unhole W
    refine .inr ⟨σ, rt₀, σ1, p, wp, sc, i, m1, W, St.pre, by unfold rspOf; rw [St.regs], F.tbs, St.off, fun hb ↦ ?_⟩
    have hb : (stackBuf cut, 8 * frameWord cut 904) ∈ c.σ0.live := by rw [hσ]; exact hb
    have hp := (W.runtime.2.2.1.2.2 _ W.stackLive).2.2.2.2.1
    exact W.stackNew ((em ((stackBuf cut, 8 * frameWord cut 904) ∈ gone)).elim
        (fun hg ↦ hln rfl _ hg hp) fun hg ↦ K.live _ hb hg)

end

#guard_axioms Cx.Window.back

end ProverAsm.Contract.Prove.EntryImage
