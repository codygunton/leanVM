module

public import ProverX64V3Clmul.Execute.WalkMem.Loop

/-!
# `walk::<Mem>`'s loop: moving its states

The loop's states depend on the machine only through its memory, RSP and the direction flag
(`On.congr`, `Acc.congr`), and not on the run's step count, which the code keeps in a register
(`On.withSteps`, `Acc.withSteps`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints

public section

variable [Host] {c : Ctx} {a : Start} {s : LS} {L : Nat} {eb : List Region} {m m' : MachineData}

/-- The runtime's precondition reads the machine's memory and RSP. -/
theorem rtPre_congr {rt : Runtime} {S : Nat} {σ : RtState} (h : RtPre rt S σ m)
    (hd : m'.dmem = m.dmem) (hr : rspOf m' = rspOf m) : RtPre rt S σ m' := by
  unfold RtPre StackOk GotOffStack at *
  unfold scratchRet at *
  rw [hd, hr]
  exact h

/-- **The loop's state at another machine** of the same memory, RSP and direction flag. -/
theorem On.congr (h : On c s L m) (hd : m'.dmem = m.dmem) (hr : rspOf m' = rspOf m)
    (hdf : m'.df = m.df) : On c s L m' := by
  obtain ⟨hrsp, hal, hdf0, hrt, hc, ht, hh, hs⟩ := h
  refine ⟨hr.trans hrsp, hal, hdf.trans hdf0, rtPre_congr hrt hd hr, ?_, ?_, hd ▸ hh, hd ▸ hs⟩
  · unfold HintsConsts VtableOffStack VtableAt at *
    unfold ConstArea at *
    rw [hd, hr]; exact hc
  · unfold TableOffStack TableBlocksOffStack at *
    rw [hr]; exact ht

/-- **The run since the entry at another machine** of the same memory. -/
theorem Acc.congr (h : Acc c a s eb m) (hd : m'.dmem = m.dmem) : Acc c a s eb m' :=
  ⟨h.start, h.frame.congr hd, h.table, h.live, h.src⟩

/-- `Held` does not read the step count. -/
theorem Held.withSteps {d : DataMem} (h : Held c s d) (n : Nat) :
    Held c { s with r := { s.r with steps := n } } d :=
  ⟨h.mem, h.fp, h.nextFree, h.taken, h.rows, h.lanes, h.held, h.places, h.shared, h.table, h.live, h.mapped, h.disj, h.notOwned, h.got, h.offTable, h.lookups, h.consts, h.ro, h.reads, h.readsOk, h.jt, h.wconsts, h.roOk, h.pos, h.empty, h.stack⟩

/-- `On` does not read the step count. -/
theorem On.withSteps (h : On c s L m) (n : Nat) : On c { s with r := { s.r with steps := n } } L m := by
  obtain ⟨hrsp, hal, hdf, hrt, hc, ht, hh, hs⟩ := h
  exact ⟨hrsp, hal, hdf, hrt, hc, ht, hh.withSteps n, hs⟩

/-- `Acc` does not read the step count. -/
theorem Acc.withSteps (h : Acc c a s eb m) (n : Nat) :
    Acc c a { s with r := { s.r with steps := n } } eb m :=
  ⟨h.start, h.frame, h.table, h.live, h.src⟩

end

end ProverX64V3Clmul.Execute.WalkMem
