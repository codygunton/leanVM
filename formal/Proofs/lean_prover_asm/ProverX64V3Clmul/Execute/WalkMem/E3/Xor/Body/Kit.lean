module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Common
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): moving `XRun` between cuts

- `XRun.next'`: a step to `s'` at `m'` keeping the locals but the iteration's (`KeepsLocals false`)
  and the bytecode count's slot carries the cut.
- `XRun.next`: a step keeping the frame above `R`; `XRun.same`: a leaf that wrote nothing.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

/-- **The cut carried** by a step to `s'` at `m'` that keeps the locals (`KeepsLocals false`) and
the bytecode count's slot. -/
theorem XRun.next' (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m') (hk : KeepsLocals c false m m')
    (hcount : WordAt m'.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)) :
    XRun c s0 L m0 s' m' where
  on := hon
  step := Step.trans h0 h.on h.step hst
  keeps := fun p hp ↦ (hk p (.inl hp)).trans (h.keeps p hp)
  pc := wordAt_keep h.pc fun p hp ↦ hk p (.inr (.inl (.inl hp)))
  program := wordAt_keep h.program fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inr (.inr
    (.inl hp))))))))
  steps := wordAt_keep h.steps fun p hp ↦ hk p (.inr (.inl (.inr (.inr (.inr (.inl hp))))))
  count := hcount

/-- **The cut carried** by a step that keeps the frame above `R`. -/
theorem XRun.next (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m')
    (hfr : ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p) :
    XRun c s0 L m0 s' m' :=
  have hnw := h.on.frame_noWrap
  h.next' h0 hon hst (fun p hp ↦ hfr p (local_above hnw hp))
    (wordAt_keep h.count fun p hp ↦ hfr p (slot_above hnw (by decide) (by decide) hp))

/-- **A leaf that wrote nothing**, RSP `R`: the cut carried. -/
theorem XRun.same (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {m' : MachineData}
    (hd : m'.dmem = m.dmem) (hrsp : rspOf m' = c.R) (hdf : m'.df = m.df) : XRun c s0 L m0 s m' :=
  h.next h0 (h.on.congr hd (hrsp.trans h.on.rsp.symm) hdf)
    (Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim))
    fun p _ ↦ by rw [hd]

/-- **The cut carried** by a step that keeps the fixed locals, given the words it keeps. -/
theorem XRun.of_slots (h0 : On c s0 L m0) (h : XRun c s0 L m0 s m) {s' : LS} {m' : MachineData}
    (hon : On c s' L m') (hst : Step c s s' [] m m') (hk : KeepsSlots c m m')
    (h20 : WordAt m'.dmem (c.slot 20) 4 s0.r.pc)
    (h72 : WordAt m'.dmem (c.slot 72) 8 c.ph.program.toNat)
    (h1232 : WordAt m'.dmem (c.slot 1232) 8 s0.r.steps)
    (h1264 : WordAt m'.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)) :
    XRun c s0 L m0 s' m' :=
  ⟨hon, Step.trans h0 h.on h.step hst, fun p hp ↦ (hk p hp).trans (h.keeps p hp), h20, h72, h1232,
    h1264⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
