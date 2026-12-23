module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Words
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry

/-!
# `walk::<Mem>`'s hint handlers (x86-64): the hint's bytes after a step

A handler's walks read the hint's 40 bytes (region `5` of `hintEx`) at any point of the handler:
the plan's reads, which a `Step` from the entry keeps (`Step.reads_kept`). `HintPre.ex_ok` gives
`On.env_wf_ro`'s facts for `hintEx` there, `HintPre.word_kept` the hint's fields.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint)

@[expose] public section

variable [Host] {c : Ctx} {s s' : LS} {L L' i n : Nat} {hp sp : BitVec 64} {h : RHint} {sid : Nat}
  {m d : MachineData}

/-- The hint's bytes after a step from the entry. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.HintPre.kept (H : HintPre c s L i n hp sp h sid m) (hst : Step c s s' [] m d)
    (hon : On c s' L' d) :
    ∀ j < 40, d.dmem.get? (hintAt hp i + BitVec.ofNat 64 j) =
      m.dmem.get? (hintAt hp i + BitVec.ofNat 64 j) :=
  fun j hj ↦ hst.reads_kept H.on hon (H.hintReads.2 j hj)

/-- **The hint's region** after a step from the entry: mapped, not wrapping, apart from the loop's
fixed regions (`On.env_wf_ro`'s facts). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.HintPre.ex_ok (H : HintPre c s L i n hp sp h sid m) (hst : Step c s s' [] m d)
    (hon : On c s' L' d) :
    ∀ e ∈ hintEx hp i, (Mapped d.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2 := by
  intro e he
  rw [hintEx, List.mem_singleton] at he
  subst he
  refine ⟨⟨fun j hj ↦ ?_, H.hintReads.1⟩, H.hint_apart⟩
  rw [H.kept hst hon j hj]
  exact H.hintMapped j hj

/-- **A field of the hint** after a step from the entry. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.HintPre.word_kept (H : HintPre c s L i n hp sp h sid m) (hst : Step c s s' [] m d)
    (hon : On c s' L' d) {o w v : Nat} (hw : WordAt m.dmem (hintAt hp i + BitVec.ofNat 64 o) w v)
    (hle : o + w ≤ 40) : WordAt d.dmem (hintAt hp i + BitVec.ofNat 64 o) w v :=
  hw.of_agree fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact H.kept hst hon _ (by omega)

end

end ProverX64V3Clmul.Execute.WalkMem.E2
