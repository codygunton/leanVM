module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushSt
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cert

/-!
# The push's blocks under a run (x86-64)

`Push.has`: a block of the table that the push builds is within the run's bytes; `Push.not_frozen`: it is no block of `bounded_dlog`'s table.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

public section

variable [Host] {E : RunCfg} {r : DC}

namespace DC

/-- **No byte of the push's blocks is frozen.** -/
theorem Push.not_frozen (hI : HIn E r.ctx) {b : PB} {σc : RtState} {nb : List Region} {d : MachineData} (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d)
    {y : Region} (hy : y ∈ nb) {q : BitVec 64} (hq : InRange y.1 y.2 q) : ¬ E.Frozen d.dmem q := fun hf ↦ by
  have hT := hI.frozen _ _ _ _ (H.held P hb).table (fun _ _ ↦ rfl) q hf
  have hfoot : Foot r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 q :=
    hT.elim (fun h ↦ .inr (.inl h)) fun ⟨y, hy, h⟩ ↦ .inl ⟨y, List.mem_append_right _ (by rw [hb.seg.step.g]; exact hy), h⟩
  obtain ⟨ho, -, hm⟩ := (hb.on P).foot hfoot
  rcases H.handed y hy with h | h
  · exact hb.foot_not_rb P hfoot ⟨y, mem_ob h, hq⟩
  · rcases (handed_byte h hq).1 with h | h | ⟨z, hz, hin⟩
    · exact ho h
    · exact not_isNone_of_isSome hm h
    · exact hb.foot_not_rb P hfoot ⟨z, mem_ob hz, hin⟩

/-- **A call in the push that writes `X`**, off the table, freezes nothing that it may write. -/
theorem Push.thaw (hI : HIn E r.ctx) {b : PB} {σc : RtState} {nb : List Region} {d : MachineData} (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d)
    (hr : rspOf d = r.c.R - 8#64) {X : BitVec 64 → Prop} (hX : ∀ q, X q → InRange (frameReg r.c.R).1 (frameReg r.c.R).2 q ∨ InRegions nb q) :
    Thaw E σc r.c.S d X := thaw_of hI.frozen (H.held P hb).table fun q hT hw ↦ by
  have hfoot : Foot r.c.sa b.h1 r.sZ r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh b.tb1 q :=
    hT.elim (fun h ↦ .inr (.inl h)) fun ⟨y, hy, h⟩ ↦ .inl ⟨y, List.mem_append_right _ (by rw [hb.seg.step.g]; exact hy), h⟩
  obtain ⟨ho, hs, hm⟩ := (hb.on P).foot hfoot
  have hob : ¬ InRegions r.ob q := fun ⟨y, hy, hin⟩ ↦ hb.foot_not_rb P hfoot ⟨y, mem_ob hy, hin⟩
  rcases hw with h | h | h | h
  · rcases H.own0 h with h | h | h
    · exact ho h
    · exact not_isNone_of_isSome hm h
    · exact hob h
  · exact hs ((hb.scratch_eq P).1 (RC.scratch_ret P hr h))
  · rcases hX q h with h | ⟨y, hy, hin⟩
    · exact foot_not_frame hb.seg.step.held (hb.frameOk P) hfoot h
    · rcases H.handed y hy with h | h
      · exact hob ⟨y, h, hin⟩
      · rcases (handed_byte h hin).1 with h | h | h
        · exact ho h
        · exact not_isNone_of_isSome hm h
        · exact hob h
  · exact not_isNone_of_isSome (H.kept _ hm) h

/-- **A block of the push is the run's.** -/
theorem Push.has (hR : E.Ok) (hI : HIn E r.ctx) {b : PB} {σc : RtState} {nb : List Region} {d : MachineData} (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d)
    {y : Region} (hy : y ∈ nb) : Has E d.dmem y.1 y.2 :=
  has_live hR (hI.rt ▸ H.frame.2.1) H.frame.2.2.1 (H.mem_live hy) fun _ hq ↦ Push.not_frozen hI P hb H hy hq

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
