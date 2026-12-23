module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowPut
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the write's contract

`write_spec`: `WriteSpec` (`Deref/Pieces.lean`) from the write's entry (6503): `Pc`'s and `Fp`'s
`g_note`, `g_pow` and `put` (`Write.PowPut`), and `Cell`'s `deref_cell` from its entry
(`cellEnt`, 6574) by `CellSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- **`Cell`'s contract**: from its entry (`cellEnt`, 6574) with the write's entry facts, the
bumps' entry (8317) with `deref_cell(a2, a3)` done, or a stop entry. -/
def CellSpec [Host] (k : Nat) (c : OpCtx) : Prop :=
  ∀ W : WCtx, W.c = c → WPre W → W.mode = .cell → ∀ st, AtW k W cellEnt (PEnt W) st →
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧
        BumpsPre c W.a2 W.a3 (W.s.derefCell W.a2 W.a3) st.data) ∨ AtStop st) st

end

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- **The write's contract**, `Cell`'s by `CellSpec`. -/
theorem write_spec (hp : Placed code k) (hI : CacheInsertSpec c.rt c.S) (hO : OverSpec c.rt c.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadSpec c.rt c.S) (hC : CellSpec k c) : WriteSpec k c := by
  intro hpc2 mode a2 a3 s m hM
  obtain ⟨σ1, h1, tb1, v32, H⟩ := exists_wpre hM
  refine (ent_write (W := ⟨c, mode, a2, a3, s, m, σ1, h1, tb1, v32⟩) hp hI hO hG hSp H
    hpc2).bind fun st h ↦ ?_
  rcases h with h | ⟨hm, hA⟩ | h
  · exact .done _ (.inl h)
  · have hm' : mode = .cell := hm
    subst hm'
    refine (hC _ rfl H rfl st hA).mono fun st h ↦ h.imp_left fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩
    rw [writeOf_cell]
    exact h2
  · exact .done _ (.inr h)

end

#guard_axioms write_spec

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
