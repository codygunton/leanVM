module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowPut
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Tails
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the write's contract

`write_spec`: `WriteSpec` (`Deref/Pieces.lean`) from the write's entry (6503): `Pc`'s and `Fp`'s
`g_note`, `g_pow` and `put` (`Write.PowPut`), and `Cell`'s `deref_cell` from its entry
(`cellEnt`, 6574) by `CellSpec`.

`cell_spec`: `CellSpec` from `Cell`'s prologue (`CellPreSpec`: the event `Link` unless both cells
are own, the slots of `a2` and `a3`, `cellPre`) and its three tails (`Write.Tails`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (Cell)

@[expose] public section

/-- **`Cell`'s contract**: from its entry (`cellEnt`, 6574) with the write's entry facts, the
bumps' entry (8317) with `deref_cell(a2, a3)` done, or a stop entry. -/
def CellSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ W : WCtx, W.c = c → WPre W → Room E W.s 2 3 → W.mode = .cell → ∀ st, AtW k W cellEnt (PEnt W) st →
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧
        BumpsPre c W.a2 W.a3 (W.s.derefCell W.a2 W.a3) st.data) ∨ E.Stp st) st

/-- **`deref_cell`'s prologue**: the event `Link` unless both cells are own, then the slots of
`a2` and `a3`: their cells and the machine after both. -/
def cellPre (s : SegMem GPow) (a2 a3 : Nat) : Cell × Cell × SegMem GPow :=
  let s1 := if !(s.own a2 && s.own a3) then s.event (.link a2 a3) else s
  ((s1.slot a2).1, ((s1.slot a2).2.slot a3).1, ((s1.slot a2).2.slot a3).2)

/-- **`Cell`'s prologue's contract**: from its entry (`cellEnt`, 6574), with `cellPre`'s cells
`c2`, `c3` and machine `s3`, one of the three tails' entries under `TailPre` (`c2` written: 7133,
its word at `528(%rsp)`; else `c3` written: 7153, its word at `192(%rsp)`; else 7194), or a stop
entry. -/
def CellPreSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ W : WCtx, W.c = c → WPre W → Room E W.s 2 3 → W.mode = .cell → ∀ st, AtW k W cellEnt (PEnt W) st →
    Eventually E.tr
      (fun st ↦ (∃ v32, TailPre c W.a2 W.a3 v32 (cellPre W.s W.a2 W.a3).2.2 st.data ∧
        ((st.pc = Host.addrOf (k + 7133) ∧ (cellPre W.s W.a2 W.a3).1.state = .written ∧
            WordE st.data.dmem (c.R + 528#64) (cellPre W.s W.a2 W.a3).1.word) ∨
          (st.pc = Host.addrOf (k + 7153) ∧ (cellPre W.s W.a2 W.a3).1.state ≠ .written ∧
            (cellPre W.s W.a2 W.a3).2.1.state = .written ∧
            WordE st.data.dmem (c.R + 192#64) (cellPre W.s W.a2 W.a3).2.1.word) ∨
          (st.pc = Host.addrOf (k + 7194) ∧ (cellPre W.s W.a2 W.a3).1.state ≠ .written ∧
            (cellPre W.s W.a2 W.a3).2.1.state ≠ .written))) ∨ E.Stp st) st

end

public section

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

/-- **The write's contract**, `Cell`'s by `CellSpec`. -/
theorem write_spec (hR : E.Ok) (hF : E.Full) (hp : Placed code k) (hI : HIn E c.toHCtx) (hop : OpPre c) (hCi : CacheInsertE E c.rt c.S) (hO : OverE E c.rt c.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE E c.rt c.S) (hC : CellSpec E k c) : WriteSpec E k c := by
  intro hpc2 mode a2 a3 s m hM hroom
  obtain ⟨σ1, h1, tb1, v32, H⟩ := exists_wpre hM
  refine (ent_write (W := ⟨c, mode, a2, a3, s, m, σ1, h1, tb1, v32⟩) hR hF hI hop hp hCi hO hG hSp H
    hpc2 (hroom.mono (by decide) (by decide))).bindR fun st h ↦ ?_
  rcases h with h | ⟨hm, hA⟩ | h
  · exact .done _ (.inl h)
  · have hm' : mode = .cell := hm
    subst hm'
    refine (hC _ rfl H hroom rfl st hA).monoR fun st h ↦ h.imp_left fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩
    rw [writeOf_cell]
    exact h2
  · exact .done _ (.inr h)

omit [Host] in
/-- **`deref_cell` by its prologue**: the tail on `cellPre`'s machine by the cells' states. -/
theorem derefCell_pre (s : SegMem GPow) (a2 a3 : Nat) :
    s.derefCell a2 a3 =
      if (cellPre s a2 a3).1.state = .written then
        (cellPre s a2 a3).2.2.put a3 (cellPre s a2 a3).1.word
      else if (cellPre s a2 a3).2.1.state = .written then
        (cellPre s a2 a3).2.2.put a2 (cellPre s a2 a3).2.1.word
      else (cellPre s a2 a3).2.2.link a2 a3 := rfl

/-- **`Cell`'s contract** from its prologue's and its tails'. -/
theorem cell_spec (hP : CellPreSpec E k c) (h3 : PutA3Spec E k c) (h2 : PutA2Spec E k c)
    (hL : LinkTailSpec E k c) : CellSpec E k c := by
  intro W hW H hroom hm st hA
  subst hW
  refine (hP W rfl H hroom hm st hA).bindR fun st h ↦ ?_
  rcases h with ⟨v32, hT, h⟩ | h
  · obtain ⟨d, pc⟩ := st
    have e := derefCell_pre W.s W.a2 W.a3
    have hr3 : Room E (cellPre W.s W.a2 W.a3).2.2 1 1 := (hroom.uses (n := 1) (k := 1) (r := 3) (j := 0)
      (((linkEvent_uses W.s W.a2 W.a3).trans (.slot _ _)).trans (.slot _ _))).mono (by decide) (by decide)
    generalize cellPre W.s W.a2 W.a3 = q at e hT h hr3
    obtain ⟨c2, c3, s3⟩ := q
    dsimp only at e hT h hr3
    rw [e]
    rcases h with ⟨hpc, hw, hv⟩ | ⟨hpc, hw, hw3, hv⟩ | ⟨hpc, hw, hw3⟩ <;> subst hpc
    · simp only [hw, ↓reduceIte]
      exact h3 _ _ _ _ _ _ hT hr3 hv
    · simp only [hw, hw3, ↓reduceIte]
      exact h2 _ _ _ _ _ _ hT hr3 hv
    · simp only [hw, hw3, ↓reduceIte]
      exact hL _ _ _ _ _ hT hr3
  · exact .done _ (.inr h)

/-- **The write's contract** from `Cell`'s prologue's and its tails'. -/
theorem write_spec_of (hR : E.Ok) (hF : E.Full) (hp : Placed code k) (hI : HIn E c.toHCtx) (hop : OpPre c) (hCi : CacheInsertE E c.rt c.S)
    (hO : OverE E c.rt c.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE E c.rt c.S) (hP : CellPreSpec E k c) (h3 : PutA3Spec E k c)
    (h2 : PutA2Spec E k c) (hL : LinkTailSpec E k c) : WriteSpec E k c :=
  write_spec hR hF hp hI hop hCi hO hG hSp (cell_spec hP h3 h2 hL)

end

#guard_axioms write_spec
#guard_axioms write_spec_of

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
