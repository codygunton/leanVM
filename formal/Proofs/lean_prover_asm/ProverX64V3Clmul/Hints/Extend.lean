module

public import ProverX64V3Clmul.Hints.Extend.Entry

/-!
# `GPow::extend` (x86-64)

`<cpu::hints::GPow>::extend(self, upto)`, ingested as `ProverX64V3Clmul.Execute.GPowExtend`, pushes
the strides `g^(64 j)` up to `upto / 64`, each the last times the step `g^64` by the inlined `F64`
product, and indexes each in `coarse` by `Index::insert`.

**`extend_spec`**: it meets `ExtendSpec`, from `Index::insert`'s contract (`InsertSpec`) and
`RawVec<F64>::grow_one`'s (`GrowOneSpecForH`, for now: `GrowOneSpecFor growOneLabel 8 8` with the
hole left alone).

The proof (`Extend/`):

- `Blocks`: the blocks, run symbolically; `Ops`: the product's value (`eval_mulTG`, from
  `Field.Inv`'s), the step `g^64`, the model's loop one stride at a time;
- `Ctx`, `Keep`: the call, its entry's facts, and what the run keeps (`Carry`): the run's effect on
  the runtime, the frame's words, the table sound in its blocks;
- `Ret`: the return; `Store`, `Call`, `Grow`, `Insert`: a stride stored, `grow_one`, `insert`;
- `Step`, `Loop`, `Stored`: the loop's head (`Head`), `insert`'s call (`AtIns`) and the loop's tail;
- `Geo`, `Room`, `RoomStep`, `FullStep`: a stride with room, and without (`grow_one` first);
- `Entry`: the entry, the assertion `upto < MAX_INDEX`.

`loop` chains the steps by induction on the strides left.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend

public section

variable [Host] {k : Nat} {c : Call}

/-- **The loop**: from its head, the return (or a stop). -/
theorem loop (hp : Placed code k) (hdk : DfKept) (C : Ctx c) (hins : InsertSpec c.rt c.Si)
    (hgrow : GrowOneSpecForH c.rt c.S) (hU : c.U < 2 ^ 24) :
    ∀ n i st, c.U + 1 - (c.len0 + i) = n → Head k c i st → Eventually (step1 Host.exe) (Fin c) st := by
  intro n
  induction n with
  | zero => intro i st hn H; have := H.more; omega
  | succ n ih =>
    intro i st hn H
    obtain ⟨σ, h, cr⟩ := H.carry
    have hstep : Eventually (step1 Host.exe) (fun st' ↦ Fin c st' ∨ Head k c (i + 1) st') st := by
      by_cases hroom : c.len0 + i < h.cap.toNat
      · exact room_step hp hdk C hins hU H cr hroom
      · have hle : c.len0 + i ≤ h.cap.toNat := by
          have := cr.gp.1.2.2.2
          have hl0 : c.len0 = c.t0.strides.size := rfl
          obtain ⟨-, hsz⟩ := ext_inv C.inv0 i (by have := H.more; omega)
          change (c.ext i).strides.size = c.len0 + i at hsz
          simp only at this
          omega
        exact full_step hp hdk C hins hgrow hU H cr (by omega)
    exact hstep.bind fun st' h' ↦ h'.elim (.done _) fun H' ↦ ih (i + 1) st' (by omega) H'

end

end ProverX64V3Clmul.Hints.ExtendProof

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec ExtendProof
open ProverX64V3Clmul.Execute.GPowExtend

public section

variable [Host] {k : Nat}

/-- **`GPow::extend` meets its contract**, given `Index::insert`'s and `grow_one`'s, `S` the stack
`insert` takes below the frame. -/
theorem extend_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Si : Nat}
    (hSi : insertFrame ≤ Si) (hins : InsertSpec rt Si)
    (hgrow : GrowOneSpecForH rt (Si + insertFrame)) :
    ExtendSpec rt (Si + insertFrame) := by
  intro σ h t m hpre
  let c : Call := ⟨rt, Si + insertFrame, Si, σ, h, t, m⟩
  have C : Ctx c := ⟨hpre, rfl, hSi⟩
  rw [show gpowExtendLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (entry_step hp hdk C (st := ⟨m, _⟩) rfl rfl).bind fun st h' ↦ ?_
  rcases h' with h' | ⟨hU, H⟩
  · exact .done _ h'
  · exact loop hp hdk C hins hgrow hU _ 0 st rfl H

end

#guard_axioms extend_spec

end ProverX64V3Clmul.Hints
