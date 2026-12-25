module

public import ProverX64V3Clmul.Hints.AllocContract
public import ProverX64V3Clmul.Hints.Extend.Entry

/-!
# `GPow::extend` (x86-64)

`<cpu::hints::GPow>::extend(self, upto)`, ingested as `ProverX64V3Clmul.Execute.GPowExtend`, pushes
the strides `g^(64 j)` up to `upto / 64`, each the last times the step `g^64` by the inlined `F64`
product, and indexes each in `coarse` by `Index::insert`.

**`extend_spec`**: it meets `ExtendSpec`, from `Index::insert`'s contract (`InsertSpec`) and
`RawVec<F64>::grow_one`'s (`GrowOneSpecFor growOneLabel 8 8`). **`extend_alloc_spec`**: below `MAX_INDEX` it stops
only on an allocation failure (`ExtendAllocSpec`), from the two callees' contracts of that form. Both are
`extend_in`, the run with its stops in any `Stp`.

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
theorem loop (hp : Placed code k) (hdk : DfKept) (C : Ctx c)
    (hins : InsertIn c.Stp c.rt c.Si) (hgrow : GrowIn c.Stp c.rt c.S) (hU : c.U < 2 ^ 24) :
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

/-- **`GPow::extend`'s run**, given `Index::insert`'s and `grow_one`'s with their stops in `Stp`, `Si` the stack
`insert` takes below the frame: it returns or stops in `Stp`, at its assertion only from `MAX_INDEX` on. -/
theorem extend_in (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Si : Nat} {Stp : MachineState → Prop}
    (hSi : insertFrame ≤ Si) (hins : InsertIn Stp rt Si) (hgrow : GrowIn Stp rt (Si + insertFrame))
    {σ : RtState} {h : GPowHdr} {t : ProverAsm.Model.Hints.GPow} {m : MachineData}
    (hpre : GPowPre rt (Si + insertFrame + extendFrame) σ h t m)
    (hpan : 2 ^ 30 ≤ (reg m .rsi).toNat → ∀ st, AtStop st → Stp st) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ' h', GPowPost rt (Si + insertFrame + extendFrame) σ σ' (reg m .rdi) h h' t
        (t.extend (reg m .rsi).toNat) (fun _ ↦ False) none none m st.data) ∨ Stp st)
      ⟨m, Kraken.label! gpowExtendLabel⟩ := by
  let c : Call := ⟨rt, Si + insertFrame, Si, σ, h, t, m, Stp⟩
  have C : Ctx c := ⟨hpre, rfl, hSi⟩
  rw [show gpowExtendLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (entry_step hp hdk C (st := ⟨m, _⟩) rfl rfl hpan).bind fun st h' ↦ ?_
  rcases h' with h' | ⟨hU, H⟩
  · exact .done _ h'
  · exact loop hp hdk C hins hgrow hU _ 0 st rfl H

/-- **`GPow::extend` meets its contract**, given `Index::insert`'s and `grow_one`'s, `S` the stack
`insert` takes below the frame. -/
theorem extend_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Si : Nat}
    (hSi : insertFrame ≤ Si) (hins : InsertSpec rt Si)
    (hgrow : GrowOneSpecFor growOneLabel 8 8 rt (Si + insertFrame)) :
    ExtendSpec rt (Si + insertFrame) := by
  intro σ h t m hpre
  exact extend_in hp hdk hSi (Stp := AtStop)
    (fun σ h t _ m hm ↦ (hins σ h t m hm).mono fun _ hs ↦ hs.imp_right fun h ↦ ⟨h, h⟩)
    (fun σ h m hm ↦ (hgrow σ h m hm.1).mono fun _ hs ↦ hs.imp_right fun h ↦ ⟨h, h⟩) hpre fun _ _ h ↦ h

/-- **`GPow::extend` below `MAX_INDEX` stops only on an allocation failure** (`ExtendAllocSpec`): the strides'
index has at most `2 ^ 32` slots and their `Vec` fewer than `2 ^ 24` elements when it grows. -/
theorem extend_alloc_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {Si : Nat}
    (hSi : insertFrame ≤ Si) (hins : InsertAllocSpec rt Si)
    (hgrow : F64GrowAllocSpec rt (Si + insertFrame)) :
    ExtendAllocSpec rt (Si + insertFrame) := by
  intro σ h t m hpre
  exact extend_in hp hdk hSi (Stp := ProverAsm.Statement.AtAllocFailure)
    (fun σ h t h58 m hm ↦ (hins σ h t h58 m hm).mono fun _ hs ↦
      hs.imp_right fun h ↦ ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h, h⟩)
    (fun σ h m hm ↦ (hgrow σ h m hm).mono fun _ hs ↦
      hs.imp_right fun h ↦ ⟨ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h, h⟩)
    hpre.1 fun hge ↦ absurd hpre.2 (Nat.not_lt.mpr hge)

end

#guard_axioms extend_spec
#guard_axioms extend_alloc_spec

end ProverX64V3Clmul.Hints
