module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.AllocContract
public import ProverX64V3Clmul.Hints.AbortContract
public import ProverX64V3Clmul.Hints.Extend.Entry

/-!
# `GPow::extend` (x86-64)

`<cpu::hints::GPow>::extend(self, upto)`, ingested as `ProverX64V3Clmul.Execute.GPowExtend`, pushes
the strides `g^(64 j)` up to `upto / 64`, each the last times the step `g^64` by the inlined `F64`
product, and indexes each in `coarse` by `Index::insert`.

**`extend_spec`**: it meets `ExtendSpec`, from `Index::insert`'s contract (`InsertSpec`) and
`RawVec<F64>::grow_one`'s (`GrowOneSpecFor growOneLabel 8 8`). **`extend_alloc_spec`**: below `MAX_INDEX` it stops
only on an allocation failure (`ExtendAbort`), from the two callees' contracts of that form. Both are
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
theorem loop (hp : Placed code k) (C : Ctx c)
    (hins : InsertIn c.run c.Stp c.Si) (hgrow : GrowIn c.run c.Stp c.S) (hU : c.U < 2 ^ 24) :
    ∀ n i st, c.U + 1 - (c.len0 + i) = n → Head k c i st → Eventually c.run.tr (Fin c) st := by
  intro n
  induction n with
  | zero => intro i st hn H; have := H.more; omega
  | succ n ih =>
    intro i st hn H
    obtain ⟨σ, h, cr⟩ := H.carry
    have hstep : Eventually c.run.tr (fun st' ↦ Fin c st' ∨ Head k c (i + 1) st') st := by
      by_cases hroom : c.len0 + i < h.cap.toNat
      · exact room_step hp C hins hU H cr hroom
      · have hle : c.len0 + i ≤ h.cap.toNat := by
          have := cr.gp.1.2.2.2
          have hl0 : c.len0 = c.t0.strides.size := rfl
          obtain ⟨-, hsz⟩ := ext_inv C.inv0 i (by have := H.more; omega)
          change (c.ext i).strides.size = c.len0 + i at hsz
          simp only at this
          omega
        exact full_step hp C hins hgrow hU H cr (by omega)
    exact hstep.bindR fun st' h' ↦ h'.elim (.done _) fun H' ↦ ih (i + 1) st' (by omega) H'

end

end ProverX64V3Clmul.Hints.ExtendProof

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec ExtendProof
open ProverX64V3Clmul.Execute.GPowExtend

public section

variable [Host] {C : RunCfg} {k : Nat}

/-- **`GPow::extend` under the run `C`**, given `Index::insert`'s and `grow_one`'s runs with their stops in `Stp`, `Si` the stack
`insert` takes below the frame, and the `GPow`'s own bytes and the constants among the run's: it returns or stops in `Stp`, at its
assertion only from `MAX_INDEX` on. -/
theorem extend_run (hC : C.OkW) (hp : Placed code k) {Si : Nat} {Stp : MachineState → Prop} (hSb : C.rt.budget ≤ Si)
    (hSi : insertFrame ≤ Si) (hins : InsertIn C Stp Si) (hgrow : GrowIn C Stp (Si + insertFrame)) (σ : RtState) (h : GPowHdr)
    (t : ProverAsm.Model.Hints.GPow) :
    C.FnS Stp (Si + insertFrame + extendFrame) (Kraken.label! gpowExtendLabel)
      (fun m ↦ GPowPre C.rt (Si + insertFrame + extendFrame) σ h t m ∧ (∀ q, InRange (reg m .rdi) gpowBytes q → C.Mine q) ∧
        (∀ q, ConstByte q → ∀ d, C.Rd d q) ∧ (2 ^ 30 ≤ (reg m .rsi).toNat → ∀ st, AtStop st → Stp st))
      (fun m m' ↦ ∃ σ' h', GPowPost C.rt (Si + insertFrame + extendFrame) σ σ' (reg m .rdi) h h' t
        (t.extend (reg m .rsi).toNat) (fun _ ↦ False) none none m m') := by
  intro m ⟨hpre, hself, hrd, hpan⟩ hstk
  let c : Call := ⟨C, Si + insertFrame, Si, σ, h, t, m, Stp⟩
  have X : Ctx c := ⟨hpre, rfl, hSi, hC, Nat.le_trans hSb (Nat.le_add_right _ _), hstk, hself, hrd⟩
  rw [show gpowExtendLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (entry_step hp X (st := ⟨m, _⟩) rfl rfl hpan).bindR fun st h' ↦ ?_
  rcases h' with h' | ⟨hU, H⟩
  · exact .done _ h'
  · exact loop hp X hins hgrow hU _ 0 st rfl H

/-- **`GPow::extend` meets its contract** in the program's own run, given `Index::insert`'s and `grow_one`'s, `Si` the stack
`insert` takes below the frame. -/
theorem extend_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) {Si : Nat} (hSb : rt.budget ≤ Si)
    (hSi : insertFrame ≤ Si) (hins : InsertSpec rt Si)
    (hgrow : GrowOneSpecFor growOneLabel 8 8 rt (Si + insertFrame)) :
    ExtendSpec rt (Si + insertFrame) := fun σ h t m hpre ↦
  extend_run hC hp hSb hSi (Stp := AtStop) (fun σ h t _ m hm _ ↦ hins σ h t m hm.1) (fun σ h m hm _ ↦ hgrow σ h m hm.1.1)
    σ h t m ⟨hpre, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ h ↦ h⟩ fun _ _ ↦ trivial

/-- **`GPow::extend` below `MAX_INDEX` stops only on an allocation failure** (`ExtendAbort`): the strides'
index has at most `2 ^ 32` slots and their `Vec` fewer than `2 ^ 24` elements when it grows. -/
theorem extend_alloc_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) {Si : Nat} (hSb : rt.budget ≤ Si)
    (hSi : insertFrame ≤ Si) (hins : InsertAllocSpec rt Si) (hgrow : F64GrowAllocSpec rt (Si + insertFrame)) :
    ExtendAbort rt (Si + insertFrame) := fun σ h t m hpre ↦
  extend_run hC hp hSb hSi (Stp := ProverX64V3Clmul.Runtime.AllocAbort) (fun σ h t h58 m hm _ ↦ hins σ h t h58 m hm.1)
    (fun σ h m hm _ ↦ hgrow σ h m hm.1) σ h t m ⟨hpre.1, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial,
      fun hge ↦ absurd hpre.2 (Nat.not_lt.mpr hge)⟩ fun _ _ ↦ trivial

end

#guard_axioms extend_run
#guard_axioms extend_spec
#guard_axioms extend_alloc_spec

end ProverX64V3Clmul.Hints
