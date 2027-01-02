module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroEnd
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Push
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.QuadStep
import ProverAsm.Heavy

/-!
# From a round's values to its challenge (x86-64)

- `HeadCut.round`: from `HeadCut i` (`6363`) over the round's coefficients, by the coordinate's inverse or by the value at `1`, and the call of `bind`, to `RoundCut i` (`6709`), or to a refused allocation;
- `RoundCut.next`: from `RoundCut i` to `RoundCut (i + 1)` where a quad gives the values, else to the fold (`TurnCut i` at `6735`), or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (WRow TailStateW)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec)
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (AddSpec addFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.Bind
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- **The callees' contracts** that a round's coefficients and its challenge need, with their stacks: the library, `F64::inv`, `Round::add`, `eq_table`, `bind`. -/
structure CoefCtx [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (m0 : MachineData) (Sl Si Sc Sb : Nat) : Prop where
  lib : Lib (a.call rt S m0) Sl
  inv : InvTablesSpec invStack
  add : AddSpec rt Si
  addFits : Fits (a.call rt S m0) (Si + addFrame)
  eq : EqTableAbort rt Sc (a.call rt S m0).X
  eqStack : 160 ≤ Sc
  eqFits : ∀ j < 59, Fits (a.call rt S m0) (frameSize + stackFor j Sc)
  bind : BindAt rt Sb
  bindFits : Fits (a.call rt S m0) (bindStack Sb)
  short : ShortIn a

end

public section

variable [Host] {k S Sl Si Sc Sb : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}

/-- **A round's coefficients and its challenge.** -/
theorem HeadCut.round (C : CoefCtx rt S a m0 Sl Si Sc Sb) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (M : HeadCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 6363)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6709) ∧ ∃ lines' ch sp' pf' pv' σ', RoundCut rt S a d i m0 lines' P h x ch base tw ts padsW pads sp' pf' pv' σ' st'.data) st := by
  have fin : ∀ {lines : Nat → BitVec 64 × Nat} {σ : RtState} {s : MachineState}, CoefCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ s.data → s.pc = Host.addrOf (k + 6702) →
      Eventually (step1 Host.exe) (OutL k s fun st' ↦ st'.pc = Host.addrOf (k + 6709) ∧ ∃ lines' ch sp' pf' pv' σ', RoundCut rt S a d i m0 lines' P h x ch base tw ts padsW pads sp' pf' pv' σ' st'.data) s := fun H hpc ↦
    (H.step C.bind C.bindFits hp he C.short hpc).mono fun _ h ↦ h.imp_left fun ⟨h1, h2⟩ ↦ ⟨h1, _, h2⟩
  refine bindR ((M.step C.inv hp he hpc).mono fun _ h ↦ .inl h) fun s1 ⟨h1, h2⟩ _ ↦ ?_
  rcases h1 with ⟨h1, h0⟩ | ⟨h1, h0⟩
  · exact fin (h2.coef h0) h1
  · exact bindR (h2.zero C.lib C.add C.addFits C.eq C.eqStack C.eqFits hp he h0 h1) fun s2 ⟨g1, _, _, g2⟩ _ ↦ fin g2 g1

/-- **From a challenge to the next one, by a quad**, or to the fold of the table. -/
theorem RoundCut.next {ch : E} (C : CoefCtx rt S a m0 Sl Si Sc Sb) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hz : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600)
    (M : RoundCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6709)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦
      (st'.pc = Host.addrOf (k + 6709) ∧ ∃ lines' ch' tw' ts' sp' pf' pv' σ', RoundCut rt S a d (i + 1) m0 lines' P h (nextSt x ch) ch' base tw' ts' padsW pads sp' pf' pv' σ' st'.data) ∨
      (st'.pc = Host.addrOf (k + 6735) ∧ TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st'.data)) st := by
  refine bindR (((RoundCut.push hp he hz M hpc).bind fun _ ⟨h1, h2⟩ ↦ h2.split hp he h1).mono fun _ h ↦ .inl h) fun s1 ⟨h1, T⟩ _ ↦ ?_
  rcases h1 with ⟨h1, ⟨q, hq⟩, h0⟩ | h1
  · exact bindR ((T.quadStep hp he hq h0 h1).mono fun _ h ↦ .inl h) fun s2 ⟨g1, g2⟩ _ ↦ (g2.round C hp he g1).mono fun _ h ↦ h.imp_left fun ⟨e1, l', ch', sp', pf', pv', σ', e2⟩ ↦ .inl ⟨e1, l', ch', _, _, sp', pf', pv', σ', e2⟩
  · exact .done _ (.inl (.inr ⟨h1, T⟩))

end

#guard_axioms HeadCut.round
#guard_axioms RoundCut.next

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
