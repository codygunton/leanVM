module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Top
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstFin
import ProverAsm.Heavy

/-!
# From the first table to the last row (x86-64)

- `TabledCut.swap`: from the dispatch's end (`5327`) to round `4` (`SwapCut 4`, `6060`), or to a refused allocation;
- `TabledCut.round`: from there to round `4`'s challenge (`RoundCut 4`, `6709`);
- `FirstCut.rows`: from the first table's dispatch (`5188`) over all rounds to the last row in the standard basis (`RowCut`, `8263`), or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass (tableFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (foldFrame)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry)

set_option Elab.async false

public section

variable [Host] {k S Sl Si Sc Sb S' Sj : Nat} {rt : Runtime} {tb cell : BitVec 64} {off : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {x : LayerState} {padsW : Array WRow}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {cw eb sl : BitVec 64} {v : Nat → Option SumsW} {bf : Nat → BitVec 64} {st : MachineState}

/-- **The sums of the first table's pass, and round `4`'s values** (`5327` to `6060`). -/
theorem TabledCut.swap (h : LayerEntry rt S tb cell off a d m0) (C : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj) (H : TabledCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl v bf st.data) (hpc : st.pc = Host.addrOf (k + 5327)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6060) ∧ ∃ b ts pads σ', SwapCut rt S a d 4 m0 lines { P with bound := b } false x x.st (firstTW a d x padsW) ts padsW pads sp pf pv σ' st'.data) st := by
  have hp := C.placed
  have he := C.entry
  have N := h.nums
  obtain ⟨-, ts, pads, hM⟩ := H.model h
  refine bindR (((H.sums C.coef.lib hp he N C.threads hpc).bind fun s1 ⟨g1, σ1, U, r15⟩ ↦ (U.passed C.coef.add C.coef.addFits hp he N r15 g1).bind fun s2 ⟨Q, g2⟩ ↦ (Q.evals hp he N g2).bind fun s3 ⟨Ev, g3⟩ ↦
    (Ev.freed C.coef.lib hp he N g3).mono fun s4 ⟨g4, σ4, A⟩ ↦ (⟨g4, σ4, A⟩ : s4.pc = Host.addrOf (k + 6026) ∧ ∃ σ', FirstA rt S a d m0 lines P x padsW sp pf pv σ' cw eb (restBl a P) s4.data)).mono fun _ h ↦ .inl h) fun s4 ⟨g4, σ4, A⟩ _ ↦ ?_
  exact (A.fin C.coef.lib hp he N hM g4).mono fun _ h ↦ h.imp_left fun ⟨e1, b, σ', e2⟩ ↦ ⟨e1, b, ts, pads, σ', e2⟩

/-- **… and its challenge** (`6709`). -/
theorem TabledCut.round (h : LayerEntry rt S tb cell off a d m0) (C : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj) (H : TabledCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl v bf st.data) (hpc : st.pc = Host.addrOf (k + 5327)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6709) ∧ ∃ lines' b ch ts pads sp' pf' pv' σ',
      RoundCut rt S a d 4 m0 lines' { P with bound := b } false x ch x.st (firstTW a d x padsW) ts padsW pads sp' pf' pv' σ' st'.data) st := by
  refine bindR (H.swap h C hpc) fun s1 ⟨g1, b, ts, pads, σ1, W⟩ _ ↦ bindR ((W.step C.placed C.entry g1).mono fun _ h ↦ .inl h) fun s2 ⟨g2, Hd⟩ _ ↦ ?_
  exact (Hd.round C.coef C.placed C.entry g2).mono fun _ h ↦ h.imp_left fun ⟨e1, l', ch, sp', pf', pv', σ', e2⟩ ↦ ⟨e1, l', b, ch, ts, pads, sp', pf', pv', σ', e2⟩

/-- **From the first table's dispatch to the last row** in the standard basis (`5188` to `8263`), or to a refused allocation. -/
theorem FirstCut.rows (h : LayerEntry rt S tb cell off a d m0) (C : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj) (H : FirstCut rt S a d m0 lines P x padsW sp pf pv σ cw eb sl st.data)
    (hpc : st.pc = Host.addrOf (k + 5188)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 8263) ∧ ∃ lines' b x' sp' pf' pv' σ' row, RowCut rt S a d m0 lines' { P with bound := b } row x' sp' pf' pv' σ' st'.data) st := by
  obtain ⟨k1, h1⟩ := C.part; obtain ⟨k2, h2⟩ := C.skip; obtain ⟨k3, h3⟩ := C.first; obtain ⟨kF, h4⟩ := C.fold; obtain ⟨kA, hA⟩ := C.addCode
  obtain ⟨V, W⟩ := h.witM
  refine bindR ((H.dispatch C.placed h1 h2 h3 h4 hA C.entry C.file h.nums W C.site (by have h1 := C.room; have h2 : tableFrame ≤ foldFrame := (by decide); omega) C.budget C.align hpc (s0 := st)).mono fun _ h ↦ h.symm) fun s1 ⟨g1, l1, σ1, v, bf, T⟩ _ ↦
    bindR (T.round h C g1) fun s2 ⟨g2, l2, b, ch, ts, pads, sp2, pf2, pv2, σ2, R⟩ _ ↦ ?_
  exact (RoundCut.rows C _ 4 l2 false x ch x.st _ ts sp2 pf2 pv2 σ2 s2 rfl R g2).mono fun _ h ↦ h.imp_left fun ⟨e1, l', x', sp', pf', pv', σ', row, e2⟩ ↦ ⟨e1, l', b, x', sp', pf', pv', σ', row, e2⟩

end

#guard_axioms TabledCut.swap
#guard_axioms FirstCut.rows

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
