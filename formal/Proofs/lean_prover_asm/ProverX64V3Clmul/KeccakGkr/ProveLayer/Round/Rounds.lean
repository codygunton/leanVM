module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.LastRow
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldHead
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotHead
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PadPass

/-!
# The rounds over the table, joined (x86-64)

- `RoundCtx`: what the rounds need of the callees, the library, the jobs and the file;
- `TurnCut.fold`: a fold of the table, from `6735` to `SwapCut (i + 1)` (`6060`) or to `EndCut` (`8188`);
- `RoundCut.turn`: from one challenge to the next, or to the last row;
- `RoundCut.rows`: from any round's challenge (`6709`) to `RowCut` (`8263`), or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (WRow TailStateW)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (foldFrame)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **What the rounds need**: the callees' contracts, the jobs and `Round::add` in the file, the library at the dispatch, and the entry's bounds. The conditions hold together: `layer_round_two` in `LayerRoundTwo.lean`. -/
structure RoundCtx [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (m0 : MachineData) (k Sl Si Sc Sb S' Sj : Nat) : Prop where
  coef : CoefCtx rt S a m0 Sl Si Sc Sb
  placed : NativeRustcX64.Placed ProverProveLayer.code k
  entry : LEntry (a.call rt S m0)
  part : ∃ k1, NativeRustcX64.Placed ProverPartClosure1.code k1
  skip : ∃ k2, NativeRustcX64.Placed SkipClmulSkipBlockClosure1.code k2
  first : ∃ k3, NativeRustcX64.Placed ProverSumsClosure1.code k3
  fold : ∃ kF, NativeRustcX64.Placed ProverSumsClosure12.code kF
  addCode : ∃ kA, NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code kA
  file : PassFile (a.call rt S m0)
  site : SiteLib (a.call rt S m0) Sj
  room : foldFrame + addFrame + S' ≤ Sj
  budget : rt.budget ≤ S'
  align : a.table.1.toNat % 8 = 0
  sizes : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600
  threads : 640 * a.X.T < 2 ^ 63
  span : SpanSpec

end

public section

variable [Host] {k S Sl Si Sc Sb S' Sj : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW}
  {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}

/-- **A fold of the table**, and the pass over the new one. -/
theorem TurnCut.fold (C : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj) (H : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6735)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ lines' ts' σ',
      (st'.pc = Host.addrOf (k + 6060) ∧ SwapCut rt S a d (i + 1) m0 lines' P (!h) (nextSt x ch) (packFold x.st ch) (foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim)) ts' padsW pads sp pf pv σ' st'.data) ∨
      (st'.pc = Host.addrOf (k + 8188) ∧ EndCut rt S a d m0 lines' P (!h) (nextSt x ch) (packFold x.st ch) (foldW a i x.s tw padsW ch ((nextSt x ch).value a.claim)) ts' padsW pads sp pf pv σ' st'.data)) st := by
  obtain ⟨k1, h1⟩ := C.part; obtain ⟨k2, h2⟩ := C.skip; obtain ⟨k3, h3⟩ := C.first; obtain ⟨kF, h4⟩ := C.fold; obtain ⟨kA, hA⟩ := C.addCode
  have hc := H.core
  have hi := H.range
  have hp := C.placed
  have he := C.entry
  refine bindR (H.foldHead C.coef hp he hpc) fun s1 ⟨g1, l1, σ1, pw, eb, D⟩ _ ↦ bindR (((D.slots C.coef.lib hp he C.threads g1) (.refl _)).mono fun _ h ↦ h.2) fun s2 ⟨g2, σ2, sl, Sc⟩ _ ↦
    bindR ((Sc.dispatch hp h1 h2 h3 h4 hA he C.file C.site C.room C.budget C.align hc hi.2 g2 (s0 := s2)).mono fun _ h ↦ h.symm) fun s3 ⟨g3, l3, σ3, v, bf, F⟩ _ ↦ ?_
  obtain ⟨hlive, hroom⟩ := hc.foldRoom hi.2 ch F.keep.held
  have hm : 0 < (nextL tw.layout (tw.bound ++ [ch])).m := by obtain ⟨b, hb⟩ := (hc.foldLay hi.2 ch).pow; rw [hb]; exact Nat.two_pow_pos b
  refine ((F.sums C.coef.lib hp he C.threads hm hlive hroom g3).bind fun s4 ⟨g4, σ4, U⟩ ↦ (U.passed C.coef.add C.coef.addFits hp he hc hi.2 g4).bind fun s5 ⟨Q, g5⟩ ↦ Q.fin C.coef.lib hp he hi hc H.drive g5).mono fun _ ⟨ts', σ', h⟩ ↦ .inl ⟨l3, ts', σ', h⟩

/-- **From a challenge to the next one**, by a quad or by a fold, or to the last row. -/
theorem RoundCut.turn (C : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj) (H : RoundCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6709)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦
      (st'.pc = Host.addrOf (k + 6709) ∧ ∃ lines' h' ch' base' tw' ts' sp' pf' pv' σ', RoundCut rt S a d (i + 1) m0 lines' P h' (nextSt x ch) ch' base' tw' ts' padsW pads sp' pf' pv' σ' st'.data) ∨
      (st'.pc = Host.addrOf (k + 8263) ∧ ∃ lines' sp' pf' pv' σ' row, RowCut rt S a d m0 lines' P row (nextSt x ch) sp' pf' pv' σ' st'.data)) st := by
  have hp := C.placed
  have he := C.entry
  refine bindR (RoundCut.next C.coef hp he C.sizes H hpc) fun s1 h1 _ ↦ ?_
  rcases h1 with ⟨g1, l1, ch', tw', ts', sp', pf', pv', σ', R⟩ | ⟨g1, T⟩
  · exact .done _ (.inl (.inl ⟨g1, l1, h, ch', base, tw', ts', sp', pf', pv', σ', R⟩))
  refine bindR (T.fold C g1) fun s2 ⟨l2, ts2, σ2, h2⟩ _ ↦ ?_
  rcases h2 with ⟨g2, W⟩ | ⟨g2, W⟩
  · refine bindR ((W.step hp he g2).mono fun _ h ↦ .inl h) fun s3 ⟨g3, Hd⟩ _ ↦ (Hd.round C.coef hp he g3).mono fun _ h ↦ h.imp_left fun ⟨e1, l', ch', sp', pf', pv', σ', e2⟩ ↦ .inl ⟨e1, l', _, ch', _, _, _, sp', pf', pv', σ', e2⟩
  · exact (W.last C.coef.lib C.span hp he g2).mono fun _ h ↦ h.imp_left fun ⟨e1, σ', row, e2⟩ ↦ .inr ⟨e1, l2, sp, pf, pv, σ', row, e2⟩

/-- **All rounds over the table**: from the challenge of any round (`6709`) to the last row in the standard basis (`8263`), or to a refused allocation. -/
theorem RoundCut.rows (C : RoundCtx rt S a m0 k Sl Si Sc Sb S' Sj) : ∀ (N i : Nat) (lines : Nat → BitVec 64 × Nat) (h : Bool) (x : LayerState) (ch : E) (base : PackState) (tw : TailStateW) (ts : TailState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
      (σ : RtState) (st : MachineState), a.claim.point.length - i = N → RoundCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data → st.pc = Host.addrOf (k + 6709) →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 8263) ∧ ∃ lines' x' sp' pf' pv' σ' row, RowCut rt S a d m0 lines' P row x' sp' pf' pv' σ' st'.data) st := by
  intro N
  induction N with
  | zero => intro i _ _ _ _ _ _ _ _ _ _ _ _ hN H; have := H.range.2; omega
  | succ N ih =>
    intro i lines h x ch base tw ts sp pf pv σ st hN H hpc
    refine bindR (RoundCut.turn C H hpc) fun s1 h1 _ ↦ ?_
    rcases h1 with ⟨g1, l1, h', ch', b', tw', ts', sp', pf', pv', σ', R⟩ | ⟨g1, l1, sp', pf', pv', σ', row, R⟩
    · exact ih (i + 1) l1 h' _ ch' b' tw' ts' sp' pf' pv' σ' s1 (by omega) R g1
    · exact .done _ (.inl ⟨g1, l1, _, sp', pf', pv', σ', row, R⟩)

end

#guard_axioms RoundCut.rows

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
