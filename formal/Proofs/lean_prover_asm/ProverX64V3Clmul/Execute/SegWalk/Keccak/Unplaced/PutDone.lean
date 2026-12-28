module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.HeadNext
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.PutWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: `put(base + j, outW j)`

- `put_run`: from the head, `put(base + j, outW j)` done at `exit` (`head_next`, `run_ensK`), the
  cell past `2^28` to `errCut` (`ErrLeaf`), or a stop entry; the own cells in the pages
  (`Paged`) for the page check's panic.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {flags : KeccakFlags} {s0 : SegMem GPow}

omit [Host] in
/-- An output cell's third lane is `0`. -/
theorem outW_c2 (o : KeccakState) (odd : Bool) (j : Nat) : (outW o odd j).c2.lane.toNat = 0 :=
  rfl

/-- **From the head, `put(base + j, outW j)` done at `exit`**, the cell past `2^28` to
`errCut`, or a stop entry. -/
theorem put_run (Cl : SegKeccakCallees ρ c.rt c.S) (hOF : OfFrame c la hk ks)
    (hpl : flags.place = none) {base j : Nat} (hj : j < flags.written) {st : MachineState}
    {w : List Nat × UInt64}
    (Hd : HeadAt k c la hk ks lanes flags w base s0 j st) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {hk' : VecHdr}
    (W : MidW c la hk ks lanes (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) σ1 h1 tb1
      hk' st.data)
    (hp : Under ρ k (RowKit.pctx c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) tb1 st.data))
    (hpaged : Paged (XI c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) tb1
      st.data lanes flags base j)) :
    Eventually ρ.tr (fun st' ↦
      (base + j < maxCells ∧ (AtP k (XI c σ1 h1 (wrun base (outW (keccakF1600 lanes)
        flags.outOdd) s0 j) tb1 st.data lanes flags base j) exit
        (PX (XI c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) tb1 st.data
          lanes flags base j) fr) st' ∨ ρ.Stp st')) ∨
      (maxCells ≤ base + j ∧ ErrLeaf k c la hk ks lanes
        (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) st')) st := by
  have H := MidW.hframe Hd.mid W
  refine (head_next hOF hpl hj Hd W hp).bindR fun st' h ↦ ?_
  rcases h with ⟨hlt, hN⟩ | h
  · have LP : LPre (XI c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) tb1
        st.data lanes flags base j) fr [] :=
      { toHFrame := H, ex := exOk rfl, tlt := by unfold maxCells at hlt; exact hlt,
        frIn := PutKit.frIn_of H (by decide), osOk := fun _ h ↦ by cases h }
    exact (run_ensK (C := cuts) (X := XI c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) tb1 st.data lanes flags base j) hp Cl.over Cl.event Cl.spread LP hpaged cuts_ok walks
      LaneSym.v1 (LaneSym.zero (outW_c2 _ _ _)) (fun h ↦ by cases h) hN).monoR
      fun _ h ↦ .inl ⟨hlt, h⟩
  · exact .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
