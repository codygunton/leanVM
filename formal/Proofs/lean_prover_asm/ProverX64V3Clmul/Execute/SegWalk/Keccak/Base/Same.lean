module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.OpTrans

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the state between pieces across register moves

A path that writes no memory and keeps RSP, the direction flag and R15 (the base's test, a
register move) keeps the state between the pieces: `MidL.of_same`, `Rounds.of_same`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {s : SegMem GPow} {m m' : MachineData}

/-- **`MidL` where memory, RSP, the direction flag and R15 are the same.** -/
theorem MidL.of_same (M : MidL c la hk ks lanes s m) (hd : m'.dmem = m.dmem)
    (hr : rspOf m' = rspOf m) (hdf : m'.df = m.df) (h15 : reg m' .r15 = reg m .r15) :
    MidL c la hk ks lanes s m' := by
  obtain ⟨σ', h', tb', hk', hs, hra, hOn, hFr, hlk, hro, hls, hbl, rest⟩ := M.step
  exact
    { rsp := hr.trans M.rsp
      df := hdf.trans M.df
      keep := fun p h1 h2 ↦ by rw [hd]; exact M.keep p h1 h2
      r15 := h15.trans M.r15
      step := ⟨σ', h', tb', hk', hs.congr' hd, by rw [hd]; exact hra,
        SegOn.of_frame hOn hFr hr (hdf.trans M.df) (fun p h ↦ by rw [hd]; exact h)
          (fun p _ ↦ by rw [hd]),
        by rw [hd]; exact hFr, hlk, hro, by rw [hd]; exact hls, by rw [hd]; exact hbl, rest⟩
      entry := M.entry
      own := M.own
      ranges := M.ranges
      ownPaged := M.ownPaged
      rowsEq := M.rowsEq
      align := M.align
      segW := by rw [hd]; exact M.segW
      rowsKept := by rw [hd]; exact M.rowsKept }

/-- **`Rounds` where memory, RSP, the direction flag and R15 are the same.** -/
theorem Rounds.of_same {out : Nat} {w : List Nat × UInt64} {a : KeccakState}
    (R : Rounds c la hk ks lanes out w s a m) (hd : m'.dmem = m.dmem)
    (hr : rspOf m' = rspOf m) (hdf : m'.df = m.df) (h15 : reg m' .r15 = reg m .r15) :
    Rounds c la hk ks lanes out w s a m' :=
  { toMidL := R.toMidL.of_same hd hr hdf h15
    lanesW := by rw [hd]; exact R.lanesW
    fpW := by rw [hd]; exact R.fpW
    flagsW := by rw [hd]; exact R.flagsW
    fit := R.fit
    nbump := R.nbump
    rowW := by rw [hd]; exact R.rowW }

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
