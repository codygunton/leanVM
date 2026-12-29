module

public import ProverX64V3Clmul.Execute.SegRun.Args.ContractAbort

/-!
# `Prediction::args`' precondition but for the hole (x86-64)

`ArgsPreG` is `ArgsPreAbort` without the hole: what a claim's ghost run has too, whose memory keeps its marks in the hole. `ArgsPreAbort.toArgsPreG` forgets the hole.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (Prediction Arg)

@[expose] public section

/-- **`Prediction::args`' precondition** but for the hole, iteration `k` (RDX) of the prediction `p` at RSI. -/
structure ArgsPreG [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : Prediction Arg)
    (hc hd ha : VecHdr) (m : MachineData) : Prop where
  rt : RtPre rt (S + argsFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  pred : PredAt m.dmem (reg m .rsi) hc hd p
  args : ArgsAt m.dmem (reg m .rsi + 56#64) ha p.args
  predArea : ArgsArea S σ m (reg m .rsi) predBytes
  argsArea : ArgsArea S σ m ha.ptr (argBytes * p.args.length)
  out : Mapped m.dmem (reg m .rdi) 32
  outNoWrap : NoWrap (reg m .rdi) 32
  outStack : Apart (reg m .rdi) 32 (rspOf m - BitVec.ofNat 64 (S + argsFrame)) (S + argsFrame + 8)
  outOwn : NotOwned σ [(reg m .rdi, 32)]
  outGot : GotApart (reg m .rdi) 32
  outPred : Apart (reg m .rdi) 32 (reg m .rsi) predBytes
  outArgs : ∀ i < argBytes * p.args.length, ¬ InRange (reg m .rdi) 32 (ha.ptr + BitVec.ofNat 64 i)
  table : ArgsArea S σ m (addrOf emptyTableLabel) 32
  tableWords : WordAt m.dmem (addrOf emptyTableLabel) 8 (addrOf emptyGroupLabel).toNat ∧
    ∀ i < 3, WordAt m.dmem (addrOf emptyTableLabel + BitVec.ofNat 64 (8 * (i + 1))) 8 0
  outTable : Apart (reg m .rdi) 32 (addrOf emptyTableLabel) 32
  consts : ∀ q ∈ argsConsts, ArgsArea S σ m (addrOf q.1) 16 ∧ BytesAt m.dmem (addrOf q.1) q.2 ∧
    (addrOf q.1).toNat % 16 = 0 ∧ Apart (reg m .rdi) 32 (addrOf q.1) 16
  groupPool : Apart (addrOf emptyGroupLabel) 16 (addrOf seedsPoolLabel) 16
  k2 : 2 ≤ (reg m .rdx).toNat
  /-- The shorter of the predicted cursors and their steps: a `Vec<u64>`'s buffer is below `2 ^ 63` bytes. So `capacity_overflow` is not reached. -/
  cursors : min p.at2.cursors.length p.dcur.length < 2 ^ 60
  nodup : (p.args.map (·.1)).Nodup
  fits : ∀ a ∈ p.args, (p.start (reg m .rdx).toNat).fp + a.1 < 2 ^ 32

/-- The precondition of `Prediction::args` without its hole. -/
theorem ArgsPreAbort.toArgsPreG [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {p : Prediction Arg} {hc hd ha : VecHdr} {m : MachineData}
    (h : ArgsPreAbort rt S σ p hc hd ha m) : ArgsPreG rt S σ p hc hd ha m :=
  { h.toArgsPre with cursors := h.cursors }

end

end ProverX64V3Clmul.Execute.SegRun.Args
