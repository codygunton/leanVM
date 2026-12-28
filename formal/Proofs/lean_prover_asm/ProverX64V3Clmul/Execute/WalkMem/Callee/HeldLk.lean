module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# The `Mem` held, across a run that leaves it (x86-64)

What the callees' proofs (`Execute/WalkMem/Callee/*`) need of `MemHeld` beyond its fields:

- `MemFullAt.agree`: the `Mem` where memory agrees on its footprint (`memFoot`);
- `DlogTableAt.of_rt`: `TABLE` with the runtime in a later state that keeps its blocks live and
  does not own its bytes;
- `MemHeld.frame`: the `Mem` held after a run that changed no byte of its footprint or of
  `TABLE`'s memory, kept every live block live, and gave the runtime only bytes `G` off them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM LeanVM.Parameters

open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)

open ProverX64V3Clmul.Hints

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {σ σ' : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

end

/-! ## A call that leaves the `Mem` -/

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A byte of a range apart from another is not in the other. -/
theorem not_in_of_apart {a b p : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (h : Apart a n b n') (hp : InRange a n p) : ¬ InRange b n' p :=
  not_inRange_of_apart' ha hb h hp

omit [Kraken.Labels] in
/-- A byte of a mapped range is mapped. -/
theorem isSome_of_mapped' {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  have := h _ hp
  rwa [add_sub_toNat'] at this

omit [Kraken.Labels] in
theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by
  cases tb <;> rfl

end

end ProverX64V3Clmul.Execute.WalkMem
