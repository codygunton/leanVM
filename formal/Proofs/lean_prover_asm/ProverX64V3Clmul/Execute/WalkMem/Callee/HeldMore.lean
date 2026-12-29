module

public import ProverX64V3Clmul.Execute.WalkMem.CalleesMore
public import ProverAsm.Model.Segments.SizesBy
public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldPart

/-!
# Part of `Held` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callee.Held`:
`tableNew_self`, `not_in_of_apart`, `isSome_of_mapped'`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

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
