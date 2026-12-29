module

public import ProverX64V3Clmul.Execute.SegRun.Top.HeldDef
public import ProverX64V3Clmul.Execute.SegRun.Top.SafeDef

/-!
# Part of `LinksMove` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.LinksMove`:
`of_words`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.WalkMem (LinksKept)

public section

section
variable [Kraken.Labels] {ma : BitVec 64} {d d' : DataMem}

omit [Kraken.Labels] in
/-- The two words of the links' table are the same. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.LinksKept.of_words
    (h : ∀ i, 696 ≤ i → i < 712 → d'.get? (ma + BitVec.ofNat 64 i) = d.get? (ma + BitVec.ofNat 64 i)) : LinksKept ma d d' := linksKept_of fun i hi ↦ by
  rw [show ma + 696#64 + BitVec.ofNat 64 i = ma + BitVec.ofNat 64 (696 + i) by rw [BitVec.add_assoc, BitVec.ofNat_add]]
  exact h _ (by omega) (by omega)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top
