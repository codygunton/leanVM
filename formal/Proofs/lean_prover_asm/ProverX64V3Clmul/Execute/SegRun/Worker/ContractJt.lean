module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractDef

/-!
# Part of `Contract` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Worker.Contract`:
`segJtRegions`, `transfer`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Parameters

@[expose] public section

/-- **A stream's name stays** on more reads, in memory that agrees on the stream's first 16
bytes. -/
theorem StreamNameIn.transfer {R R' : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64}
    (h : StreamNameIn R d a) (hR : ∀ p, R p → R' p)
    (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    StreamNameIn R' d' a := by
  obtain ⟨q, sl, hq, hsl, hlt, hnw, hrd⟩ := h
  refine ⟨q, sl, hq.of_agree fun i hi ↦ hag i (by omega), hsl.of_agree fun i hi ↦ ?_, hlt, hnw,
    fun j hj ↦ hR _ (hrd j hj)⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hag _ (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters

@[expose] public section

/-- The jump tables' regions, `4` bytes an entry. -/
def segJtRegions [Kraken.Labels] : List Region :=
  [(addrOf (segJtLabel 0), 4 * (segJtTargets 0).length),
    (addrOf (segJtLabel 1), 4 * (segJtTargets 1).length)]

end

end ProverX64V3Clmul.Execute.SegRun
