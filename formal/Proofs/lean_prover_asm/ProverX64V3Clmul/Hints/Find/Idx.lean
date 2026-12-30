module

public import ProverX64V3Clmul.Hints.Find.Ends

/-!
# The g-power index as an inlined probe reads it (x86-64)

`idxOf`: a `GPow`'s index as `FindProof.Co` reads it; `find_of_tag_clear`: the tag bit clear, `Index.find` misses. `walk::<Mem>`'s and `walk::<Segment>`'s inlined probes
use them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverAsm.Runtime
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A `GPow`'s index as the probe reads it: `2 ^ e` slots at `slots`, their tags at `tags`. -/
def idxOf (h : GPowHdr) (t : GPow) : ProverX64V3Clmul.Hints.FindProof.Co :=
  ⟨t.index, Nat.log2 t.index.slots.size, h.index.slots, h.index.tags⟩

end

public section

/-- **The tag bit clear**: the tag byte `b` of the home slot of `y`, its bit `r & 7` with `r` the
mix past the slot count's bits, clear: `Index.find` misses `y`. -/
theorem find_of_tag_clear {co : Co} {d : DataMem} (hco : co.At d) {y r : BitVec 64}
    (hr : r = mixB y >>> co.e)
    (hc : ((co.t.tags[homeOf co y]!).toBitVec.setWidth 32).getLsbD ((r &&& 7#64).toNat % 32) =
      false) : co.t.find (kOf y) = none := by
  have hbit : (r &&& 7#64).toNat = ((mixB y).toNat >>> co.e) &&& 7 := by
    rw [hr, BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl
  rw [hbit] at hc
  have hiff := ProverX64V3Clmul.Hints.FindProof.tagBit_iff (co.t.tags[homeOf co y]!)
    (((mixB y).toNat >>> co.e) &&& 7) (by
      have := Nat.and_le_right (n := (mixB y).toNat >>> co.e) (m := 7); omega)
  refine ProverX64V3Clmul.Hints.FindProof.find_of_tag ?_
  have := mt hiff.mpr (by simpa using hc)
  show co.t.tags[homeOf co y]! &&& (ProverAsm.Model.Hints.home co.n (kOf y)).2 = 0
  rw [hco.tag_eq]
  simpa using this

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
