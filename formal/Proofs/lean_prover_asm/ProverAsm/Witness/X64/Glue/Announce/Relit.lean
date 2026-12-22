module

public import Elf.X64.Sym.Cfg.At2

/-!
# A cut's words restated

`At2.relit`: at a cut `A`, the cut `{ A with words := ws }` holds when each word of `ws` holds in the cut's
environment: its bytes are those of its value (`A`'s own words do, `Match.known`). A call leaves the words it wrote
as ghosts (`callOk2`'s memory results); a fact the proof knows of a ghost (its value a literal) restates such a word
as the literal, which a walk from the cut reads and branches on.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's words restated**: each word of `ws` holds in the cut's environment. -/
theorem At2.relit (hA : At2 k m0 fsz Out H A P g st) {ws : List Write}
    (hw : ∀ w ∈ ws, ∀ i < w.n,
      (A.envAt k g st.data).mem0.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k m0 fsz Out H { A with words := ws } P g st :=
  { hA with m := { hA.m with known := hw } }

/-- A word of the cut holds in its environment. -/
theorem At2.word (hA : At2 k m0 fsz Out H A P g st) {w : Write} (hw : w ∈ A.words) :
    ∀ i < w.n, (A.envAt k g st.data).mem0.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (A.envAt k g st.data)) i) :=
  hA.m.known w hw

end

end

end ProverAsm.Witness.X64.Glue.Announce
