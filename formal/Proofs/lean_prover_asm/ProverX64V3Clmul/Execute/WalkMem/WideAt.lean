module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Handler
import ProverAsm.Heavy

/-!
# A call's capacity overflow in the loop of `walk::<Mem>` (x86-64)

The narrow contracts of the callees (`TextCalls`) speak of the program in the call's own memory. The loop holds the kit's plan there, so such a stop is a `Wide` one: `On.wide` for the program at a register, `Held.wideMem` for the `Mem`'s program.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m0 m : MachineData} {q : BitVec 64}

/-- **A stop for the program at `q`**, the loop at `s` at `m0`, the walk to the call off what `Held` reads. -/
theorem On.wide (h : On c s L m0) (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0) (hW0 : ∀ p, W0 p → ¬ HeldReads c s p) (hq : q = c.ph.program)
    (hw : TextCalls c.rt c.S → ¬ NoLongName m.dmem q) : c.Wide := by
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ hW0 p hw hp
  exact .of_shared H1.shared (hq ▸ hw)

/-- **A stop for the program of the `Mem` at `q`.** -/
theorem Held.wideMem {d : DataMem} (H : Held c s d) (hq : q = c.ma) (hw : TextCalls c.rt c.S → ¬ ProgramIs NoLongName d q) : c.Wide :=
  .of_shared H.shared fun hN hb ↦ hw hN fun p hp ↦ by
    subst hq
    obtain rfl : p = c.ph.program := BitVec.eq_of_toNat_eq (hp.2.symm.trans H.prog.2)
    exact hb

end

end ProverX64V3Clmul.Execute.WalkMem
