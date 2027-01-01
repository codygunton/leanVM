module

public import ProverAsm.Whir.X64.Ring.LoopWeight

/-!
# The coordinate weights' loops, run

The loops' steps (`Ring.LoopPsi`, `Ring.LoopPhi`, `Ring.LoopWeight`) chained: `Ψ`'s eight steps (`psi_run`), a
stage's eight squarings (`sq_run`), `Φ`'s eight stages (`phi_run`), and the 192 weights from a weight's head to the
stop (`weights_run`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **`Ψ`'s loop** from step `8 - n` to `Φ`'s head at stage `0`. -/
theorem psi_run (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS8 : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w : Nat} :
    ∀ n j, j + n = 8 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hG (PG rt σ0 sc m0 sHat point sponge w j) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hF
        (PF rt σ0 sc m0 sHat point sponge w 0) g' st' (rtRel σ0.own)) st
  | 0, j, hn, _, _, hA => absurd hA.p.2.1 (by omega)
  | n + 1, j, hn, _, _, hA =>
    (hG_step hp h hS8 hoff hA).bind fun _ ⟨_, h1⟩ =>
    (pG_step hp h hS8 hoff h1).bind fun _ ⟨_, h2⟩ =>
    (sG_step hp h hS8 hoff h2).bind fun _ h3 => h3.elim
      (fun ⟨_, h4⟩ => psi_run hp h hS8 hoff n (j + 1) (by omega) h4) fun ⟨_, g4, h4⟩ => .done _ ⟨g4, h4⟩

/-- **A stage's squarings** from the `8 - n`-th to their end. -/
theorem sq_run (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS8 : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w p : Nat} :
    ∀ n i, i + n = 8 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hS (PQ rt σ0 sc m0 sHat point sponge w p i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) eF
        (PE rt σ0 sc m0 sHat point sponge w p) g' st' (rtRel σ0.own)) st
  | 0, i, hn, _, _, hA => absurd hA.p.2.2.2.1 (by omega)
  | n + 1, i, hn, _, _, hA =>
    (hS_step hp h hS8 hoff hA).bind fun _ h1 => h1.elim
      (fun ⟨_, _, h2⟩ => sq_run hp h hS8 hoff n (i + 1) (by omega) h2) fun h2 => .done _ h2

/-- **`Φ`'s loop** from stage `8 - n` to the weight's store. -/
theorem phi_run (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS8 : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w : Nat} :
    ∀ n p, p + n = 8 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hF (PF rt σ0 sc m0 sHat point sponge w p) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cW
        (PW rt σ0 sc m0 sHat point sponge w) g' st' (rtRel σ0.own)) st
  | 0, p, hn, _, _, hA => absurd hA.p.2.1 (by omega)
  | n + 1, p, hn, _, _, hA =>
    (hF_step hp h hS8 hoff hA).bind fun _ ⟨_, h1⟩ =>
    (sq_run hp h hS8 hoff 8 0 rfl h1).bind fun _ ⟨_, h2⟩ =>
    (eF_step hp h hS8 hoff h2).bind fun _ ⟨_, h3⟩ =>
    (pF_step hp h hS8 hoff h3).bind fun _ h4 => h4.elim
      (fun ⟨_, _, h5⟩ => phi_run hp h hS8 hoff n (p + 1) (by omega) h5) fun h5 => .done _ h5

/-- **The weights** from weight `192 - n`'s head to the stop. -/
theorem weights_run (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS8 : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) :
    ∀ n w, w + n = 192 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hO (WB rt σ0 sc m0 sHat point sponge w) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cZ
        (PZ rt σ0 sc m0 sHat point sponge) g' st' (rtRel σ0.own)) st
  | 0, w, hn, _, _, hA => absurd hA.p.2.2.2.2.2.2.2.2.1 (by omega)
  | n + 1, w, hn, _, _, hA =>
    (hO_step hp h hS8 hoff hA).bind fun _ ⟨_, h1⟩ =>
    (psi_run hp h hS8 hoff 8 0 rfl h1).bind fun _ ⟨_, h2⟩ =>
    (phi_run hp h hS8 hoff 8 0 rfl h2).bind fun _ ⟨_, h3⟩ =>
    (cW_step hp h hS8 hoff h3).bind fun _ h4 => h4.elim
      (fun ⟨_, _, h5⟩ => weights_run hp h hS8 hoff n (w + 1) (by omega) h5) fun h5 => .done _ h5

end

end ProverAsm.Whir.X64.Ring
