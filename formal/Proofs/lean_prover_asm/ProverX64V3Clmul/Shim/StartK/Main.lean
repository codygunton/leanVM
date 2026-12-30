module

public import ProverX64V3Clmul.Shim.StartK.Inv
import ProverAsm.Heavy

/-!
# `start`'s contract from its phases' walks

`start_spec_of`: `start` meets `StartSpecK` (`Shim/StartK/Contract.lean`) with `S + fsz` bytes of
stack, given for every call (`SC`) whose entry meets `SHyp` the walks of its phases,
each from its boundary cut to the run's end (`Final`) or to the boundary cuts it reaches (`Shim/StartK/Inv.lean`):

- `EntryWalk`: phases A to E, from the entry to `group`, `errMap`, `errOps` or `errNames` (or the
  end, a failure of an `area` check);
- `FGWalk`: phases F and G, from `group` to `tail`, `errMap` or `errWit`;
- `TailWalk`: phase H, from `tail` to the end or `errNames`;
- `ErrWalk`: the failures, `errWit` to `errMap` to `errOps` to `errNames` to the end.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr

@[expose] public section

variable [Host]

/-- **`start`'s contract from its phases' walks**, for the hasher `H`, with `S` bytes of stack for
the callees below the frame, `start`'s code placed at `k`, its label there. -/
theorem start_spec_of {rt : Runtime} {S : Nat} {H : Hasher} {SM : BitVec 64 → Prop} {k : Nat} {tb : BitVec 64}
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k)
    (hl : Kraken.label! startLabel = Host.addrOf k)
    (hw : ∀ c : SC, c.k = k → c.rt = rt → c.S = S → c.H = H → c.SM = SM → c.tb = tb → SHyp c →
      Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code c.k →
      Kraken.label! startLabel = Host.addrOf c.k →
      EntryWalk c ∧ FGWalk c ∧ TailWalk c ∧ ErrWalk c) :
    StartSpecK shimRepr rt (S + fsz) SM tb := by
  intro σ x R buf cap m hpre
  obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, henc, hwords, h1, h2, h3, h4, h5, h6, h7,
    h8⟩ := hpre.1.2.2.1
  let c : SC := ⟨k, m, rt, S, σ, x, R, buf, cap, H, SM, tb, A, pI, pH, pA, pNB, pNL, pS, pE, pV⟩
  obtain ⟨hE, hFG, hT, hN, hO, hM, hW⟩ :=
    hw c rfl rfl rfl rfl rfl rfl ⟨hpre, henc, hwords, h1, h2, h3, h4, h5, h6, h7, h8⟩ hp hl
  exact hE (fun g s h ↦ hFG (Final c) (hT hN) hM hW g s h) hM hO hN

end

#guard_axioms start_spec_of

end ProverX64V3Clmul.Shim.StartK
