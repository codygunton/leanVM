module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddDuplex
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddGrow
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddPush
import ProverAsm.Heavy

/-!
# `Witness::prove` from `slot_weights`' return to the segment's `eq_table`, up to its three dispatches (x86-64)

`mid_of_dispatches`: `mid_267_1658` with the scans (`267 → 702`) and `add_scalar` (`1590 → 1658`) proved from the contracts of the runtime, `duplex` and the two `Vec` growths (`MidH`).
What is left are the three stretches with a pool dispatch each: the `BitFold`s' (`702 → 883`), `step_sums`' (`883 → 1239`) and `AtInstance::value`'s (`1239 → 1590`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Host]

/-- **The callees' contracts from `267` to `1658`** off the dispatches: the scans', `free`, `duplex` and the transcript's `do_reserve_and_handle`. -/
def MidH (c : Call) : Prop := ScanH c ∧ FreeSpec c.rt c.S ∧ DuplexSpec ∧ ProverAsm.Runtime.X64.ReserveFs.ReserveStop True c.rt c.S ∧ Fit c

/-- A step under fewer contracts is a step under more. -/
theorem SegStmt.of_imp {H H' : Call → Prop} {O₁ O₂ : Call → BitVec 64 → Prop} {c₁ c₂ : Cut2} {P₁ P₂ : Call → (Nat → BitVec 64) → MachineData → Prop}
    (h : SegStmt H O₁ O₂ c₁ c₂ P₁ P₂) (hi : ∀ c, H' c → H c) : SegStmt H' O₁ O₂ c₁ c₂ P₁ P₂ := fun hp he hH hA ↦ h hp he (hi _ hH) hA

/-- **From `267` to `1658`**, or a stop, from the three stretches with a dispatch. -/
theorem mid_of_dispatches {H : Call → Prop} (hH : ∀ c, H c → MidH c) {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim → LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    (h883 : Folds883Stmt H) (h1239 : Sums1239Stmt H) (h1590 : Value1590Stmt H) (hp : Placed WitnessProve.code k) (he : Entry c) (hc : H c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At267 k c g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Refused k st st' ∨ ∃ g', At1658 k c pl g' st') st :=
  mid_267_1658 (scan_267_702.of_imp fun c h ↦ (hH c h).1) h883 h1239 h1590
    (add_1658 (add_free fun c h ↦ ⟨(hH c h).2.1, (hH c h).2.2.1, (hH c h).2.2.2.2.ground⟩) (add_slot fun c h ↦ ⟨(hH c h).2.2.2.1, (hH c h).2.2.2.2.proof⟩) add_push) hp he hc hA

end

end ProverX64V3Clmul.KeccakGkr.Prove

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.mid_of_dispatches
