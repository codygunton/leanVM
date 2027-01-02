module

public import ProverX64V3Clmul.Whir.LigeroOpen.Return
public import ProverX64V3Clmul.Whir.LigeroOpen.Library
import ProverAsm.Heavy

/-!
# `LigeroWitness::open` meets its contract

`Starts`: from each entry the code comes to the return of `rows` (`At27`), or the process ends for want of memory. `spec_of_starts`: then it meets `LigeroOpenSpec`.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.Whir.Open (OpenPre LigeroOpenSpec)
open ProverX64V3Clmul.Runtime (MemoryAbort)

set_option Elab.async false

@[expose] public section

/-- **From the entry to the return of `rows`**, the code placed at `k`. -/
def Starts [Host] (k : Nat) (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (o : Nat) : Prop :=
  ∀ σ T pool wp (sc : ProverAsm.Statement.Commit.X64.Scratches) a m, sc.tbs 0 = tb → sc.off = o → OpenPre rt S σ T pool wp cell sc a m →
    Eventually (step1 Host.exe) (fun st ↦ (∃ σ2 lines2 m2 x v g, At27 rt S σ T pool wp cell sc a m k σ2 lines2 m2 x v g st) ∨ MemoryAbort st) ⟨m, Host.addrOf k⟩

end

public section

/-- **The contract, from the way to the return of `rows`.** -/
theorem spec_of_starts [Host] {k : Nat} {rt : Runtime} {S Sr Ss Sk o : Nat} {cell tb : BitVec 64} (hp : Placed code k) (hC : Callees rt S Sr Ss Sk) (hs : Starts k rt S cell tb o) : LigeroOpenSpec rt S cell tb o := by
  intro σ T pool wp sc a ht ho m hO
  rw [show Kraken.label! Whir.LigeroWitnessOpen.entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨kj, hj⟩ := hC.join
  refine (hs σ T pool wp sc a m ht ho hO).bind fun st h ↦ ?_
  rcases h with ⟨σ2, lines2, m2, x, v, g, h⟩ | h
  · exact (open_rest hp hC.lib hC.free hC.lib.malloc hC.grow hj hC.room hO h).mono fun _ h ↦ h.imp_right .inl
  · exact .done _ (.inr h)

end

#guard_axioms spec_of_starts

end ProverX64V3Clmul.Whir.LigeroOpen
