module

public import ProverAsm.Whir.Open.Claims.NewLast
public import ProverAsm.Whir.Open.Claims.Push
public import ProverAsm.Whir.Open.Claims.Head
import ProverAsm.Heavy

/-!
# The claims' loop (x86-64)

`claims_loop`: from directive 2532, where the terms have no claim yet, to 2986, where all are in. Or the run ends at a refused allocation of this stage.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- **The callees of the claims' loop**, each with `Sr` bytes of stack. -/
structure LoopFns [Host] (rt : Runtime) (ke Sr : Nat) : Prop where
  malloc : MallocSpec rt Sr
  memalign : PosixMemalignSpec rt Sr
  free : FreeSpec rt Sr
  memcpy : MemcpySpec rt Sr
  extend : ExtendSpec ke rt Sr
  growClaims : GrowOneAbortFor ProverX64V3Clmul.Runtime.GrowOneVerifier.entryLabel 8 8 rt Sr
  growPatterns : GrowOneAbortFor ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel 120 8 rt Sr

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k i ke : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite}

/-- **One claim**, from directive 2584 to 2582. -/
theorem turn (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hf : LoopFns rt ke Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (h : AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i st.data) (hpc : st.pc = Host.addrOf (k + 2584)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2582) ∧ ∃ σ2 own2, AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 (i + 1) z.data)) st := by
  refine (turn_found (calls := calls) E hf.malloc hf.extend hSr hn hi h hpc hr).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r1, σ1, own1, b, q, h1, rbp, hv, hx⟩
  · exact .done _ (.inl hz)
  refine Eventually.bind (show Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2575) ∧ ∃ σ2 own2, AtIn rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 i b z.data)) z from ?_)
    fun z hz ↦ ?_
  · rcases hx with ⟨hp, hnone⟩ | ⟨hp, j, hj, r14⟩
    · exact new_pattern E hf.malloc hf.memalign hf.free hf.memcpy hf.extend hf.growPatterns hSr hn hi hnone h1 rbp hp r1
    · exact push_claim E hf.growClaims hSr hn hi hj h1 hv r14 hp r1
  · rcases hz with hz | ⟨r2, hp, σ2, own2, h2⟩
    · exact .done _ (.inl hz)
    · exact (claim_done E hf.free hSr h2 hp r2).mono fun z ⟨r3, hp, σ3, own3, h3⟩ ↦ .inr ⟨r3, hp, σ3, own3, h3⟩

/-- **The claims' loop**, from directive 2532 to 2986. -/
theorem claims_loop (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hf : LoopFns rt ke Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (h : AtEmpty rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 2532)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2986) ∧ ∃ σ2 own2, AtClaims rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines e pt pw ct cw)) st := by
  have loop : ∀ n i σ' own, a.rest.length - i = n → i < a.rest.length → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 2584) → AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i y.data →
      Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2986) ∧ ∃ σ2 own2, AtClaims rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines e pt pw ct cw)) y := fun n ↦ by
    induction n with
    | zero => exact fun i _ _ h1 h2 ↦ absurd h1 (by omega)
    | succ n ih =>
      intro i σ' own h1 h2 y hy hpy h
      refine (turn (calls := calls) E hf hSr hn h2 h hpy hy).bind fun z hz ↦ ?_
      rcases hz with hz | ⟨r1, p1, σ1, own1, h1'⟩
      · exact .done _ (.inl hz)
      refine (claims_next E hn h2 h1' p1 r1).bind fun z ⟨r2, hx⟩ ↦ ?_
      rcases hx with ⟨p2, h3⟩ | ⟨p2, hlt, h3⟩
      · exact .done _ (.inr ⟨r2, p2, σ1, own1, h3⟩)
      · exact ih (i + 1) σ1 own1 (by omega) hlt z r2 p2 h3
  refine (claims_enter E hn h hpc hr).bind fun z ⟨r1, hx⟩ ↦ ?_
  rcases hx with ⟨p1, h1⟩ | ⟨p1, h0, h1⟩
  · exact .done _ (.inr ⟨r1, p1, σ', own, h1⟩)
  · exact loop _ 0 σ' own rfl h0 z r1 p1 h1

end

#guard_axioms claims_loop

end ProverAsm.Whir.Open.Claims
