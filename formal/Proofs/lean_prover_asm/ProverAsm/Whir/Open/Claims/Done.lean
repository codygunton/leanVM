module

public import ProverAsm.Whir.Open.Claims.Calls
public import ProverAsm.Whir.Open.Claims.Append
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Heavy

/-!
# A claim is in (x86-64)

`claim_done`: from directive 2575 to 2582 the block of the claim's factors is freed, and the state is that of one more claim.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

@[expose] public section

/-- **Directive 2575**: claim `i` is in, its factors still have their block `b`. -/
structure AtIn [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (b : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (loopTerms a (i + 1)) (claimsAfter a (i + 1)).2.1.toList (claimWords a pw i) m
  r12 : reg m .r12 = BitVec.ofNat 64 i
  rbx : reg m .rbx = b
  r15 : reg m .r15 = a.stackVec

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {k i : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {b : BitVec 64}

/-- **The factors' block is freed**, from directive 2575 to 2582. -/
theorem claim_done (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : AtIn rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b st.data)
    (hpc : st.pc = Host.addrOf (k + 2575)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2582) ∧ ∃ σ2 own2, AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 (i + 1) z.data) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have B := h.built
  have hms : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  let g := ghosts m0 openFrame [gotAddr "free", BitVec.ofNat 64 i, b, a.stackVec, claimPtr a i]
  have hrs : tW.regions g = frameReg m0 openFrame 16 :: [(gotAddr "free", 8)] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wW hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.r12, h.rbx, h.r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 128) (v := (claimPtr a i).toNat) (by simp [claimWords])) rfl, (by show WordAt _ (gotAddr "free" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine go_free (b := (b, 32 * a.μ)) (x := []) (more' := loopWords a pw) E hfree hSr B hc (by decide +kernel) rfl (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hl.2.2.1 (go_reg hl .rdi (.var 20) (by decide +kernel) rfl) hz
    fun r σ2 hpc2 hsv _ _ hr2 B2 ↦ .done _ ⟨hr2, hpc2.trans hl.2.2.2, σ2, _, B2, ?_, ?_, ?_⟩
  · refine (hsv .r12 rfl).trans (go_reg hl .r12 (.bin .add .W64 (.var 19) (.lit 1)) (by decide +kernel) ?_)
    show BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = _
    rw [addW, ← BitVec.ofNat_add]
  · refine (hsv .r14 rfl).trans (go_reg hl .r14 (.bin .add .W64 (.lit 56) (.var 22)) (by decide +kernel) ?_)
    show BinOp.add.apply .W64 (BitVec.ofNat 64 56) (claimPtr a i) = _
    rw [addW, claimPtr, claimPtr, off, off, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc]
  · exact (hsv .r15 rfl).trans (go_reg hl .r15 (.var 21) (by decide +kernel) rfl)

end

#guard_axioms claim_done

end ProverAsm.Whir.Open.Claims
