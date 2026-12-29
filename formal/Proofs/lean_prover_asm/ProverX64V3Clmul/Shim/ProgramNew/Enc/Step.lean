module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Arm
public import ProverAsm.Heavy

/-!
# `Program::new`'s encode loop (W1): `EncStep`

`enc_step`: from instruction `pc`'s arm, through `TABLES`' initializer when it is not built
(`arm_step`, `ini_step`, `rin_step`), the arm's calls of `g_pow` (`tab_step`, then `aft_call` by
induction on the calls left, `to_st`), the stores (`st_step`) and the dispatch (`nx_step`), to the
next instruction's arm or, past the last, to `valid0`; or a stop entry. The internal panics on the
way are dead: `.LBB188_26` (`tab_step`: `TABLES`' first table has `2^16` words), `.LBB188_327`
(`st_step`: every stored index is below `16 n`) and `.LBB188_87` (`arm_step`: a `KECCAK`'s flags
are valid). The callees' contracts are hypotheses: `g_pow`'s (`GPowSpec`) and the initializer's
call (`GInitCall`), with `Sc` bytes of stack.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- What an instruction's encoding reaches: `EncStep`'s ends. -/
def EncOut (rt : Runtime) (S : Nat) (r : Run) (pc : Nat) (st : MachineState) : Prop :=
  AtAllocFailure st ∨ (∃ j', r.In S (arm j') (PArm rt r (pc + 1) j') st) ∨ r.In S valid0 (PValid0 rt r) st ∨
    r.In S err87 (PErr87 rt r) st

/-- **From the stores**: the next instruction's arm or `valid0`. -/
theorem from_st (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {s : MachineState} (hA : r.At S st (Pst rt r pc) g s) :
    Eventually (step1 Host.exe) (EncOut rt S r pc) s :=
  (st_step hr hS hA).bind fun _ h => h.elim
    (fun ⟨_, hN⟩ => (nx_step hr hS hN).mono fun _ h => .inr (.inl h))
    fun h => .done _ (.inr (.inr (.inl h)))

/-- **After call `t` of `g_pow`**, by induction on the calls left: to the stores, then on. -/
theorem from_aft (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) (hgp : GPowSpec rt Sc) {pc j : Nat} :
    ∀ n t, nCalls j - t ≤ n → 1 ≤ t → t ≤ nCalls j → ∀ g s,
      r.At S (aft j t) (F rt r pc j (knownAt j t) true) g s →
      Eventually (step1 Host.exe) (EncOut rt S r pc) s := by
  have hS' : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    intro t hn ht1 ht g s hA
    obtain rfl : t = nCalls j := by omega
    exact (to_st hr hS' hA).bind fun _ ⟨_, hB⟩ => from_st hr hS' hB
  | succ n ih =>
    intro t hn ht1 ht g s hA
    rcases Nat.lt_or_ge t (nCalls j) with hlt | hge
    · exact (aft_call hr hS hgp ht1 hlt hA).bind fun _ h => h.elim
        (fun ⟨_, hB⟩ => ih (t + 1) (by omega) (by omega) hlt _ _ hB) fun h => .done _ (.inl h)
    · obtain rfl : t = nCalls j := by omega
      exact (to_st hr hS' hA).bind fun _ ⟨_, hB⟩ => from_st hr hS' hB

/-- **From `TABLES` built**: the arm's calls of `g_pow`, then on. -/
theorem from_tab (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) (hgp : GPowSpec rt Sc) {pc j : Nat}
    {b : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (tab j b) (Ptab rt r pc j) g st) :
    Eventually (step1 Host.exe) (EncOut rt S r pc) st := by
  have hc1 : 1 ≤ nCalls j := by
    have hj : j < 6 := hA.p.1.1.2.1 ▸ opTag_lt _
    interval_cases j <;> decide
  exact (tab_step hr hS hgp hA).bind fun _ h => h.elim
    (fun ⟨_, hB⟩ => from_aft hr hS hgp _ 1 le_rfl le_rfl hc1 _ _ hB) fun h => .done _ (.inl h)

/-- **W1, `EncStep`**: an instruction encoded and stored, to the next one's arm or `valid0`, given
`g_pow`'s contract and the initializer's call with `Sc` bytes of stack. -/
theorem enc_step (hS : Sc + fsz ≤ S) (hgp : GPowSpec rt Sc) (hgi : GInitCall rt Sc) :
    EncStep rt S := by
  intro r hr pc j g st hA
  have hS' : fsz ≤ S := by omega
  refine (arm_step hr hS' hA).bind fun _ h => h.elim (fun ⟨_, hI⟩ => ?_)
    fun ⟨_, _, hT⟩ => from_tab hr hS hgp hT
  exact (ini_step hr hS hgi hI).bind fun _ h => h.elim
    (fun ⟨_, hR⟩ => (rin_step hr hS' hR).bind fun _ ⟨_, _, hT⟩ => from_tab hr hS hgp hT)
    fun h => .done _ (.inl h)

end

end

#guard_axioms enc_step

end ProverX64V3Clmul.Shim.ProgramNew.Enc
