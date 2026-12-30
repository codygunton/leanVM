module

public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Witness.EntryProve
public import ProverAsm.Contract.Prove.ColdFirst
import ProverAsm.Heavy

/-!
# The cold state on a host

`cold_premises`: `ColdAt`, `ImageLink` and `SetupStack` hold together in one state, for Prove's whole image, on each
host with the facts of `HostFacts`, and for each stack of a setup up to `0x4000` bytes. The state is that of
`entry_clauses`, at the entry. A site's own state differs from it by `IN_TASK` and the caller's frame, which
`ColdAt.same` allows.

This says nothing of the contracts of the two setups, and the host does not show them.
-/

namespace ProverAsm.Witness.EntryProve

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.EntryLoaded (nat_ofNat not_own)

public section

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- std's error for a path with a NUL byte is not at the address `0` on the host. -/
theorem path_ne (hF : HostFacts G C) : addrOf hrkPathError ≠ 0 := fun h0 => by
  have hm : hrkPathError ∈ proveLabels := by decide +kernel
  have e := hF.data _ hm
  have hx : proveLabels.idxOf hrkPathError < proveLabels.length := List.idxOf_lt_length_of_mem hm
  have hn := hF.few
  have := congrArg BitVec.toNat (h0.symm.trans e)
  unfold idxAddr at this
  rw [nat_ofNat (by omega)] at this
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  omega

end

section
variable [Host] {G C : Label → Nat}

/-- **The premises of a cold dispatch hold together**: the process with no pool, the addresses and the stack, for each
size of at most `0x4000` bytes. -/
theorem cold_premises (hF : HostFacts G C) {S : Nat} (hS : S ≤ 0x4000) :
    ColdAt proveImageAll (wrt 64) σ0 tbP (C scratchDtpoffLabel) scratchEmpty (mP G C) ∧ ImageLink proveImageAll tbP ∧
      SetupStack proveImageAll S σ0 tbP scratchEmpty (mP G C) := by
  have hr := rtPre hF
  have hl := loaded hF
  refine ⟨ColdAt.of_loaded hl proveImageAll_statics (process_start hF) ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩ fun p hp => ?_,
    ⟨hl.link, hl.held.cellsNoWrap, hl.held.cellsGot, hl.held.cellsOff, hl.held.cellsApart, path_ne hF⟩,
    ⟨stack_ok hS, fun q hq => ?_, fun l hlt i hi hs => ?_, rfl, show (0x40000008#64).toNat % 16 = 8 by decide⟩⟩
  · have hp : 2 ^ 62 ≤ p.toNat := hp.1
    show ((dP G C).get? p).isNone = true
    rw [dP_get, ite_eq_right (by omega)]
    rfl
  · have hq := stack_at hS hq
    refine ⟨not_own (by omega), fun ⟨r, hr, hin⟩ => ?_, no_line q⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨A, e, hA⟩ := region_at hF hr
      rw [e] at hin
      have := rgN hin (by omega)
      omega
    · obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
      rw [e] at hin
      have := rgN hin (by omega)
      omega
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hlt)
    have := stack_at hS hs
    rw [e, EntryLoaded.nat_add (by omega)] at this
    omega

end

end

#guard_axioms cold_premises

end ProverAsm.Witness.EntryProve
