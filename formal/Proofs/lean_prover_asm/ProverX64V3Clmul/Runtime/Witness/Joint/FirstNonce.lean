import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Runtime.OnRun
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Keccak.X64.FirstNonce.Reach
import ProverAsm.Keccak.X64.FirstNonce.ProjectionTarget
import ProverAsm.Witness.ColdFill
import ProverAsm.Contract.Prove.ImageTables

/-!
# C2.02 on the joint host

C2.02 (`Deployment.C2.Target.C202NonceProjection`) starts at a state of `first_nonce` after the 23 rounds of its first
batch: the cut `post`, with the facts `fact m0 23`. Here such a state is reached on `hostS`:

- `mN`: a call of `first_nonce` in the memory of `ColdFill.dC`, which holds Prove's image at `hostS`'s addresses and
  is data memory below `0x40001000`: the stack below `0x40000008`, a template at `0x20000000`, the position `0`, the
  range `[0, 64)` and the mask `0xf`. `preN`: it meets `FirstNoncePre`, the tables coming from the image (`fileC`).
- `c202_premises`: `first_nonce` is placed on `hostS`, and from its entry at `mN` the machine reaches a state at `post`
  with `fact mN 23` (`post_of_entry`). An execution from the entry exists (`trace_exists`), and it meets that state.
- The example: C2.02's premises hold together there, so its conclusion follows.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Witness ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All
open ProverAsm.Statement ProverAsm.Statement.Keccak ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Keccak.X64.FirstNonce

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The memory: Prove's image at the host's addresses, data memory below `0x40001000`. -/
abbrev dN : DataMem := ColdFill.dC slotOf (PlaceCells.startOf cellsAt)

/-- **A call of `first_nonce`**: the stack below `0x40000008`, the template at `0x20000000`, position `0`, the nonces
from `0` to `64`, the mask `0xf`. -/
def mN : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20000000, rsi := 0, rdx := 0, rcx := 64, r8 := 0xf }
  dmem := dN
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem stackN_eq : rspOf mN - BitVec.ofNat 64 firstNonceStack = BitVec.ofNat 64 (0x40000008 - 2680) := by decide

theorem stackN : StackOk mN firstNonceStack := by
  refine ⟨by decide, by decide, ?_⟩
  rw [stackN_eq]
  exact ColdFill.dX_mapped (by decide)

/-- The tables of `first_nonce` are in Prove's image, below `0x5000000` or in the thread block: off the stack. -/
theorem tablesN : TablesAt mN firstNonceStack firstNonceTables := by
  refine tablesAt_of stackN (fun t ht ↦ (ColdFill.fileC factsS).table t (firstNonceTables_sub ht))
    (fun t ht ↦ (ColdFill.linkC factsS).link.noWrap _ (List.mem_append_left _ (table_fixed (firstNonceTables_sub ht))))
    firstNonceTables_pos fun t ht q hq hx ↦ ?_
  have himg := ColdFill.imageC factsS ⟨_, fixed_region (table_fixed (firstNonceTables_sub ht)), hq⟩
  unfold scratchRet at hx
  rw [stackN_eq] at hx
  have := rgN hx (by decide)
  omega

theorem bufN : BufAt mN firstNonceStack (reg mN .rdi) 200 := by
  refine ⟨?_, by unfold NoWrap; decide, .inl (by decide)⟩
  show Mapped dN (BitVec.ofNat 64 0x20000000) 200
  exact ColdFill.dX_mapped (by decide)

/-- **`mN` meets `first_nonce`'s precondition.** -/
theorem preN : FirstNoncePre mN := ⟨rfl, stackN, tablesN, bufN, by decide⟩

/-- The range is not empty. -/
theorem rangeN : ProverAsm.Keccak.X64.FirstNonce.startOf mN < stopOf mN := by decide

/-- **C2.02's premises hold together on the joint host**: `first_nonce` is placed, `mN`'s stack is there, and a state
after the 23 rounds of the first batch, at `post` with `fact mN 23`, is reached from the entry. -/
theorem c202_premises : ∃ k g st, Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k ∧ StackOk mN firstNonceStack ∧
    At2 k mN 24 Out0 H0 post (fact mN 23) g st := by
  obtain ⟨k, hk⟩ := placedS_Keccak_LanesFirstNonce
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ False.elim h) (⟨mN, Host.addrOf k⟩ : MachineState)
  obtain ⟨j, -, g, hA⟩ := NativeRustcX64.Eventually.along_trace
    (post_of_entry (tr := step1 Host.exe) (fun _ _ h ↦ h.step1) hk preN rangeN) ht (by rw [h0]; rfl) h0
  exact ⟨k, g, t j, hk, stackN, hA⟩

/-- **C2.02 on the joint host**: its premises hold at a state after the 23 rounds, so its conclusion: the test, with
the four tested words. -/
example : ∃ k g st, Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code k ∧ StackOk mN firstNonceStack ∧
    At2 k mN 24 Out0 H0 post (fact mN 23) g st ∧
    Eventually (step1 Host.exe) (fun s => ∃ g',
      At2 k mN 24 Out0 H0 (test 0) (fact mN 24) g' s ∧
      firstOf g' = firstOf g ∧
      ∀ lane : Fin 4, g' (testG lane.val) = (tested mN (firstOf g) lane.val).toBitVec) st := by
  obtain ⟨k, g, st, hk, hs, hA⟩ := c202_premises
  exact ⟨k, g, st, hk, hs, hA, Deployment.C2.Target.nonceProjection k mN g st hk hs hA⟩

end ProverX64V3Clmul.Runtime.Witness.Joint

#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.preN
#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.c202_premises
