module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverAsm.Runtime.X64.ClaimEnds
public import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The stops of `skip_sums`' claim closure (x86-64)

Closure1 stops only where an allocation of `SkipBlock::new` or of the totals failed (`skipCalls`). Its bounds checks and `Witness::layer`'s
panics are refuted from the job's memory (`SkipInv`, `LayerHas`).

- `SkipStop`: a claim's stop, after one of these calls failed;
- `skipStop_ok`: a dispatch's claims may have it;
- `skipStop_of`: the stop, from a run that starts at the failed call's return.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- **The calls whose failure is a claim's only stop**: `malloc` of each of the three weight vectors, `posix_memalign` of the box (it answers an
error code) and `calloc` of the totals, each by its return address. -/
def skipCalls [Host] (k : Nat) : List LibSite :=
  [.c "malloc" (Host.addrOf (k + b9Offset)) VecExit, .c "malloc" (Host.addrOf (k + b18Offset)) VecExit,
    .c "malloc" (Host.addrOf (k + b27Offset)) VecExit,
    ⟨"posix_memalign", Host.addrOf (k + b37Offset), fun v ↦ v.setWidth 32 ≠ 0, BoxExit, fun _ _ ↦ True⟩,
    .c "calloc" (Host.addrOf (k + b41Offset)) VecExit]

/-- **A claim's stop**: one of `skipCalls` failed. -/
abbrev SkipStop [Host] (k : Nat) : MachineState → Prop := ClaimNull (skipCalls k)

end

public section

variable [Host] {k : Nat} {st : MachineState}

theorem skip_allocExits : AllocExits (skipCalls k) := fun s hs st h hr ↦ by
  simp only [skipCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  exacts [FailStop.alloc h, FailStop.alloc h, FailStop.alloc h, ⟨.inl h.1, h.2⟩, FailStop.alloc h]

theorem skipStop_ok : StopsOk (SkipStop k) := claimNull_ok skip_allocExits

theorem SkipStop.atStop (h : SkipStop k st) : AtStop st := (h.alloc skip_allocExits).atStop

/-- The stop after the failed call `s`, from a run that starts at the call's return. -/
theorem skipStop_of {s : LibSite} (hs : s ∈ skipCalls k) (hpc : st.pc = s.ret) (h0 : s.fails (reg st.data .rax)) (href : Host.refuses)
    (h : Eventually (step1 Host.exe) s.exit st) : Eventually (step1 Host.exe) (SkipStop k) st :=
  (eventually_reaches h).mono fun _ ⟨h, hr⟩ ↦ ⟨s, hs, st, hpc, h0, hr, h, href⟩

end

end ProverX64V3Clmul.KeccakGkr.Skip

#guard_axioms ProverX64V3Clmul.KeccakGkr.Skip.skipStop_ok
