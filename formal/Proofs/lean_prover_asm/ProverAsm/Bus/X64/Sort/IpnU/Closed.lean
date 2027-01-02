module

public import ProverAsm.Bus.X64.Sort.IpnU.Spec
public import ProverAsm.Bus.X64.Sort.QsU.Spec
public import ProverAsm.Contract.Sort.Hole
public import ProverAsm.Contract.Sort.Pcs

/-!
# `ipnsort<usize>` from the placed code: it returns and leaves the hole alone

With the four functions placed on the host (`SortPlaced`), `memcpy`'s contract with `Sc` bytes of stack
and `Sc + 50560` bytes, `ipnsort` returns with the slice sorted from every state that `SortPre` admits
(`ipnsort_closed`), and it leaves the runtime's hole alone (`ipnsort_hole`). Its stop entry, `panic_on_ord_violation`, is
not reached: the order is total, so the ends of each merge meet.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort

set_option Elab.async false

@[expose] public section

/-- `ipnsort<usize>` and the three functions it reaches, placed on the host. -/
structure SortPlaced [Host] : Prop where
  ipn : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt.code k
  quick : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt4.code k
  heap : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt3.code k
  median : ∃ k, Placed ProverX64V3Clmul.Std.UsizeLt2.code k

section
variable [Host] {S Sc : Nat} {rt : Runtime}

/-- **`ipnsort<usize>` returns, the slice sorted.** -/
theorem ipnsort_closed (hp : SortPlaced) (hcpy : MemcpySpec rt Sc) (hS : Sc + 50560 ≤ S) :
    SortS NoStop ipnsortUsizeLabel rt S UsizeAt 8 21 (List.Pairwise (· ≤ ·)) := by
  obtain ⟨_, hi⟩ := hp.ipn
  obtain ⟨_, hq⟩ := hp.quick
  obtain ⟨_, hh⟩ := hp.heap
  obtain ⟨_, hm⟩ := hp.median
  exact ipnsort_nostop hi (QsU.quicksort_nostop hq hh hm hcpy 127 S
    ((Nat.add_assoc Sc 1408 (384 * (127 + 1))).trans_le (Nat.le_trans (Nat.add_le_add_left (by decide) Sc) hS)))

/-- **`ipnsort<usize>` returns, the slice sorted and the hole left alone.** -/
theorem ipnsort_hole (hp : SortPlaced) (hcpy : MemcpySpec rt Sc) (hS : Sc + 50560 ≤ S) :
    SortHoleSpec ipnsortUsizeLabel rt S UsizeAt 8 21 (List.Pairwise (· ≤ ·)) :=
  sort_hole usizeAt_mapped rt fun U σ0 => ipnsort_closed hp (memcpy_holeRt hcpy U σ0) hS

/-- **`ipnsort<usize>` meets its contract.** -/
theorem ipnsort_spec (hp : SortPlaced) (hcpy : MemcpySpec rt Sc) (hS : Sc + 50560 ≤ S) : IpnsortUsizeSpec rt S :=
  fun σ xs => (ipnsort_closed hp hcpy hS σ xs).any

end

end

#guard_axioms ipnsort_hole

end ProverAsm.Bus.X64.Sort.IpnU
