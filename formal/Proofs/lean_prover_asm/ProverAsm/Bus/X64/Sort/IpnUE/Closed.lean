module

public import ProverAsm.Bus.X64.Sort.IpnUE.Spec
public import ProverAsm.Bus.X64.Sort.QsUE.Spec
public import ProverAsm.Contract.Sort.Hole
public import ProverX64V3Clmul.Whir.Sorts.Contract

/-!
# `ipnsort<(usize, F192)>` from the placed code: it returns and leaves the hole alone

With the five functions placed on the host (`SortPlaced`) and `13952` bytes of stack, `ipnsort` returns with the slice sorted from every state that `SortPre` admits (`ipnsort_closed`), and it leaves the runtime's hole alone (`ipnsort_hole`). Its stop entry, `panic_on_ord_violation`, is not reached: the order is total, so the ends of each merge meet.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverX64V3Clmul.Whir ProverAsm.Bus.X64.Sort.IpnKey

set_option Elab.async false

@[expose] public section

/-- `ipnsort<(usize, F192)>` and the four functions it reaches, placed on the host. -/
structure SortPlaced [Host] : Prop where
  ipn : ∃ k, Placed TransposeForwardNttSparseExtClosure0Closure0.code k
  quick : ∃ k, Placed TransposeForwardNttSparseExtClosure0Closure05.code k
  small : ∃ k, Placed TransposeForwardNttSparseExtClosure0Closure03.code k
  heap : ∃ k, Placed TransposeForwardNttSparseExtClosure0Closure04.code k
  median : ∃ k, Placed TransposeForwardNttSparseExtClosure0Closure02.code k

section
variable [Host] {S : Nat}

/-- **`ipnsort<(usize, F192)>` returns, the slice sorted.** -/
theorem ipnsort_closed (hp : SortPlaced) (hS : 13952 ≤ S) (rt : Runtime) :
    SortS NoStop ipnsortUsizeELabel rt S UsizeEAt 32 21 (List.Pairwise fun x y ↦ x.1 ≤ y.1) := by
  obtain ⟨_, hi⟩ := hp.ipn
  obtain ⟨_, hq⟩ := hp.quick
  obtain ⟨_, hs⟩ := hp.small
  obtain ⟨_, hh⟩ := hp.heap
  obtain ⟨_, hm⟩ := hp.median
  exact ipnsort_nostop hi (QsUE.quicksort_nostop hq hs hh hm 127 S (by omega))

/-- **`ipnsort<(usize, F192)>` meets its contract without a stop.** -/
theorem usizeE_spec (hp : SortPlaced) (hS : 13952 ≤ S) (rt : Runtime) : Sorts.UsizeESpec rt S :=
  fun σ xs => (ipnsort_closed hp hS rt σ xs).spec

/-- **`ipnsort<(usize, F192)>` returns, the slice sorted and the hole left alone.** -/
theorem ipnsort_hole (hp : SortPlaced) (hS : 13952 ≤ S) (rt : Runtime) :
    SortHoleSpec ipnsortUsizeELabel rt S UsizeEAt 32 21 (List.Pairwise fun x y ↦ x.1 ≤ y.1) :=
  sort_hole usizeEAt_mapped rt fun _ _ ↦ ipnsort_closed hp hS _

end

end

#guard_axioms usizeE_spec
#guard_axioms ipnsort_hole

end ProverAsm.Bus.X64.Sort.IpnUE
