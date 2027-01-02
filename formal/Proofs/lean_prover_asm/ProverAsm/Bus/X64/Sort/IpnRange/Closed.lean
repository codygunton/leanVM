module

public import ProverAsm.Bus.X64.Sort.IpnRange.Spec
public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Spec
public import ProverAsm.Contract.Sort.Hole

/-!
# `ipnsort<Range<usize>>` from the placed code: it returns and leaves the hole alone

With the five functions placed on the host (`SortPlaced`) and `112928` bytes of stack, `ipnsort` returns with the slice
sorted from every state that `SortPre` admits (`ipnsort_closed`), and it leaves the runtime's hole alone
(`ipnsort_hole`). Its stop entry, `panic_on_ord_violation`, is not reached: the order is total, so the ends of each merge
meet.
-/

namespace ProverAsm.Bus.X64.Sort.IpnRange

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

/-- `ipnsort<Range<usize>>` and the four functions it reaches, placed on the host. -/
structure SortPlaced [Host] : Prop where
  ipn : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure0.code k
  quick : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure05.code k
  sort8 : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure03.code k
  heap : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure04.code k
  median : ∃ k, Placed ProverX64V3Clmul.Bus.Closure10Closure2Closure02.code k

section
variable [Host] {S : Nat}

/-- **`ipnsort<Range<usize>>` returns, the slice sorted.** -/
theorem ipnsort_closed (hp : SortPlaced) (hS : 112928 ≤ S) (rt : Runtime) :
    SortS NoStop ipnsortRangeLabel rt S PairAt 16 21 (List.Pairwise fun x y ↦ x.1 ≤ y.1) := by
  obtain ⟨_, hi⟩ := hp.ipn
  obtain ⟨_, hq⟩ := hp.quick
  obtain ⟨_, h8⟩ := hp.sort8
  obtain ⟨_, hh⟩ := hp.heap
  obtain ⟨_, hm⟩ := hp.median
  exact ipnsort_nostop hi (QsK.SsRng.quicksort_nostop hq hm hh h8 127 S (show 1408 + 24 + (40 + 864) + 864 * (127 + 1) ≤ S by omega))

/-- **`ipnsort<Range<usize>>` of at most `201` ranges returns**, the slice sorted and the hole left alone, with `15296`
bytes of stack: the recursion is at most `15` deep. -/
theorem ipnsort_few (hp : SortPlaced) (hS : 15296 ≤ S) (rt : Runtime) {xs : List (Nat × Nat)} (hx : xs.length ≤ 201) (σ : RtState) :
    SpecS NoStop (Kraken.label! ipnsortRangeLabel) (fun m => SortPre rt S σ PairAt 16 21 xs m ∧ True)
      (fun m m' => SortPost rt S σ PairAt 16 (List.Pairwise fun x y ↦ x.1 ≤ y.1) xs m m' ∧ HoleKept m m') := by
  obtain ⟨_, hi⟩ := hp.ipn
  obtain ⟨_, hq⟩ := hp.quick
  obtain ⟨_, h8⟩ := hp.sort8
  obtain ⟨_, hh⟩ := hp.heap
  obtain ⟨_, hm⟩ := hp.median
  exact sort_holeX pairAt_mapped (X := fun _ _ => True) (fun _ _ h => h) rt (fun _ _ σ m hm' => ipnsort_at hi
    (QsK.SsRng.quicksort_nostop hq hm hh h8 14 S (show 1408 + 24 + (40 + 864) + 864 * (14 + 1) ≤ S by omega)) (IpnKey.lim_le_few hx) m hm'.1) σ

/-- **`ipnsort<Range<usize>>` returns, the slice sorted and the hole left alone.** -/
theorem ipnsort_hole (hp : SortPlaced) (hS : 112928 ≤ S) (rt : Runtime) :
    SortHoleSpec ipnsortRangeLabel rt S PairAt 16 21 (List.Pairwise fun x y ↦ x.1 ≤ y.1) :=
  sort_hole pairAt_mapped rt fun _ _ => ipnsort_closed hp hS _

end

end

#guard_axioms ipnsort_hole
#guard_axioms ipnsort_few

end ProverAsm.Bus.X64.Sort.IpnRange
