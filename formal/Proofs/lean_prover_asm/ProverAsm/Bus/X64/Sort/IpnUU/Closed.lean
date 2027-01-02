module

public import ProverAsm.Bus.X64.Sort.IpnUU.Spec
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Spec
public import ProverAsm.Contract.Sort.Hole

/-!
# `ipnsort<(usize, usize)>` from the placed code: it returns and leaves the hole alone

With the five functions placed on the host (`SortPlaced`) and `110896` bytes of stack, `ipnsort` returns with the slice
sorted from every state that `SortPre` admits (`ipnsort_closed`), and it leaves the runtime's hole alone
(`ipnsort_hole`). Its stop entry, `panic_on_ord_violation`, is not reached: the order is total, so the ends of each merge
meet.
-/

namespace ProverAsm.Bus.X64.Sort.IpnUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey

set_option Elab.async false

@[expose] public section

/-- `ipnsort<(usize, usize)>` and the four functions it reaches, placed on the host. -/
structure SortPlaced [Host] : Prop where
  ipn : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt.code k
  quick : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt6.code k
  sort8 : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt3.code k
  heap : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt5.code k
  median : ∃ k, Placed ProverX64V3Clmul.Std.UsizeUsizeLt2.code k

section
variable [Host] {S : Nat}

/-- **`ipnsort<(usize, usize)>` returns, the slice sorted.** -/
theorem ipnsort_closed (hp : SortPlaced) (hS : 110896 ≤ S) (rt : Runtime) :
    SortS NoStop ipnsortUULabel rt S PairAt 16 21 (List.Pairwise LexLe) := by
  obtain ⟨_, hi⟩ := hp.ipn
  obtain ⟨_, hq⟩ := hp.quick
  obtain ⟨_, h8⟩ := hp.sort8
  obtain ⟨_, hh⟩ := hp.heap
  obtain ⟨_, hm⟩ := hp.median
  exact ipnsort_nostop hi (QsK.SsUU.quicksort_nostop hq hh hm h8 127 S (show 1408 + 56 + (40 + 848) + 848 * (127 + 1) ≤ S by omega)) (by omega)

/-- **`ipnsort<(usize, usize)>` of at most `201` pairs returns**, the slice sorted and the hole left alone, with `15072`
bytes of stack: the recursion is at most `15` deep. -/
theorem ipnsort_few (hp : SortPlaced) (hS : 15072 ≤ S) (rt : Runtime) {xs : List (Nat × Nat)} (hx : xs.length ≤ 201) (σ : RtState) :
    SpecS NoStop (Kraken.label! ipnsortUULabel) (fun m => SortPre rt S σ PairAt 16 21 xs m ∧ True)
      (fun m m' => SortPost rt S σ PairAt 16 (List.Pairwise LexLe) xs m m' ∧ HoleKept m m') := by
  obtain ⟨_, hi⟩ := hp.ipn
  obtain ⟨_, hq⟩ := hp.quick
  obtain ⟨_, h8⟩ := hp.sort8
  obtain ⟨_, hh⟩ := hp.heap
  obtain ⟨_, hm⟩ := hp.median
  exact sort_holeX pairAt_mapped (X := fun _ _ => True) (fun _ _ h => h) rt (fun _ _ σ m hm' => ipnsort_at hi
    (QsK.SsUU.quicksort_nostop hq hh hm h8 14 S (show 1408 + 56 + (40 + 848) + 848 * (14 + 1) ≤ S by omega)) (lim_le_few hx) (by omega) m hm'.1) σ

/-- **`ipnsort<(usize, usize)>` returns, the slice sorted and the hole left alone.** -/
theorem ipnsort_hole (hp : SortPlaced) (hS : 110896 ≤ S) (rt : Runtime) :
    SortHoleSpec ipnsortUULabel rt S PairAt 16 21 (List.Pairwise LexLe) :=
  sort_hole pairAt_mapped rt fun _ _ => ipnsort_closed hp hS _

end

end

#guard_axioms ipnsort_hole
#guard_axioms ipnsort_few

end ProverAsm.Bus.X64.Sort.IpnUU
