module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Sorts
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Spec

/-!
# `drift::sort` and `quicksort`, tied together

The two call each other: lazy `drift::sort` calls `quicksort` with the limit `2 ilog2 n ≤ 28`; `quicksort`, at the
limit `0`, eager `drift::sort`; that one, `quicksort` on at most `32` entries, the small sort. So the
contracts follow in that order, from the last (`eager_spec`, `quicksort_spec`, `lazy_spec`). With at most
`144` bytes for `memcpy` the stack is the frames' sum `driftsortBcFrames` less `driftsort_main`'s own `4176`: `5888`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Host] {rt : Runtime} {kd kq km M S : Nat}

/-- **Eager `drift::sort`'s contract.** -/
theorem eager_spec (hd : Placed ProverX64V3Clmul.Isa.FieldKClosure03.code kd)
    (hq : Placed ProverX64V3Clmul.Isa.FieldKClosure04.code kq) (hcpy : MemcpySpec rt M) (h144 : 144 ≤ M)
    (hS : 784 + M ≤ S) : DriftSpec rt S true :=
  Sort.drift_spec hd (Sq := M) (Lq := 0) (L := 28) (show M + 784 ≤ S by omega) (Qs.qs_small hq h144 0)
    (fun h => by cases h) (fun h => by cases h) le_rfl (hcpy.up (show M ≤ S - 784 by omega))

/-- **`quicksort`'s contract** for the limits up to `28`. -/
theorem quicksort_spec (hd : Placed ProverX64V3Clmul.Isa.FieldKClosure03.code kd)
    (hq : Placed ProverX64V3Clmul.Isa.FieldKClosure04.code kq)
    (hm : Placed ProverX64V3Clmul.Isa.FieldKClosure02.code km) (hcpy : MemcpySpec rt M) (h144 : 144 ≤ M)
    (hS : 29 * 144 + 784 + M ≤ S) : QsSpec rt S 28 :=
  Qs.Part.qs_spec hq hm hcpy (eager_spec hd hq hcpy h144 le_rfl) (N := 784 + M) (by omega) le_rfl (by omega) 28 S
    (by omega)

/-- **Lazy `drift::sort`'s contract.** -/
theorem lazy_spec (hd : Placed ProverX64V3Clmul.Isa.FieldKClosure03.code kd)
    (hq : Placed ProverX64V3Clmul.Isa.FieldKClosure04.code kq)
    (hm : Placed ProverX64V3Clmul.Isa.FieldKClosure02.code km) (hcpy : MemcpySpec rt M) (h144 : 144 ≤ M)
    (hS : 784 + 29 * 144 + 784 + M ≤ S) : DriftSpec rt S false :=
  Sort.drift_spec hd (Sq := S - 784) (Lq := 28) (L := 28) (show S - 784 + 784 ≤ S by omega)
    ((quicksort_spec hd hq hm hcpy h144 (by omega)).le 32) (fun _ => quicksort_spec hd hq hm hcpy h144 (by omega))
    (fun _ => quicksort_spec hd hq hm hcpy h144 (by omega)) le_rfl (hcpy.up (show M ≤ S - 784 by omega))

end

#guard_axioms quicksort_spec
#guard_axioms lazy_spec

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift
