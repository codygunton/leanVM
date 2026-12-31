module

public import ProverX64V3Clmul.Runtime.Threads.Pool.Sites
public import Elf.X64.Sym.Walk

/-!
# Every opening of the pool has the same tail (threads, step 2)

A site opens the pool for a job by storing the job's three words (sources and the code between them vary from site
to site), then `0` to the counter (128), to `exited` (384) and to the entry word (256), in that order, by plain
`movq`s, and then bumping the generation (offset 0) by `lock incq`. The three stores of `0` reach memory in order:
an entry passes an older one only if one of them is a streaming store (`Ent.Pass`), and these are plain. The
`lock incq` drains thread 0's buffer first, so all three have landed when the generation moves.

- `OpeningShape F i r`: the four directives of the tail from index `i` of `F`, the pool's base in `r`;
- `all_openings`: the 71 openings that `scripts/openings-gen.py` finds in the assembly (`Pool/Sites.lean`) have it,
  checked by the kernel.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `movq $0, d(%r)`. -/
def storeZero (r : Reg64) (d : Int64) : Directive :=
  .instr (.regular .W64 .W64 (.mov (.mem { base := some (.reg r), idx := none, disp := .int64 d }) (.imm (.int64 0))))

/-- `lock incq (%r)`. -/
def lockIncq (r : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.lock .inc { base := some (.reg r), idx := none, disp := .int64 0 }))

/-- **The tail of an opening**, the pool's base in `r`: `0` to the counter, to `exited` and to the entry word, then
the generation bumped. -/
def openingTail (r : Reg64) : List Directive :=
  [storeZero r 128, storeZero r 384, storeZero r 256, lockIncq r]

/-- **The opening at index `i` of `F`**, the pool's base in `r`. -/
def OpeningShape (F : List Directive) (i : Nat) (r : Reg64) : Prop :=
  (dropN i F).take 4 = openingTail r

instance (F : List Directive) (i : Nat) (r : Reg64) : Decidable (OpeningShape F i r) :=
  inferInstanceAs (Decidable (_ = _))

end

public section

/-- **Every opening has the tail**, the kernel checking each of the 71. -/
theorem all_openings : ∀ o ∈ openings, OpeningShape o.1 o.2.1 o.2.2 := by decide +kernel

theorem openings_length : openings.length = 71 := by decide +kernel

/-- The tail's directives, one by one. -/
theorem opening_at {F : List Directive} {i : Nat} {r : Reg64} (h : OpeningShape F i r) :
    F[i]? = some (storeZero r 128) ∧ F[i + 1]? = some (storeZero r 384) ∧ F[i + 2]? = some (storeZero r 256) ∧
      F[i + 3]? = some (lockIncq r) := by
  unfold OpeningShape at h
  rw [dropN_eq] at h
  have e : ∀ j < 4, F[i + j]? = (openingTail r)[j]? := fun j hj ↦ by
    rw [← h, List.getElem?_take_of_lt hj, List.getElem?_drop]
  exact ⟨(Nat.add_zero i ▸ e 0 (by decide)).trans rfl, (e 1 (by decide)).trans rfl, (e 2 (by decide)).trans rfl,
    (e 3 (by decide)).trans rfl⟩

end

end ProverAsm.Threads.Pool
