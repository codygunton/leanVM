module

public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.MerkleSite
public import ProverAsm.Runtime.Placed
import ProverAsm.Heavy

/-!
# The stacks of the sink's calls are off the hole

`SinkCodeStepsOnce InHole` asks for a sink call only if its stack is off the hole. `stack_off_hole`: a stack in data
memory is off the hole, if the hole is unmapped. `inRange_nested`: a callee's stack lies in its caller's if the callee's
RSP is `k` below the caller's, and the callee's `S'` bytes and `k` are at most the caller's `S`.

**The numbers for `transform`'s calls.** `k` is from the frames in the pinned assembly. They are not proved here: the
proof at each call site gets `k` from its walk. `Sr` is `transform`'s stack, `S'` a claim's, `Ss` the sink's.

- `transform` pushes 6 registers and takes 568 bytes, so a callee is entered 624 below `transform`'s RSP. The sink that
  `transform` calls itself (one thread, no deep rows) needs `Ss + 624 ≤ Sr`.
- `drain` from `transform` needs `S' + drainFrame + 624 ≤ Sr`.
- The pooled closure that hands rows over pushes 3 registers: `k = 32`, so `Ss + 32 ≤ S'`.
- The pooled closure of the deep rows pushes 6 registers and takes 104 bytes: `k = 160`, so `Ss + 160 ≤ S'`. If
  `transform` calls this closure itself, `k = 784`, so `Ss + 784 ≤ Sr`.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The `S' + 8` bytes at `r' - S'` are of the `S + 8` bytes at `r - S`, if `r'` is `k` below `r` and `S' + k ≤ S`. -/
theorem inRange_nested {r r' : BitVec 64} {S S' k : Nat} (hS : S ≤ r.toNat) (hr : r'.toNat + k = r.toNat)
    (hk : S' + k ≤ S) {q : BitVec 64} (hq : InRange (r' - BitVec.ofNat 64 S') (S' + 8) q) :
    InRange (r - BitVec.ofNat 64 S) (S + 8) q := by
  have h1 := Fragment.sub_toNat hS
  have h2 := Fragment.sub_toNat (x := r') (n := S') (by omega)
  have := r.isLt
  have := q.isLt
  unfold InRange at hq ⊢
  rw [BitVec.toNat_sub, h2] at hq
  rw [BitVec.toNat_sub, h1]
  omega

/-- **A stack in data memory is off the hole**, if no byte of the hole is data memory. -/
theorem stack_off_hole {m : MachineData} {S : Nat} (hs : StackOk m S) (hh : HoleUnmapped m.dmem) {q : BitVec 64}
    (hq : scratchRet m S q) : ¬ InHole q := fun hi ↦ by
  have hq' : (q - (rspOf m - BitVec.ofNat 64 S)).toNat < S + 8 := hq
  have hm := hs.2.2 _ hq'
  rw [← eq_add_of_inRange hq, Option.isNone_iff_eq_none.mp (hh q hi)] at hm
  cases hm

end

#guard_axioms stack_off_hole

end ProverAsm.Contract.Commit
