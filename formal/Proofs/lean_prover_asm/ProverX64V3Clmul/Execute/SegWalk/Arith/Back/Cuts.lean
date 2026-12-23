module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`: the cuts

`back`'s entry `.LBB520_821` (directive 4567), as `cells` leaves it (`BackPre`): R12 `aa`, RBP
`ab`, `ac` at `48(%rsp)`, DIL the tag, R10 the segment. Directives 4568 to 4575 store `aa` at
`32(%rsp)` (`movl %r12d, %eax; movq %rax, 32(%rsp)`), `ab` at `24(%rsp)`, `ac`'s low `u32` at
`96(%rsp)` (`movl 48(%rsp), %eax; movq %rax, 96(%rsp)`), then test the tag (`testb %dil, %dil`):
`XOR` (`0`) jumps to `reads`' entry `.LBB520_1451` (8895), `MUL` falls to the back-solve (4576).

Region 0 is the frame below the loop's RSP `R` (the return slot, then 2800 bytes; its `8` is `R`),
as `cells`' (`CellsKit.rs`). Ghost `34` is `ac`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `.LBB520_821`, `back`'s entry: R12 `aa`, RBP `ab`, DIL the tag, R10 the segment, `ac` at
`48(%rsp)`. -/
def entry : Cut2 :=
  CellsKit.mkCut Cells.dirtyRs 4567 [(.rsp, .ptr 0 8), (.r12, .var 12), (.rbp, .var 7),
    (.rdi, .var 5), (.r10, .var 10)] [⟨0, 56, 8, .var 34⟩]

/-- The one jump before the tag's branch: `je .LBB520_1451` (4575). -/
def jt : List (Nat × Nat) := [(4575, 8895)]

/-- The stores of `XOR`'s path: `ab`, `aa` (`24`, `32`), `ac` (`96`), region 0's `32..48` and
`104..112`. -/
def limX : List (Nat × Nat × Nat) := [(0, 32, 48), (0, 104, 112)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
