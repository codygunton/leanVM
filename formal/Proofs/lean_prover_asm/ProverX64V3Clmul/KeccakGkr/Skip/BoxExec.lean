module

public import ProverX64V3Clmul.KeccakGkr.Skip.InitExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.InitExec

/-!
# An empty slot's box and totals, run by the symbolic executor (x86-64)

After the three weight vectors (`b7` to `b34`), Closure1 builds the `SkipBlock` in its frame and
moves it to the heap (`b35` to `b42`): the third vector's header at `536` past RSP, the three
headers at `33760`, the rest of the block (`30016` bytes from `3744`) zeroed by `memset` (`b35`);
`posix_memalign(536(%rsp), 32, 30112)` (`b36`), whose failure or null block stops (`b37`, `b38`,
to `handle_alloc_error`, `b160`); `memcpy` of the block into it (`b39`); `calloc(3640, 1)` for the
totals (`b40`), whose null result stops (`b41`, to `handle_error`, `b170`); the slot's four words
and the claim's test (`b42`).

Region 0 is the frame, `8` below RSP (as in `EntryExec`). `b35`'s aligned store at `33760` past RSP
is at region offset `33768`, which `alignFactAt` says is a multiple of `32`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- At `b35`: the frame, its offset `33768` a multiple of `32`, and `memset`'s GOT slot. -/
def i35S : SState :=
  (callS "memset").withBound (alignFactAt 0 33768 32).1
    (alignFactAt 0 33768 32).2

/-- At `b38`: the frame, read-only. -/
def i38S : SState := initRo [0] [33896] [(.rsp, .ptr 0 8)]

/-- At `b42`: the frame, read-only, and the slot's `32` bytes at R12. -/
def i42S : SState := initRo [0] [33896, 32] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

end

set_option Elab.async false

sym_part i35 := exec b35 i35S
sym_part i36 := exec b36 (callS "posix_memalign")
sym_part i37 := exec b37 noS
sym_part i38 := exec b38 i38S
sym_part i39 := exec b39 (callS "memcpy")
sym_part i40 := exec b40 (callS "calloc")
sym_part i41 := exec b41 noS
sym_part i42 := exec b42 i42S
sym_part p160 := exec b160 fS
sym_part p170 := exec b170 fS

@[expose] public section

/-- `b35`'s stores to the box's three headers: the two in the frame at `544`, then the third. -/
def hdrV (t : Nat) : Sym :=
  [Sym.load 0 544 8, .load 0 552 8, .load 0 560 8, .load 0 568 8, .load 0 576 8, .load 0 584 8,
    .lit 1600, .reg .rax, .lit 1600].getD t (.lit 0)

theorem i35_out : i35.exit = .call "memset" ∧
    (∀ w ∈ i35.out.mem, w.r = 0 ∧ (w.off = 0 ∧ w.n = 8 ∨ 592 ≤ w.off ∧ w.off + w.n ≤ 608 ∨
      33768 ≤ w.off ∧ w.off + w.n ≤ 33840)) ∧
    (∀ t < 9, ∀ i < 8, findWrite 0 (33768 + 8 * t + i) i35.out.mem = some (hdrV t, i)) ∧
    (∀ i < 8, findWrite 0 (600 + i) i35.out.mem = some (.reg .rax, i)) ∧
    i35.out.reg .rdi = some (.ptr 0 3752) ∧ i35.out.reg .rdx = some (.lit 30016) ∧
    i35.out.reg .rsi = some (.lit 0) ∧ i35.out.reg .rsp = some (.ptr 0 0) ∧
    KeepsBut i35.out [.rdi, .rdx, .rsi, .rsp] := by decide +kernel
theorem i36_out : i36.exit = .call "posix_memalign" ∧
    i36.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 544, 8, .lit 0⟩] ∧
    i36.out.reg .rdi = some (.ptr 0 544) ∧ i36.out.reg .rsi = some (.lit 32) ∧
    i36.out.reg .rdx = some (.lit 30112) ∧ i36.out.reg .rsp = some (.ptr 0 0) ∧
    KeepsBut i36.out [.rdi, .rsi, .rdx, .rsp] := by decide +kernel
theorem i37_out : i37.exit = .cond (.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax))
      (.lit 0))) ".LSkipClmulSkipBlockClosure1_37" ∧ i37.out.mem = [] ∧ KeepsBut i37.out [] := by
  decide +kernel
theorem i38_out : i38.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 544 8) (.load 0 544 8))
      (.lit 0)) ".LSkipClmulSkipBlockClosure1_37" ∧ i38.out.mem = [] ∧
    i38.out.reg .r15 = some (.load 0 544 8) ∧ i38.out.reg .rsp = some (.ptr 0 8) ∧
    KeepsBut i38.out [.r15, .rsp] := by decide +kernel
theorem i39_out : i39.exit = .call "memcpy" ∧ i39.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    i39.out.reg .rdi = some (.reg .r15) ∧ i39.out.reg .rsi = some (.ptr 0 3752) ∧
    i39.out.reg .rdx = some (.lit 30112) ∧ i39.out.reg .rsp = some (.ptr 0 0) ∧
    KeepsBut i39.out [.rdi, .rsi, .rdx, .rsp] := by decide +kernel
theorem i40_out : i40.exit = .call "calloc" ∧ i40.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    i40.out.reg .rdi = some (.lit 3640) ∧ i40.out.reg .rsi = some (.lit 1) ∧
    i40.out.reg .rsp = some (.ptr 0 0) ∧ KeepsBut i40.out [.rdi, .rsi, .rsp] := by decide +kernel
theorem i41_out : i41.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))
    ".LSkipClmulSkipBlockClosure1_40" ∧ i41.out.mem = [] ∧ KeepsBut i41.out [] := by decide +kernel
theorem i42_out : i42.exit = .cond (.not (.cmp .ult .W64 (.reg .r14) (.load 0 256 8)))
      ".LSkipClmulSkipBlockClosure1_157" ∧
    i42.out.mem = [⟨1, 24, 8, .lit 65⟩, ⟨1, 16, 8, .reg .rax⟩, ⟨1, 8, 8, .lit 65⟩,
      ⟨1, 0, 8, .reg .r15⟩] ∧
    i42.out.reg .rdi = some (.reg .r14) ∧ i42.out.reg .rsp = some (.ptr 0 8) ∧
    i42.out.reg .r12 = some (.ptr 1 0) ∧ KeepsBut i42.out [.rdi, .rsp, .r12] := by decide +kernel
/-- `b42`'s stores into the slot: the box, `65`, the totals' buffer, `65`. -/
theorem i42_slot : ∀ t < 4, ∀ i < 8, findWrite 1 (8 * t + i) i42.out.mem =
    some ([Sym.reg .r15, .lit 65, .reg .rax, .lit 65].getD t (.lit 0), i) := by decide +kernel
theorem p160_out : p160.exit = .call "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error" ∧
    p160.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p170_out : p170.exit = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" ∧
    p170.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
/-- `handle_error` with the layout's alignment in RDI. -/
theorem p170_rdi : p170.out.reg .rdi = some (.lit 8) := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Skip
