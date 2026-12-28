module

public import ProverX64V3Clmul.Hints.New
public import ProverX64V3Clmul.Pool.GPowers.Model
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02

/-!
# `TABLE`'s closure: the blocks, run symbolically

`call_once_force`'s closure for `bounded_dlog`'s `TABLE` (`OnceLock::initialize`), ingested as
`ProverX64V3Clmul.Execute.HintsGPowClosure02`. Its frame: six pushes and 1320 bytes of locals;
region 0 of the states is the 1384 bytes from 1376 below the entry's RSP (the calls' return slot,
the locals, the pushes, the return address). From RSP (region 0's `8`): `27` at `0` (16 bytes),
the `GPow` at `24` (strides' header at `24`, `index` at `48`, `coarse` at `104`, `first` at
`160`), its copy at `672`.

- `b0`: the pushes, the slot taken (`*data` read, `0` written; `unwrap_failed` on `0`).
- `b1`: `GPow::new(GPow, 2^17 - 1)`; `b2`: the loop's constants, `k = 0`.
- the loop, `GPow::note(k)`: `b11` (`k / 64` against the strides' length; `extend` `b22`, `b23`),
  `b12`, `b13` (the product `g^k`, its home slot), `b14` (its tag), `b15`, `b16`, the probe
  `b17`–`b19`; found: `b20`, `b21`; not: `insert` (`b9`), `b10`.
- `b3`: `memcpy` of the `GPow`; `b4`: `2047 < len`; `b5`: the giant step's product, `F64::inv`;
  `b6`, `b7`: `memcpy`s back and to `TABLE`; `b8`: the giant step at `TABLE + 648`, the return.
- `b24`–`b30`: the panics (`panic_bounds_check`, `unwrap_failed`).
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Field.Inv (maskT)

@[expose] public section

/-- The inlined product's lookup. -/
def lookupLabel : Label := ".LCPI546_0"

/-- An alias of the GOT slot of `l` to region `r`, its 8 bytes `l`'s address. -/
def withGot (l : Label) (r : Nat) (S : SState) : SState :=
  ({ S with aliases := (.label (l ++ "@GOTPCREL"), r, 0) :: S.aliases }).withKnownBytes r 0 8 (.label l)

/-- At entry: the frame, the data word (region 1), the slot it points to (region 2). -/
def entS : SState :=
  init [1384, 8, 8] [(.rsp, .ptr 0 1376), (.rdi, .ptr 1 0)] [] [] [(.load 1 0 8, 2, 0)]

/-- The frame, RSP at the locals. -/
def frS : SState := init [1384] [(.rsp, .ptr 0 8)]

/-- The frame, its `8` 16-aligned. -/
def frA : SState := init [1384] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 8 16]

/-- The frame and `memcpy`'s GOT slot. -/
def cpyS : SState := withGot "memcpy" 1 (init [1384, 8] [(.rsp, .ptr 0 8)])

/-- The giant step's product: the lookup (region 1), the stride `2047` (region 2). -/
def gsS : SState :=
  init [1384, 16, 8] [(.rsp, .ptr 0 8)] [(lookupLabel, 1)] [alignFact 1 16]
    [(.bin .add .W64 (.load 0 688 8) (.lit 16376), 2, 0)]

/-- The second `memcpy`: R12 `memcpy`. -/
def cp2S : SState := init [1384] [(.rsp, .ptr 0 8), (.r12, .label "memcpy")]

/-- The return: `TABLE`'s `656` bytes at R14. -/
def retS : SState := init [1384, 656] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- The stride `k / 64`'s word: R13 the index, the strides' pointer at RSP `32`. -/
def strA : Sym := .bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .r13) (.lit 8))

/-- `k mod 64`. -/
def kLow : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 63)

/-- The first power `k mod 64`'s word. -/
def fstA : Sym := .bin .add .W64 (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 kLow (.lit 8))) (.lit 160)

/-- The product `g^k`: the frame's first 160 bytes, below the first powers (region 0, read up to
`104`), the lookup (region 1), the stride (region 2), the first power (region 3). -/
def prS : SState :=
  init [160, 16, 8, 8] [(.rsp, .ptr 0 8)] [(lookupLabel, 1)] [alignFactAt 0 8 16, alignFact 1 16]
    [(strA, 2, 0), (fstA, 3, 0)]

/-- The lookup's lanes in `prS` and `gsS`. -/
def lkLanes : List Sym := [.load 1 0 8, .load 1 8 8]

/-- The product `g^k` as `b13` computes it. -/
def xS : Sym := ExtendProof.mulTG lkLanes (.load 2 0 8) (.load 3 0 8) (.load 0 8 8)

/-- The mix of `x`. -/
def mixC : Sym := .bin .shr .W64 (.bin .mul .W64 xS (.reg .rbp)) (.lit 32)

/-- The home slot: the mix masked by `n - 1` (`n` at RSP `64`) in 32 bits. -/
def homeC : Sym :=
  .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.load 0 72 8) (.lit 18446744073709551615))) mixC

/-- The tag byte at the tags' pointer (RSP `80`) plus R13. -/
def tagS : SState :=
  init [1384, 1] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.load 0 88 8) (.reg .r13), 1, 0)]

/-- The tag test. -/
def tagC : SBool :=
  .cmp .bit .W32 (.un (.zext .W8) .W32 (.load 1 0 1))
    (.bin .and .W32 (.bin .shr .W64 (.reg .r8) (.un .ctz .W64 (.reg .rdi))) (.lit 7))

/-- The slot's key at RAX plus `16 r13`. -/
def slotS : SState :=
  init [8] [] [] [] [(.bin .add .W64 (.reg .rax) (.bin .shl .W64 (.reg .r13) (.lit 4)), 0, 0)]

/-- The giant step's product as `b5` computes it. -/
def gpS : Sym := ExtendProof.mulTG lkLanes (.load 2 0 8) (.load 0 1320 8) (.lit 27)

def gpowNewSym : Label := "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB4_4GPow3new"
def invSym : Label := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"
def panicSym : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"
def unwrapSym : Label := "_RNvNtCskADBYZwJmSU_4core6option13unwrap_failed"

/-- The pushed registers, by their offsets in region 0. -/
def saved : List (Nat × Reg64) :=
  [(1368, .rbp), (1360, .r15), (1352, .r14), (1344, .r13), (1336, .r12), (1328, .rbx)]

/-- The callee-saved registers. -/
def kept : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

sym_part q0 := exec b0 entS
sym_part q1 := exec b1 frS
sym_part q2 := exec b2 frA
sym_part q3 := exec b3 cpyS
sym_part q4 := exec b4 frS
sym_part q5 := exec b5 gsS
sym_part q6 := exec b6 cpyS
sym_part q7 := exec b7 cp2S
sym_part q8 := exec b8 retS
sym_part q9 := exec b9 frS
sym_part q10 := exec b10 frS
sym_part q11 := exec b11 frS
sym_part q12 := exec b12 frS
sym_part q13 := exec b13 prS
sym_part q14 := exec b14 tagS
sym_part q15 := exec b15 frS
sym_part q16 := exec b16 frS
sym_part q17 := exec b17 slotS
sym_part q18 := exec b18 frS
sym_part q19 := exec b19 frS
sym_part q20 := exec b20 frS
sym_part q21 := exec b21 frS
sym_part q22 := exec b22 frS
sym_part q23 := exec b23 frS
sym_part q24 := exec b24 frS
sym_part q25 := exec b25 frS
sym_part q26 := exec b26 frS
sym_part q27 := exec b27 frS
sym_part q28 := exec b28 frS
sym_part q30 := exec b30 frS

public section

/-! ### The entry and the table's construction -/

/-! ### The blocks with a lookup or a GOT slot store nothing in it -/

theorem q0_ro : exec b0 { entS with roRegions := [1] } = some ({ q0.out with roRegions := [1] }, q0.exit) ∧
    q0.out.roRegions = [] := by
  decide +kernel
theorem q3_ro : exec b3 { cpyS with roRegions := [1] } = some ({ q3.out with roRegions := [1] }, q3.exit) ∧
    q3.out.roRegions = [] := by
  decide +kernel
theorem q5_ro : exec b5 { gsS with roRegions := [1] } = some ({ q5.out with roRegions := [1] }, q5.exit) ∧
    q5.out.roRegions = [] := by
  decide +kernel
theorem q6_ro : exec b6 { cpyS with roRegions := [1] } = some ({ q6.out with roRegions := [1] }, q6.exit) ∧
    q6.out.roRegions = [] := by
  decide +kernel
theorem q13_ro : exec b13 { prS with roRegions := [1] } = some ({ q13.out with roRegions := [1] }, q13.exit) ∧
    q13.out.roRegions = [] := by
  decide +kernel

theorem q0_exit : q0.exit =
    .cond (.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)) label_29 := by
  decide +kernel
theorem q0_mem : q0.out.mem = [⟨2, 0, 8, .lit 0⟩, ⟨0, 1328, 8, .reg .rbx⟩, ⟨0, 1336, 8, .reg .r12⟩,
    ⟨0, 1344, 8, .reg .r13⟩, ⟨0, 1352, 8, .reg .r14⟩, ⟨0, 1360, 8, .reg .r15⟩,
    ⟨0, 1368, 8, .reg .rbp⟩] := by decide +kernel
theorem q0_saves : ∀ x ∈ saved, ∀ i < 8, findWrite 0 (x.1 + i) q0.out.mem = some (.reg x.2, i) := by
  decide +kernel
theorem q0_slot : ∀ i < 8, findWrite 2 (0 + i) q0.out.mem = some (.lit 0, i) := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg .r14 = some (.load 2 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], q0.out.reg r = some (.reg r) := by decide +kernel

theorem q1_exit : q1.exit = .call gpowNewSym := by decide +kernel
theorem q1_mem : q1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 0) ∧ q1.out.reg .rdi = some (.ptr 0 32) ∧
    q1.out.reg .rsi = some (.lit 131071) ∧ q1.out.reg .rbx = some (.ptr 0 32) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], q1.out.reg r = some (.reg r) := by decide +kernel

theorem q2_exit : q2.exit = .cond (.lit true) label_3 := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 16, 8, .lit 0⟩, ⟨0, 8, 8, .lit 27⟩] := by decide +kernel
theorem q2_w : ∀ i < 8, findWrite 0 (8 + i) q2.out.mem = some (.lit 27, i) := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 8) ∧ q2.out.reg .rdx = some (.lit 0) ∧
    q2.out.reg .rbp = some (.lit 11400714819323198485) ∧ q2.out.reg .r12 = some (.ptr 0 56) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], q2.out.reg r = some (.reg r) := by decide +kernel

/-! ### The loop -/

theorem q11_exit : q11.exit = .cond (.not (.cmp .ult .W64 (.bin .shr .W64 (.reg .rdx) (.lit 6))
    (.load 0 48 8))) label_4 := by decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_regs : q11.out.reg .rsp = some (.ptr 0 8) ∧ q11.out.reg .rax = some (.load 0 48 8) ∧
    q11.out.reg .r13 = some (.bin .shr .W64 (.reg .rdx) (.lit 6)) ∧
    ∀ r ∈ [Reg64.rbx, .rdx, .rbp, .r12, .r14], q11.out.reg r = some (.reg r) := by decide +kernel

theorem q12_exit : q12.exit = .cond (.not (.cmp .ult .W64 (.reg .r13) (.reg .rax))) label_7 := by
  decide +kernel
theorem q12_mem : q12.out.mem = [] := by decide +kernel
theorem q12_regs : ∀ r ∈ allRegs, q12.out.reg r = frS.reg r := by decide +kernel

theorem q22_exit : q22.exit = .call gpowExtendLabel := by decide +kernel
theorem q22_mem : q22.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q22_regs : q22.out.reg .rsp = some (.ptr 0 0) ∧ q22.out.reg .rdi = some (.reg .rbx) ∧
    q22.out.reg .rsi = some (.reg .rdx) ∧ q22.out.reg .r15 = some (.reg .rdx) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], q22.out.reg r = some (.reg r) := by decide +kernel

theorem q23_exit : q23.exit = .cond (.cmp .ult .W64 (.reg .r13) (.load 0 48 8)) label_13 := by
  decide +kernel
theorem q23_mem : q23.out.mem = [] := by decide +kernel
theorem q23_regs : q23.out.reg .rsp = some (.ptr 0 8) ∧ q23.out.reg .rdx = some (.reg .r15) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], q23.out.reg r = some (.reg r) := by decide +kernel

theorem q13_exit : q13.exit = .cond (.not (.cmp .ult .W64 homeC (.load 0 96 8))) label_14 := by
  decide +kernel
theorem q13_mem : q13.out.mem = [] := by decide +kernel
theorem q13_regs : q13.out.reg .rsp = some (.ptr 0 8) ∧ q13.out.reg .rsi = some xS ∧
    q13.out.reg .r8 = some mixC ∧ q13.out.reg .r13 = some homeC ∧
    q13.out.reg .rcx = some (.bin .add .W64 (.load 0 72 8) (.lit 18446744073709551615)) ∧
    q13.out.reg .rdi = some (.load 0 72 8) ∧
    ∀ r ∈ [Reg64.rbx, .rdx, .rbp, .r12, .r14, .r15], q13.out.reg r = some (.reg r) := by
  decide +kernel

theorem q14_exit : q14.exit = .cond (.not tagC) label_23 := by decide +kernel
theorem q14_mem : q14.out.mem = [] := by decide +kernel
theorem q14_regs : q14.out.reg .rsp = some (.ptr 0 8) ∧
    q14.out.reg .r15 = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r12, .r13, .r14], q14.out.reg r = some (.reg r) := by
  decide +kernel

theorem q15_exit : q15.exit =
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0)) label_17 := by
  decide +kernel
theorem q15_mem : q15.out.mem = [] := by decide +kernel
theorem q15_regs : ∀ r ∈ allRegs, q15.out.reg r = frS.reg r := by decide +kernel

theorem q16_exit : q16.exit = .fall := by decide +kernel
theorem q16_mem : q16.out.mem = [] := by decide +kernel
theorem q16_regs : q16.out.reg .rax = some (.load 0 64 8) ∧
    ∀ r ∈ allRegs.erase .rax, q16.out.reg r = frS.reg r := by decide +kernel

theorem q17_exit : q17.exit =
    .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 0 8) (.load 0 0 8)) (.lit 0)) label_23 := by
  decide +kernel
theorem q17_mem : q17.out.mem = [] := by decide +kernel
theorem q17_regs : q17.out.reg .rdi = some (.load 0 0 8) ∧
    ∀ r ∈ allRegs.erase .rdi, q17.out.reg r = some (.reg r) := by decide +kernel

theorem q18_exit : q18.exit = .cond (.cmp .eq .W64 (.reg .rdi) (.reg .rsi)) label_21 := by
  decide +kernel
theorem q18_mem : q18.out.mem = [] := by decide +kernel
theorem q18_regs : ∀ r ∈ allRegs, q18.out.reg r = frS.reg r := by decide +kernel

theorem q19_exit : q19.exit = .jump label_19 := by decide +kernel
theorem q19_mem : q19.out.mem = [] := by decide +kernel
theorem q19_regs : q19.out.reg .r13 =
      some (.bin .and .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.reg .rcx)) ∧
    ∀ r ∈ allRegs.erase .r13, q19.out.reg r = frS.reg r := by decide +kernel

theorem q20_exit : q20.exit = .cond (.not (.cmp .eq .W64 (.reg .r15) (.lit 131072))) label_3 := by
  decide +kernel
theorem q20_mem : q20.out.mem = [] := by decide +kernel
theorem q20_regs : q20.out.reg .rdx = some (.reg .r15) ∧
    ∀ r ∈ allRegs.erase .rdx, q20.out.reg r = frS.reg r := by decide +kernel

theorem q21_exit : q21.exit = .jump label_24 := by decide +kernel
theorem q21_mem : q21.out.mem = [] := by decide +kernel
theorem q21_regs : ∀ r ∈ allRegs, q21.out.reg r = frS.reg r := by decide +kernel

theorem q9_exit : q9.exit = .call indexInsertLabel := by decide +kernel
theorem q9_mem : q9.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q9_regs : q9.out.reg .rsp = some (.ptr 0 0) ∧ q9.out.reg .rdi = some (.reg .r12) ∧
    ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .rbp, .r12, .r13, .r14, .r15], q9.out.reg r = some (.reg r) := by
  decide +kernel

theorem q10_exit : q10.exit = .cond (.cmp .eq .W64 (.reg .r15) (.lit 131072)) label_24 := by
  decide +kernel
theorem q10_mem : q10.out.mem = [] := by decide +kernel
theorem q10_regs : q10.out.reg .rsp = some (.ptr 0 8) ∧ q10.out.reg .rdx = some (.reg .r15) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], q10.out.reg r = some (.reg r) := by
  decide +kernel

/-! ### The end -/

theorem q3_exit : q3.exit = .call "memcpy" := by decide +kernel
theorem q3_mem : q3.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q3_regs : q3.out.reg .rsp = some (.ptr 0 0) ∧ q3.out.reg .rdi = some (.ptr 0 680) ∧
    q3.out.reg .rsi = some (.ptr 0 32) ∧ q3.out.reg .rdx = some (.lit 648) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], q3.out.reg r = some (.reg r) := by decide +kernel

theorem q4_exit : q4.exit = .cond ((SBool.cmp .ult .W64 (.load 0 696 8) (.lit 2047)).or
    (SBool.cmp .eq .W64 (.load 0 696 8) (.lit 2047))) label_25 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], q4.out.reg r = some (.reg r) := by decide +kernel

theorem q5_exit : q5.exit = .call invSym := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧
    q5.out.reg .rdi = some (Pool.GPowers.stepS gpS) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], q5.out.reg r = some (.reg r) := by decide +kernel

theorem q6_exit : q6.exit = .call "memcpy" := by decide +kernel
theorem q6_mem : q6.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q6_regs : q6.out.reg .rsp = some (.ptr 0 0) ∧ q6.out.reg .rdi = some (.ptr 0 32) ∧
    q6.out.reg .rsi = some (.ptr 0 680) ∧ q6.out.reg .rdx = some (.lit 648) ∧
    q6.out.reg .rbx = some (.ptr 0 32) ∧ q6.out.reg .r12 = some (.label "memcpy") ∧
    q6.out.reg .r15 = some (.reg .rax) ∧
    ∀ r ∈ [Reg64.rbp, .r13, .r14], q6.out.reg r = some (.reg r) := by decide +kernel

theorem q7_exit : q7.exit = .call "memcpy" := by decide +kernel
theorem q7_mem : q7.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q7_regs : q7.out.reg .rsp = some (.ptr 0 0) ∧ q7.out.reg .rdi = some (.reg .r14) ∧
    q7.out.reg .rsi = some (.reg .rbx) ∧ q7.out.reg .rdx = some (.lit 648) ∧
    q7.out.reg .r12 = some (.label "memcpy") ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], q7.out.reg r = some (.reg r) := by
  decide +kernel

theorem q8_exit : q8.exit = .ret (.load 0 1376 8) := by decide +kernel
theorem q8_mem : q8.out.mem = [⟨1, 648, 8, .reg .r15⟩] := by decide +kernel
theorem q8_w : ∀ i < 8, findWrite 1 (648 + i) q8.out.mem = some (.reg .r15, i) := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 1384) ∧
    ∀ x ∈ saved, q8.out.reg x.2 = some (.load 0 x.1 8) := by decide +kernel

/-! ### The panics -/

theorem q24_exit : q24.exit = .jump label_8 := by decide +kernel
theorem q25_exit : q25.exit = .call unwrapSym := by decide +kernel
theorem q26_exit : q26.exit = .jump label_8 := by decide +kernel
theorem q27_exit : q27.exit = .fall := by decide +kernel
theorem q28_exit : q28.exit = .call panicSym := by decide +kernel
theorem q30_exit : q30.exit = .call panicSym := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_29_eq : label_29Offset = b25Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b11Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b22Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b24Offset := by decide +kernel
theorem label_8_eq : label_8Offset = b28Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b13Offset := by decide +kernel
theorem label_14_eq : label_14Offset = b26Offset := by decide +kernel
theorem label_17_eq : label_17Offset = b27Offset := by decide +kernel
theorem label_19_eq : label_19Offset = b17Offset := by decide +kernel
theorem label_21_eq : label_21Offset = b20Offset := by decide +kernel
theorem label_23_eq : label_23Offset = b9Offset := by decide +kernel
theorem label_24_eq : label_24Offset = b3Offset := by decide +kernel
theorem label_25_eq : label_25Offset = b30Offset := by decide +kernel
theorem b27_next : b27Offset + b27.length = b28Offset := by decide +kernel

theorem panic_stop : panicSym ∈ ProverAsm.Runtime.stopEntries := by
  simp [ProverAsm.Runtime.stopEntries, panicSym]

end

end ProverX64V3Clmul.Hints.ClosureProof
