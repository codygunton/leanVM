module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public meta import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind

/-!
# `GPow::find`'s blocks, run symbolically

`GPow::find(self, x, bound)`, ingested as `ProverX64V3Clmul.Execute.GPowFind`. Its blocks, by the
paths `find_spec` follows:

- `b0`: five pushes, 32 bytes of locals, the coarse index's slot count `n` (`96(%rdi)`), its tag
  bytes (`112`, `120`) and `log2 n` (`tzcnt`); on to `b7` when `n ≥ 1` (always: `n = 2^e`).
- `b7`: the slots (`88`), `d = 0`, `y = x`; to the loop's head `b10`.
- `b10`: the mix of `y` and the home slot `i`, the bounds check (`b18` panics).
- `b11`: the tag test; clear, to `b9`; set, through `b12` (an alignment) to the probe `b13`.
- `b13`: slot `i`'s key, empty to `b9`; `b14`: the key `y`, to `b16`; `b15`: the next slot.
- `b16`: the exponent `k`, `d + k` in RDX, the flag `1` in AL; on to `b17`.
- `b9`: `d + 1`, `y / g`; at `d + 1 = 64` to `b5`, else to `b10`.
- `b5`: `log2_ceil_usize(bound)`, `bounded_dlog(rsp, x, nbits)`; `b6`: its tag and low word.
- `b17`: the flag and `rdx < bound`, the pops, `ret`.

The states name region 0 the 88 bytes from 80 below the entry's RSP (the return slot of the
call, `bounded_dlog`'s 32 bytes, the five pushes, the return address); the entry's region 1 the
`GPow`; a tag's or a slot's state region 0 that byte or slot alone (an alias of its address).
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.GPowFind

@[expose] public section

/-- At entry: the frame and the `GPow`. -/
def entryS : SState := init [88, 648] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]
/-- At `b7`: the `GPow`. -/
def gpS : SState := init [648] [(.rdi, .ptr 0 0)]
/-- In the loops: the frame, RSP below the locals. -/
def stkS : SState := init [88] [(.rsp, .ptr 0 8)]
/-- The tag byte at `r10 + rdi`. -/
def tagS : SState := init [1] [] [] [] [(.bin .add .W64 (.reg .r10) (.reg .rdi), 0, 0)]
/-- The slot at `r14 + 16 rdi`: its key's word and its exponent's `u32`. -/
def slotS : SState :=
  init [12] [] [] [] [(.bin .add .W64 (.reg .r14) (.bin .shl .W64 (.reg .rdi) (.lit 4)), 0, 0)]

/-- The mix of `y` (R15) by RCX. -/
def mixS : Sym := .bin .shr .W64 (.bin .mul .W64 (.reg .r15) (.reg .rcx)) (.lit 32)
/-- The home slot: the mix masked by R11 in 32 bits. -/
def idxS : Sym := .bin .and .W32 (.un .trunc .W32 mixS) (.reg .r11)
/-- The tag test. -/
def tagC : SBool :=
  .cmp .bit .W32 (.un (.zext .W8) .W32 (.load 0 0 1))
    (.bin .and .W32 (.bin .shr .W64 (.reg .r12) (.reg .r9)) (.lit 7))
/-- `y / g` by the machine. -/
def divS : Sym :=
  .ite (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.reg .r15)) (.lit 1)) (.lit 0)).not
    (.bin .xor .W64 (.bin .shr .W64 (.reg .r15) (.lit 1)) (.reg .r8))
    (.bin .shr .W64 (.reg .r15) (.lit 1))
/-- `log2_ceil_usize(bound)` by the machine. -/
def nbitsS : Sym :=
  .ite (SBool.cmp .ult .W64 (.reg .rbx) (.lit 2)).not
    (.bin .sub .W32 (.lit 64) (.un .clz .W64 (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551615))))
    (.lit 0)
/-- The result's flag: `rdx < bound` and AL. -/
def flagS : Sym :=
  .un (.zext .W8) .W32
    (.bin .merge .W8
      (.bin .merge .W8 (.reg .rcx) (.ite (.cmp .ult .W64 (.reg .rdx) (.reg .rbx)) (.lit 1) (.lit 0)))
      (.bin .and .W8
        (.bin .merge .W8 (.reg .rcx) (.ite (.cmp .ult .W64 (.reg .rdx) (.reg .rbx)) (.lit 1) (.lit 0)))
        (.reg .rax)))

/-- The registers the loop blocks keep, but those each names; RSP is the frame's `ptr 0 8`. -/
def loopRegs : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- `bounded_dlog`'s label. -/
def dlogLabel : Label := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog"
/-- `core::panicking::panic_bounds_check`. -/
def panicLabel : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

end

set_option Elab.async false

sym_part pE := exec b0 entryS
sym_part p7 := exec b7 gpS
sym_part p10 := exec b10 stkS
sym_part p11 := exec b11 tagS
sym_part p12 := exec b12 stkS
sym_part p13 := exec b13 slotS
sym_part p14 := exec b14 stkS
sym_part p15 := exec b15 stkS
sym_part p16 := exec b16 slotS
sym_part p9 := exec b9 stkS
sym_part p5 := exec b5 stkS
sym_part p6 := exec b6 stkS
sym_part p17 := exec b17 stkS
sym_part p18 := exec b18 stkS
sym_part p19 := exec b19 stkS

public section

theorem pE_exit : pE.exit = .cond (.not (.cmp .ult .W64 (.load 1 96 8) (.lit 1))) label_1 := by
  decide +kernel
theorem pE_mem : pE.out.mem = [⟨0, 40, 8, .reg .rbx⟩, ⟨0, 48, 8, .reg .r12⟩, ⟨0, 56, 8, .reg .r14⟩,
    ⟨0, 64, 8, .reg .r15⟩, ⟨0, 72, 8, .reg .rbp⟩] := by decide +kernel
theorem pE_regs : pE.out.reg .rsp = some (.ptr 0 8) ∧ pE.out.reg .rbx = some (.reg .rdx) ∧
    pE.out.reg .rcx = some (.lit 11400714819323198485) ∧
    pE.out.reg .r8 = some (.lit 9223372036854775821) ∧
    pE.out.reg .r9 = some (.bin .and .W32 (.un .ctz .W64 (.load 1 96 8)) (.lit 63)) ∧
    pE.out.reg .rax = some (.load 1 120 8) ∧ pE.out.reg .r10 = some (.load 1 112 8) ∧
    pE.out.reg .r11 = some (.bin .sub .W64 (.load 1 96 8) (.lit 1)) ∧
    pE.out.reg .rsi = some (.reg .rsi) ∧ pE.out.reg .rdi = some (.ptr 1 0) ∧
    pE.out.reg .r13 = some (.reg .r13) := by decide +kernel

theorem p7_exit : p7.exit = .jump label_2 := by decide +kernel
theorem p7_regs : p7.out.reg .r14 = some (.load 0 88 8) ∧ p7.out.reg .rdx = some (.lit 0) ∧
    p7.out.reg .r15 = some (.reg .rsi) ∧
    ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .rsp, .r8, .r9, .r10, .r11, .r13], p7.out.reg r = some (.reg r) := by
  decide +kernel
theorem p7_mem : p7.out.mem = [] := by decide +kernel

theorem p10_exit : p10.exit = .cond (.not (.cmp .ult .W64 idxS (.reg .rax))) label_11 := by
  decide +kernel
theorem p10_regs : p10.out.reg .rdi = some idxS ∧ p10.out.reg .r12 = some mixS ∧
    ∀ r ∈ loopRegs.removeAll [.rdi, .r12], p10.out.reg r = some (.reg r) := by decide +kernel
theorem p10_mem : p10.out.mem = [] := by decide +kernel
theorem p10_rsp : p10.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem p11_exit : p11.exit = .cond (.not tagC) label_14 := by decide +kernel
theorem p11_regs : ∀ r ∈ loopRegs.removeAll [.rbp, .r12], p11.out.reg r = some (.reg r) := by
  decide +kernel
theorem p11_mem : p11.out.mem = [] := by decide +kernel
theorem p11_rsp : p11.out.reg .rsp = some (.reg .rsp) := by decide +kernel

theorem p12_exit : p12.exit = .fall := by decide +kernel
theorem p12_regs : ∀ r ∈ loopRegs, p12.out.reg r = some (.reg r) := by decide +kernel
theorem p12_mem : p12.out.mem = [] := by decide +kernel
theorem p12_rsp : p12.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem p13_exit : p13.exit =
    .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 0 8) (.load 0 0 8)) (.lit 0)) label_14 := by
  decide +kernel
theorem p13_regs : p13.out.reg .r12 = some (.load 0 0 8) ∧
    ∀ r ∈ loopRegs.removeAll [.r12], p13.out.reg r = some (.reg r) := by decide +kernel
theorem p13_mem : p13.out.mem = [] := by decide +kernel
theorem p13_rsp : p13.out.reg .rsp = some (.reg .rsp) := by decide +kernel

theorem p14_exit : p14.exit = .cond (.cmp .eq .W64 (.reg .r12) (.reg .r15)) label_13 := by
  decide +kernel
theorem p14_regs : ∀ r ∈ loopRegs, p14.out.reg r = some (.reg r) := by decide +kernel
theorem p14_mem : p14.out.mem = [] := by decide +kernel
theorem p14_rsp : p14.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem p15_exit : p15.exit = .jump label_4 := by decide +kernel
theorem p15_regs : p15.out.reg .rdi = some (.bin .and .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .r11)) ∧
    ∀ r ∈ loopRegs.removeAll [.rdi], p15.out.reg r = some (.reg r) := by decide +kernel
theorem p15_mem : p15.out.mem = [] := by decide +kernel
theorem p15_rsp : p15.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem p16_exit : p16.exit = .fall := by decide +kernel
theorem p16_regs : p16.out.reg .rax = some (.bin .merge .W8 (.load 0 8 4) (.lit 1)) ∧
    p16.out.reg .rdx = some (.bin .add .W64 (.load 0 8 4) (.reg .rdx)) ∧
    ∀ r ∈ [Reg64.rbx, .rsp, .r13], p16.out.reg r = some (.reg r) := by decide +kernel
theorem p16_mem : p16.out.mem = [] := by decide +kernel

theorem p9_exit : p9.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.lit 64)) label_15 := by
  decide +kernel
theorem p9_regs : p9.out.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧ p9.out.reg .r15 = some divS ∧
    p9.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14], p9.out.reg r = some (.reg r) := by
  decide +kernel
theorem p9_mem : p9.out.mem = [] := by decide +kernel

theorem p5_exit : p5.exit = .call dlogLabel := by decide +kernel
theorem p5_mem : p5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p5_regs : p5.out.reg .rdx = some nbitsS ∧ p5.out.reg .rdi = some (.ptr 0 8) ∧
    p5.out.reg .rsi = some (.reg .rsi) ∧ p5.out.reg .rsp = some (.ptr 0 0) ∧
    p5.out.reg .rbx = some (.reg .rbx) ∧ p5.out.reg .r13 = some (.reg .r13) := by decide +kernel

theorem p6_exit : p6.exit = .jump label_16 := by decide +kernel
theorem p6_regs : p6.out.reg .rax = some (.un (.zext .W8) .W32 (.load 0 8 1)) ∧
    p6.out.reg .rdx = some (.load 0 24 8) ∧ p6.out.reg .rbx = some (.reg .rbx) ∧
    p6.out.reg .rsp = some (.ptr 0 8) ∧ p6.out.reg .r13 = some (.reg .r13) := by decide +kernel
theorem p6_mem : p6.out.mem = [] := by decide +kernel

theorem p17_exit : p17.exit = .ret (.load 0 80 8) := by decide +kernel
theorem p17_regs : p17.out.reg .rax = some flagS ∧ p17.out.reg .rsp = some (.ptr 0 88) ∧
    p17.out.reg .rdx = some (.reg .rdx) ∧
    p17.out.reg .rbx = some (.load 0 40 8) ∧ p17.out.reg .r12 = some (.load 0 48 8) ∧
    p17.out.reg .r14 = some (.load 0 56 8) ∧ p17.out.reg .r15 = some (.load 0 64 8) ∧
    p17.out.reg .rbp = some (.load 0 72 8) ∧ p17.out.reg .r13 = some (.reg .r13) := by
  decide +kernel
theorem p17_mem : p17.out.mem = [] := by decide +kernel

theorem p18_exit : p18.exit = .call panicLabel := by decide +kernel
theorem p19_exit : p19.exit = .call panicLabel := by decide +kernel

/-! The executor refuses a store to the regions `ro`, which the run only reads. -/

theorem pE_ro : exec b0 { entryS with roRegions := [1] } = some ({ pE.out with roRegions := [1] }, pE.exit) ∧ pE.out.roRegions = [] := by
  decide +kernel
theorem p7_ro : exec b7 { gpS with roRegions := [0] } = some ({ p7.out with roRegions := [0] }, p7.exit) ∧ p7.out.roRegions = [] := by
  decide +kernel
theorem p10_ro : exec b10 { stkS with roRegions := [] } = some ({ p10.out with roRegions := [] }, p10.exit) ∧ p10.out.roRegions = [] := by
  decide +kernel
theorem p11_ro : exec b11 { tagS with roRegions := [0] } = some ({ p11.out with roRegions := [0] }, p11.exit) ∧ p11.out.roRegions = [] := by
  decide +kernel
theorem p12_ro : exec b12 { stkS with roRegions := [] } = some ({ p12.out with roRegions := [] }, p12.exit) ∧ p12.out.roRegions = [] := by
  decide +kernel
theorem p13_ro : exec b13 { slotS with roRegions := [0] } = some ({ p13.out with roRegions := [0] }, p13.exit) ∧ p13.out.roRegions = [] := by
  decide +kernel
theorem p14_ro : exec b14 { stkS with roRegions := [] } = some ({ p14.out with roRegions := [] }, p14.exit) ∧ p14.out.roRegions = [] := by
  decide +kernel
theorem p15_ro : exec b15 { stkS with roRegions := [] } = some ({ p15.out with roRegions := [] }, p15.exit) ∧ p15.out.roRegions = [] := by
  decide +kernel
theorem p16_ro : exec b16 { slotS with roRegions := [0] } = some ({ p16.out with roRegions := [0] }, p16.exit) ∧ p16.out.roRegions = [] := by
  decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b7Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b10Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b13Offset := by decide +kernel
theorem label_11_eq : label_11Offset = b18Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b16Offset := by decide +kernel
theorem label_14_eq : label_14Offset = b9Offset := by decide +kernel
theorem label_15_eq : label_15Offset = b5Offset := by decide +kernel
theorem label_16_eq : label_16Offset = b17Offset := by decide +kernel

end

end ProverX64V3Clmul.Hints.FindProof
