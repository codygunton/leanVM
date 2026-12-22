module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
public meta import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `GPow::log_miss`'s blocks, run symbolically

`GPow::log_miss(self, x, bound)`, ingested as `ProverX64V3Clmul.Execute.GPowLogMiss`. Its blocks:

- `b0`: five pushes (the last, RAX, the alignment), `self` in RBX, the call of `GPow::find`.
- `b1`: `find`'s flag; `None` to `b11` (`EAX = 0`, on to the return `b15`).
- `b2`: `k` in R15, `k / 64` in R14, the strides' count; not covered to `b16`, which calls
  `GPow::extend(self, k)`; `b17` reloads the count, on to `b4` (else `b18` panics).
- `b3`: the bounds check of `k / 64` (`b18` panics), on to `b4`.
- `b4`: `GPow::pow(k)`, the product of `strides[k / 64]` and `first[k % 64]` (`powV`), its mix and
  home slot in `index` (`idxL`), the bounds check (`b19` panics).
- `b5`: the tag test; clear, to the insertion `b12`. `b6`: `n = 0` panics (`b20`). `b7`: the slots.
- `b8`: the probe's slot, empty to `b12`; `b9`: the key `g^k`, to `b14`; `b10`: the next slot.
- `b12`: `Index::insert(&self.index, g^k, k)`; `b13` restores EDX. `b14`: `EAX = 1`.
- `b15`: the pops, `ret`.

The frame is the 56 bytes from 48 below the entry's RSP: the return slot of the calls, the five
pushes, the return address. `b4` reads the header's 136 bytes (region 0), `strides[k / 64]`
(region 1), `first[k % 64]` (region 2, inside the `GPow` at `136`) and the product's lookup
(region 3).
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.GPowLogMiss

@[expose] public section

/-- The product's lookup, `.LCPI551_0`. -/
def lookupL : Label := ".LCPI551_0"
/-- `GPow::find`, `GPow::extend`, `Index::insert`. -/
def findL : Label := "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB4_4GPow4find"
def extendL : Label := "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB4_4GPow6extend"
def insertL : Label := "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB2_5Index6insert"
/-- `panic_bounds_check`, which `b18` to `b20` call. -/
def panicL : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"
def entryS : SState := init [56, 648] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
def regS : SState := init []
def gpS : SState := init [136] [] [] [] [(.reg .rbx, 0, 0)]
def stkS : SState := init [56] [(.rsp, .ptr 0 8)]
def strA : Sym := .bin .add .W64 (.load 0 8 8) (.bin .mul .W64 (.reg .r14) (.lit 8))
def firstX : Sym :=
  .bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.bin .and .W32 (.reg .r15) (.lit 63)) (.lit 8))
def powS : SState :=
  init [136, 8, 8, 16] [] [(lookupL, 3)] [alignFact 3 16] [(.reg .rbx, 0, 0), (strA, 1, 0), (firstX, 2, -136)]
def tagA : Sym := .bin .add .W64 (.load 0 56 8) (.reg .rdi)
def tagS : SState := init [136, 1] [] [] [] [(.reg .rbx, 0, 0), (tagA, 1, 0)]
def slotS : SState :=
  init [12] [] [] [] [(.bin .add .W64 (.reg .rax) (.bin .shl .W64 (.reg .rdi) (.lit 4)), 0, 0)]
/-- The product of `a` and `b` with the lookup in the lanes `ls`. -/
def mulL (ls : List Sym) (a b : Sym) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .clmul .W64 a b) (.bin .clmul .W64 (.bin .clmulhi .W64 a b) (.lit 27)))
    (shufLaneSym ls [Field.Inv.maskT (Field.Inv.idxT a b), Field.Inv.maskT (Field.Inv.idxT a b)] 0)
/-- `GPow::pow(k)`: `strides[k / 64] · first[k % 64]`. -/
def powV : Sym := mulL [.load 3 0 8, .load 3 8 8] (.load 1 0 8) (.load 2 0 8)
/-- The mix of `g^k`. -/
def mixL : Sym := .bin .shr .W64 (.bin .mul .W64 (.lit 11400714819323198485) powV) (.lit 32)
/-- `n - 1`, the index's mask. -/
def maskL : Sym := .bin .add .W64 (.load 0 40 8) (.lit 18446744073709551615)
/-- The home slot of `g^k`. -/
def idxL : Sym := .bin .and .W32 (.un .trunc .W32 maskL) mixL
/-- The registers. -/
def regs16 : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
/-- At the calls of `b12` and `b16`: the frame and the `GPow`'s header at RBX. -/
def call12S : SState := init [56, 136] [(.rsp, .ptr 0 8)] [] [] [(.reg .rbx, 1, 0)]

end

set_option Elab.async false

sym_part pE := exec b0 entryS
sym_part p1 := exec b1 regS
sym_part p2 := exec b2 gpS
sym_part p3 := exec b3 regS
sym_part p4 := exec b4 powS
sym_part p5 := exec b5 tagS
sym_part p6 := exec b6 regS
sym_part p7 := exec b7 gpS
sym_part p8 := exec b8 slotS
sym_part p9 := exec b9 regS
sym_part p10 := exec b10 regS
sym_part p11 := exec b11 regS
sym_part p12 := exec b12 call12S
sym_part p13 := exec b13 regS
sym_part p14 := exec b14 regS
sym_part p15 := exec b15 stkS
sym_part p16 := exec b16 call12S
sym_part p17 := exec b17 gpS
sym_part p18 := exec b18 stkS
sym_part p19 := exec b19 stkS
sym_part p20 := exec b20 stkS

public section

theorem pE_exit : pE.exit = .call findL := by decide +kernel
theorem pE_mem : pE.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩,
    ⟨0, 24, 8, .reg .r14⟩, ⟨0, 32, 8, .reg .r15⟩, ⟨0, 40, 8, .reg .rbp⟩] := by decide +kernel
theorem pE_regs : pE.out.reg .rbx = some (.ptr 1 0) ∧ pE.out.reg .rdi = some (.ptr 1 0) ∧
    pE.out.reg .rsp = some (.ptr 0 0) ∧
    ∀ r ∈ regs16.removeAll [.rbx, .rdi, .rsp], pE.out.reg r = some (.reg r) := by decide +kernel

theorem p1_exit : p1.exit = .cond (.not (.cmp .eq .W32 (.reg .rax) (.lit 1))) label_1 := by
  decide +kernel
theorem p1_regs : ∀ r ∈ regs16, p1.out.reg r = some (.reg r) := by decide +kernel
theorem p1_mem : p1.out.mem = [] := by decide +kernel

/-- `k / 64`, from EDX. -/
@[expose] def kHi : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 6)

theorem p2_exit : p2.exit = .cond (.not (.cmp .ult .W64 kHi (.load 0 16 8))) label_4 := by
  decide +kernel
theorem p2_regs : p2.out.reg .rsi = some (.load 0 16 8) ∧ p2.out.reg .r14 = some kHi ∧
    p2.out.reg .r15 = some (.un .trunc .W32 (.reg .rdx)) ∧
    ∀ r ∈ regs16.removeAll [.rsi, .r14, .r15], p2.out.reg r = some (.reg r) := by decide +kernel
theorem p2_mem : p2.out.mem = [] := by decide +kernel

theorem p3_exit : p3.exit = .cond (.not (.cmp .ult .W64 (.reg .r14) (.reg .rsi))) label_17 := by
  decide +kernel
theorem p3_regs : ∀ r ∈ regs16, p3.out.reg r = some (.reg r) := by decide +kernel
theorem p3_mem : p3.out.mem = [] := by decide +kernel

theorem p4_exit : p4.exit = .cond (.not (.cmp .ult .W64 idxL (.load 0 64 8))) label_15 := by
  decide +kernel
theorem p4_regs : p4.out.reg .rsi = some powV ∧ p4.out.reg .rdi = some idxL ∧
    p4.out.reg .rcx = some maskL ∧ p4.out.reg .r8 = some (.load 0 40 8) ∧
    p4.out.reg .r9 = some mixL ∧ p4.out.reg .rax = some (.load 0 64 8) ∧
    ∀ r ∈ [Reg64.rbx, .rdx, .rsp, .rbp, .r12, .r13, .r14], p4.out.reg r = some (.reg r) := by
  decide +kernel
theorem p4_mem : p4.out.mem = [] := by decide +kernel

/-- The tag test of `b5`. -/
@[expose] def tagL : SBool :=
  .cmp .bit .W32 (.un (.zext .W8) .W32 (.load 1 0 1))
    (.bin .and .W32 (.bin .shr .W64 (.reg .r9) (.un .ctz .W64 (.reg .r8))) (.lit 7))

theorem p5_exit : p5.exit = .cond (.not tagL) label_13 := by decide +kernel
theorem p5_regs : ∀ r ∈ regs16.removeAll [.rax, .r9, .r10], p5.out.reg r = some (.reg r) := by
  decide +kernel
theorem p5_mem : p5.out.mem = [] := by decide +kernel

theorem p6_exit : p6.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0))
    label_16 := by decide +kernel
theorem p6_regs : ∀ r ∈ regs16, p6.out.reg r = some (.reg r) := by decide +kernel
theorem p6_mem : p6.out.mem = [] := by decide +kernel

theorem p7_exit : p7.exit = .fall := by decide +kernel
theorem p7_regs : p7.out.reg .rax = some (.load 0 32 8) ∧
    ∀ r ∈ regs16.removeAll [.rax], p7.out.reg r = some (.reg r) := by decide +kernel
theorem p7_mem : p7.out.mem = [] := by decide +kernel

theorem p8_exit : p8.exit =
    .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 0 8) (.load 0 0 8)) (.lit 0)) label_13 := by
  decide +kernel
theorem p8_regs : p8.out.reg .r8 = some (.load 0 0 8) ∧
    ∀ r ∈ regs16.removeAll [.r8], p8.out.reg r = some (.reg r) := by decide +kernel
theorem p8_mem : p8.out.mem = [] := by decide +kernel

theorem p9_exit : p9.exit = .cond (.cmp .eq .W64 (.reg .r8) (.reg .rsi)) label_14 := by
  decide +kernel
theorem p9_regs : ∀ r ∈ regs16, p9.out.reg r = some (.reg r) := by decide +kernel
theorem p9_mem : p9.out.mem = [] := by decide +kernel

theorem p10_exit : p10.exit = .jump label_10 := by decide +kernel
theorem p10_regs :
    p10.out.reg .rdi = some (.bin .and .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .rcx)) ∧
    ∀ r ∈ regs16.removeAll [.rdi], p10.out.reg r = some (.reg r) := by decide +kernel
theorem p10_mem : p10.out.mem = [] := by decide +kernel

theorem p11_exit : p11.exit = .jump label_2 := by decide +kernel
theorem p11_regs : p11.out.reg .rax = some (.lit 0) ∧
    ∀ r ∈ regs16.removeAll [.rax], p11.out.reg r = some (.reg r) := by decide +kernel
theorem p11_mem : p11.out.mem = [] := by decide +kernel

theorem p12_exit : p12.exit = .call insertL := by decide +kernel
theorem p12_mem : p12.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p12_regs : p12.out.reg .rbx = some (.un .trunc .W32 (.reg .rdx)) ∧
    p12.out.reg .rdi = some (.bin .add .W64 (.lit 24) (.reg .rbx)) ∧
    p12.out.reg .rsp = some (.ptr 0 0) ∧
    ∀ r ∈ regs16.removeAll [.rbx, .rdi, .rsp], p12.out.reg r = some (.reg r) := by decide +kernel

theorem p13_exit : p13.exit = .fall := by decide +kernel
theorem p13_regs : p13.out.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧
    ∀ r ∈ regs16.removeAll [.rdx], p13.out.reg r = some (.reg r) := by decide +kernel
theorem p13_mem : p13.out.mem = [] := by decide +kernel

theorem p14_exit : p14.exit = .fall := by decide +kernel
theorem p14_regs : p14.out.reg .rax = some (.lit 1) ∧
    ∀ r ∈ regs16.removeAll [.rax], p14.out.reg r = some (.reg r) := by decide +kernel
theorem p14_mem : p14.out.mem = [] := by decide +kernel

theorem p15_exit : p15.exit = .ret (.load 0 48 8) := by decide +kernel
theorem p15_mem : p15.out.mem = [] := by decide +kernel
theorem p15_regs : p15.out.reg .rsp = some (.ptr 0 56) ∧ p15.out.reg .rbx = some (.load 0 16 8) ∧
    p15.out.reg .r14 = some (.load 0 24 8) ∧ p15.out.reg .r15 = some (.load 0 32 8) ∧
    p15.out.reg .rbp = some (.load 0 40 8) ∧
    ∀ r ∈ [Reg64.rax, .rdx, .r12, .r13], p15.out.reg r = some (.reg r) := by decide +kernel

theorem p16_exit : p16.exit = .call extendL := by decide +kernel
theorem p16_mem : p16.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p16_regs : p16.out.reg .rsi = some (.reg .r15) ∧ p16.out.reg .rdi = some (.reg .rbx) ∧
    p16.out.reg .rsp = some (.ptr 0 0) ∧ p16.out.reg .rbp = some (.un .trunc .W32 (.reg .rdx)) ∧
    ∀ r ∈ regs16.removeAll [.rsi, .rdi, .rsp, .rbp], p16.out.reg r = some (.reg r) := by
  decide +kernel

theorem p17_exit : p17.exit = .cond (.cmp .ult .W64 (.reg .r14) (.load 0 16 8)) label_6 := by
  decide +kernel
theorem p17_regs : p17.out.reg .rdx = some (.un .trunc .W32 (.reg .rbp)) ∧
    p17.out.reg .rsi = some (.load 0 16 8) ∧
    ∀ r ∈ regs16.removeAll [.rdx, .rsi], p17.out.reg r = some (.reg r) := by decide +kernel
theorem p17_mem : p17.out.mem = [] := by decide +kernel

theorem p18_exit : p18.exit = .call panicL := by decide +kernel
theorem p19_exit : p19.exit = .call panicL := by decide +kernel
theorem p20_exit : p20.exit = .call panicL := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b11Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b15Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b16Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b4Offset := by decide +kernel
theorem label_10_eq : label_10Offset = b8Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b12Offset := by decide +kernel
theorem label_14_eq : label_14Offset = b14Offset := by decide +kernel
theorem label_15_eq : label_15Offset = b19Offset := by decide +kernel
theorem label_16_eq : label_16Offset = b20Offset := by decide +kernel
theorem label_17_eq : label_17Offset = b18Offset := by decide +kernel

end

end ProverX64V3Clmul.Hints.LogMissProof
