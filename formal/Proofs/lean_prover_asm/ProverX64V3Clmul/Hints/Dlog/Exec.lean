module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public meta import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Hints.Find.Exec
public meta import ProverX64V3Clmul.Hints.Find.Exec
public import ProverX64V3Clmul.Hints.Init
public meta import ProverX64V3Clmul.Hints.Init

/-!
# `bounded_dlog`'s blocks, run symbolically

`bounded_dlog(out, x, nbits)`, ingested as `ProverX64V3Clmul.Execute.HintsBoundedDlog`. Its blocks,
by the paths `dlog_spec` follows (the baby table is `TABLE`'s `GPow`, whose `index` at `24` the
loop probes):

- `b0`: five pushes, the `Once` word at `TABLE + 656`; not `0` (not complete) to `b18`.
- `b18`: RDI, RSI, RDX saved in RBX, R15, R14, the call of `OnceLock::initialize`; `b19` restores
  them, on to `b1`.
- `b1`: the giant steps' count `maxGiant nbits` in RDX, the mix's multiplier, the index's slot count
  `n` (`TABLE + 40`), `log2 n`, its tags (`56`, `64`), the giant step (`648`) in XMM0, `n - 1` in
  RBX; on to `b7` when `n ≥ 1` (always). `b2` to `b6` are the loop for `n = 0`, never run.
- `b7`: the slots (`32`), `r10 = 0` (the `None` tag), `27` in XMM1, the reduction's lookup in XMM2,
  `a = 0` in R14; to the loop's head `b10`.
- `b10`: the mix of `y` (RSI) and the home slot `i` (RCX), the bounds check (`b20` panics).
- `b11`: the tag test (`FindProof.tagC`); clear, to `b9`; set, through `b12` to the probe `b13`.
- `b13`: slot `i`'s key, empty to `b9`; `b14`: the key `y`, to `b16`; `b15`: the next slot.
- `b16`: `(a << 17) | j` at `out + 16`, its high word at `out + 24`, `r10 = 1`; on to `b17`.
- `b9`: `a + 1`, `y · giant` (`mulV`); at `a + 1 = maxGiant` to `b17`, else to `b10`.
- `b17`: the tag word `r10` at `out`, `0` at `out + 8`, the pops, `ret`.

The loop's states know the three vector registers as their lanes (`vecS`), so that a block's
result keeps them. The entry's region 0 is the 56 bytes from 48 below the entry's RSP (the return
slot of the call, the five pushes, the return address); `TABLE` is a labelled region.
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Field.Inv (maskT idxT)

@[expose] public section

/-- `bounded_dlog::TABLE`. -/
def tableL : Label := "_RNvNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog5TABLE"
/-- The product's lookup, `.LCPI540_0`. -/
def lookupL : Label := ".LCPI540_0"
/-- `OnceLock::initialize`. -/
def initL : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints4GPowNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EE10initializeNCINvB2_11get_or_initNCNvBW_12bounded_dlog0E0zEB10_"

/-- A vector register's eight lanes, each its atom. -/
def atoms (r : RegMm) : List Sym := (List.range 8).map (.vreg r ·)

/-- `S` with XMM0, XMM1 and XMM2 their lanes. -/
def vecS (S : SState) : SState :=
  ((S.setVReg .mm0 (atoms .mm0)).setVReg .mm1 (atoms .mm1)).setVReg .mm2 (atoms .mm2)

/-- The pushes, before the read of `TABLE`'s `Once` word. -/
def bP : List Directive := b0.take 6
/-- The word's test, after its read. -/
def bT : List Directive := b0.drop 7

/-- At entry: the frame. -/
def entryS : SState := init [56] [(.rsp, .ptr 0 48)]
/-- Around the call: the frame, RSP below the pushes. -/
def stkS : SState := init [56] [(.rsp, .ptr 0 8)]
/-- At `b1`: `TABLE`. -/
def tabS : SState := init [664] [] [(tableL, 0)]
/-- At `b7`: `TABLE` and the lookup (16-aligned), XMM0 its lanes. -/
def setS : SState :=
  (init [664, 16] [] [(tableL, 0), (lookupL, 1)] [alignFact 1 16]).setVReg .mm0 (atoms .mm0)
/-- In the loop. -/
def loopS : SState := vecS (init [])
/-- The tag byte at `r11 + rcx`. -/
def tagS : SState := vecS (init [1] [] [] [] [(.bin .add .W64 (.reg .r11) (.reg .rcx), 0, 0)])
/-- The slot's address. -/
def slotA : Sym := .bin .add .W64 (.reg .r15) (.bin .shl .W64 (.reg .rcx) (.lit 4))
/-- The slot at `r15 + 16 rcx`: its key's word and its exponent's `u32`. -/
def slotS : SState := vecS (init [12] [] [] [] [(slotA, 0, 0)])
/-- At `b16`: the slot and `out`. -/
def foundS : SState := init [12, 32] [(.rdi, .ptr 1 0)] [] [] [(slotA, 0, 0)]
/-- At `b17`: the frame and `out`. -/
def retS : SState := init [56, 32] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

/-- The mix of `y` (RSI) by R8. -/
def mixD : Sym := .bin .shr .W64 (.bin .mul .W64 (.reg .rsi) (.reg .r8)) (.lit 32)
/-- The home slot: the mix masked by RBX in 32 bits. -/
def idxD : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rbx)) mixD
/-- The giant steps' count: `1`, past `17` bits `1 << (nbits + 47)`. -/
def countS : Sym :=
  .ite (SBool.cmp .ult .W32 (.reg .rdx) (.lit 18)) (.lit 1)
    (.bin .shl .W64 (.lit 1) (.un .trunc .W32 (.bin .add .W64 (.reg .rdx) (.lit 47))))
/-- The product's lookup index: the high word of `a · b`'s high word times XMM1's low lane. -/
def idxV (a b : Sym) : Sym := .bin .clmulhi .W64 (.bin .clmulhi .W64 a b) (.vreg .mm1 0)

/-- **The product `a · b`** with `27` in XMM1's low lane and the lookup in XMM2's lanes. -/
def mulV (a b : Sym) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .clmul .W64 a b) (.bin .clmul .W64 (.bin .clmulhi .W64 a b) (.vreg .mm1 0)))
    (shufLaneSym (atoms .mm2) [maskT (idxV a b), maskT (idxV a b)] 0)

/-- The registers the loop's blocks keep, each its atom, but those a block names. -/
def loopRegs : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

sym_part pE := exec bP entryS
sym_part pT := exec bT stkS
sym_part p18 := exec b18 stkS
sym_part p19 := exec b19 stkS
sym_part p1 := exec b1 tabS
sym_part p7 := exec b7 setS
sym_part p9 := exec b9 loopS
sym_part p10 := exec b10 loopS
sym_part p11 := exec b11 tagS
sym_part p12 := exec b12 loopS
sym_part p13 := exec b13 slotS
sym_part p14 := exec b14 loopS
sym_part p15 := exec b15 loopS
sym_part p16 := exec b16 foundS
sym_part p17 := exec b17 retS

public section

/-! ### The blocks with the table, a lookup or no region store nothing there -/

theorem p1_ro : exec b1 { tabS with roRegions := [0] } = some ({ p1.out with roRegions := [0] }, p1.exit) ∧
    p1.out.roRegions = [] := by
  decide +kernel
theorem p7_ro : exec b7 { setS with roRegions := [0, 1] } = some ({ p7.out with roRegions := [0, 1] }, p7.exit) ∧
    p7.out.roRegions = [] := by
  decide +kernel
theorem p11_ro : exec b11 { tagS with roRegions := [0] } = some ({ p11.out with roRegions := [0] }, p11.exit) ∧
    p11.out.roRegions = [] := by
  decide +kernel
theorem p13_ro : exec b13 { slotS with roRegions := [0] } = some ({ p13.out with roRegions := [0] }, p13.exit) ∧
    p13.out.roRegions = [] := by
  decide +kernel
theorem p16_ro : exec b16 { foundS with roRegions := [0] } = some ({ p16.out with roRegions := [0] }, p16.exit) ∧
    p16.out.roRegions = [] := by
  decide +kernel
theorem p9_ro : exec b9 { loopS with roRegions := [] } = some ({ p9.out with roRegions := [] }, p9.exit) ∧
    p9.out.roRegions = [] := by
  decide +kernel
theorem p10_ro : exec b10 { loopS with roRegions := [] } = some ({ p10.out with roRegions := [] }, p10.exit) ∧
    p10.out.roRegions = [] := by
  decide +kernel
theorem p12_ro : exec b12 { loopS with roRegions := [] } = some ({ p12.out with roRegions := [] }, p12.exit) ∧
    p12.out.roRegions = [] := by
  decide +kernel
theorem p14_ro : exec b14 { loopS with roRegions := [] } = some ({ p14.out with roRegions := [] }, p14.exit) ∧
    p14.out.roRegions = [] := by
  decide +kernel
theorem p15_ro : exec b15 { loopS with roRegions := [] } = some ({ p15.out with roRegions := [] }, p15.exit) ∧
    p15.out.roRegions = [] := by
  decide +kernel

theorem b0_split : b0 = bP ++ (wordLoad ++ bT) := by decide +kernel
theorem b0_len : bP.length = 6 ∧ wordLoad.length = 1 ∧ 7 + bT.length = b0.length := by decide +kernel

theorem pE_exit : pE.exit = .fall := by decide +kernel
theorem pT_exit : pT.exit = .cond Init.wordNe label_1 := by decide +kernel
theorem pT_mem : pT.out.mem = [] := by decide +kernel
theorem pT_regs : pT.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .rdi, .r13], pT.out.reg r = some (.reg r) := by decide +kernel
theorem pE_mem : pE.out.mem = [⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r12⟩, ⟨0, 24, 8, .reg .r14⟩,
    ⟨0, 32, 8, .reg .r15⟩, ⟨0, 40, 8, .reg .rbp⟩] := by decide +kernel
theorem pE_regs : pE.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .rdi, .r13], pE.out.reg r = some (.reg r) := by decide +kernel

theorem p18_exit : p18.exit = .call initL := by decide +kernel
theorem p18_mem : p18.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p18_regs : p18.out.reg .rsp = some (.ptr 0 0) ∧ p18.out.reg .rbx = some (.reg .rdi) ∧
    p18.out.reg .r14 = some (.reg .rdx) ∧ p18.out.reg .r15 = some (.reg .rsi) ∧
    p18.out.reg .r13 = some (.reg .r13) := by decide +kernel

theorem p19_exit : p19.exit = .jump label_2 := by decide +kernel
theorem p19_mem : p19.out.mem = [] := by decide +kernel
theorem p19_regs : p19.out.reg .rsp = some (.ptr 0 8) ∧ p19.out.reg .rdi = some (.reg .rbx) ∧
    p19.out.reg .rdx = some (.reg .r14) ∧ p19.out.reg .rsi = some (.reg .r15) ∧
    p19.out.reg .r13 = some (.reg .r13) := by decide +kernel

theorem p1_exit : p1.exit = .cond (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 1))) label_3 := by
  decide +kernel
theorem p1_mem : p1.out.mem = [] := by decide +kernel
theorem p1_regs : p1.out.reg .rax = some (.load 0 64 8) ∧
    p1.out.reg .rbx = some (.bin .sub .W64 (.load 0 40 8) (.lit 1)) ∧ p1.out.reg .rdx = some countS ∧
    p1.out.reg .r8 = some (.lit 11400714819323198485) ∧
    p1.out.reg .r9 = some (.bin .and .W32 (.un .ctz .W64 (.load 0 40 8)) (.lit 63)) ∧
    p1.out.reg .r11 = some (.load 0 56 8) ∧
    ∀ r ∈ [Reg64.rsp, .rsi, .rdi, .r13], p1.out.reg r = some (.reg r) := by decide +kernel
theorem p1_mm0 : p1.out.vreg .mm0 = some [.load 0 648 8, .load 0 656 8] := by decide +kernel

theorem p7_exit : p7.exit = .jump label_4 := by decide +kernel
theorem p7_mem : p7.out.mem = [] := by decide +kernel
theorem p7_regs : p7.out.reg .r15 = some (.load 0 32 8) ∧ p7.out.reg .r10 = some (.lit 0) ∧
    p7.out.reg .r14 = some (.lit 0) ∧
    ∀ r ∈ [Reg64.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r11, .r13],
      p7.out.reg r = some (.reg r) := by decide +kernel
theorem p7_vregs : p7.out.vreg .mm0 = some (atoms .mm0) ∧ p7.out.vreg .mm1 = some [.lit 27] ∧
    p7.out.vreg .mm2 = some [.load 1 0 8, .load 1 8 8] := by decide +kernel

theorem p9_exit : p9.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rdx))
    label_16 := by decide +kernel
theorem p9_mem : p9.out.mem = [] := by decide +kernel
theorem p9_regs : p9.out.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    p9.out.reg .rsi = some (mulV (.reg .rsi) (.vreg .mm0 0)) ∧
    ∀ r ∈ loopRegs.removeAll [.rsi, .r14], p9.out.reg r = some (.reg r) := by decide +kernel
theorem p9_vregs : p9.out.vreg .mm0 = some (atoms .mm0) ∧ p9.out.vreg .mm1 = some (atoms .mm1) ∧
    p9.out.vreg .mm2 = some (atoms .mm2) := by decide +kernel

theorem p10_exit : p10.exit = .cond (.not (.cmp .ult .W64 idxD (.reg .rax))) label_13 := by
  decide +kernel
theorem p10_mem : p10.out.mem = [] := by decide +kernel
theorem p10_regs : p10.out.reg .rcx = some idxD ∧ p10.out.reg .r12 = some mixD ∧
    ∀ r ∈ loopRegs.removeAll [.rcx, .r12], p10.out.reg r = some (.reg r) := by decide +kernel
theorem p10_vregs : p10.out.vreg .mm0 = some (atoms .mm0) ∧ p10.out.vreg .mm1 = some (atoms .mm1) ∧
    p10.out.vreg .mm2 = some (atoms .mm2) := by decide +kernel

theorem p11_exit : p11.exit = .cond (.not FindProof.tagC) label_17 := by decide +kernel
theorem p11_mem : p11.out.mem = [] := by decide +kernel
theorem p11_regs : ∀ r ∈ loopRegs.removeAll [.rbp, .r12], p11.out.reg r = some (.reg r) := by
  decide +kernel
theorem p11_vregs : p11.out.vreg .mm0 = some (atoms .mm0) ∧ p11.out.vreg .mm1 = some (atoms .mm1) ∧
    p11.out.vreg .mm2 = some (atoms .mm2) := by decide +kernel

theorem p12_exit : p12.exit = .fall := by decide +kernel
theorem p12_mem : p12.out.mem = [] := by decide +kernel
theorem p12_regs : ∀ r ∈ loopRegs, p12.out.reg r = some (.reg r) := by decide +kernel
theorem p12_vregs : p12.out.vreg .mm0 = some (atoms .mm0) ∧ p12.out.vreg .mm1 = some (atoms .mm1) ∧
    p12.out.vreg .mm2 = some (atoms .mm2) := by decide +kernel

theorem p13_exit : p13.exit =
    .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 0 8) (.load 0 0 8)) (.lit 0)) label_17 := by
  decide +kernel
theorem p13_mem : p13.out.mem = [] := by decide +kernel
theorem p13_regs : p13.out.reg .r12 = some (.load 0 0 8) ∧
    ∀ r ∈ loopRegs.removeAll [.r12], p13.out.reg r = some (.reg r) := by decide +kernel
theorem p13_vregs : p13.out.vreg .mm0 = some (atoms .mm0) ∧ p13.out.vreg .mm1 = some (atoms .mm1) ∧
    p13.out.vreg .mm2 = some (atoms .mm2) := by decide +kernel

theorem p14_exit : p14.exit = .cond (.cmp .eq .W64 (.reg .r12) (.reg .rsi)) label_15 := by
  decide +kernel
theorem p14_mem : p14.out.mem = [] := by decide +kernel
theorem p14_regs : ∀ r ∈ loopRegs, p14.out.reg r = some (.reg r) := by decide +kernel
theorem p14_vregs : p14.out.vreg .mm0 = some (atoms .mm0) ∧ p14.out.vreg .mm1 = some (atoms .mm1) ∧
    p14.out.vreg .mm2 = some (atoms .mm2) := by decide +kernel

theorem p15_exit : p15.exit = .jump label_6 := by decide +kernel
theorem p15_mem : p15.out.mem = [] := by decide +kernel
theorem p15_regs :
    p15.out.reg .rcx = some (.bin .and .W64 (.bin .add .W64 (.reg .rcx) (.lit 1)) (.reg .rbx)) ∧
    ∀ r ∈ loopRegs.removeAll [.rcx], p15.out.reg r = some (.reg r) := by decide +kernel
theorem p15_vregs : p15.out.vreg .mm0 = some (atoms .mm0) ∧ p15.out.vreg .mm1 = some (atoms .mm1) ∧
    p15.out.vreg .mm2 = some (atoms .mm2) := by decide +kernel

theorem p16_exit : p16.exit = .fall := by decide +kernel
theorem p16_mem : p16.out.mem =
    [⟨1, 16, 8, .bin .or .W64 (.bin .shl .W64 (.reg .r14) (.lit 17)) (.load 0 8 4)⟩,
      ⟨1, 24, 8, .bin .shr .W64 (.reg .r14) (.lit 47)⟩] := by decide +kernel
theorem p16_regs : p16.out.reg .r10 = some (.lit 1) ∧ p16.out.reg .rdi = some (.ptr 1 0) ∧
    ∀ r ∈ [Reg64.rsp, .r13], p16.out.reg r = some (.reg r) := by decide +kernel

theorem p17_exit : p17.exit = .ret (.load 0 48 8) := by decide +kernel
theorem p17_mem : p17.out.mem = [⟨1, 8, 8, .lit 0⟩, ⟨1, 0, 8, .reg .r10⟩] := by decide +kernel
theorem p17_regs : p17.out.reg .rsp = some (.ptr 0 56) ∧
    p17.out.reg .rbx = some (.load 0 8 8) ∧ p17.out.reg .r12 = some (.load 0 16 8) ∧
    p17.out.reg .r14 = some (.load 0 24 8) ∧ p17.out.reg .r15 = some (.load 0 32 8) ∧
    p17.out.reg .rbp = some (.load 0 40 8) ∧ p17.out.reg .r13 = some (.reg .r13) := by
  decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b18Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b1Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b7Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b10Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b13Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b20Offset := by decide +kernel
theorem label_15_eq : label_15Offset = b16Offset := by decide +kernel
theorem label_16_eq : label_16Offset = b17Offset := by decide +kernel
theorem label_17_eq : label_17Offset = b9Offset := by decide +kernel

end

end ProverX64V3Clmul.Hints.DlogProof
