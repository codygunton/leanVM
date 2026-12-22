module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellCopy
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Kit
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the `Cell` mode's walks

From the cell reads (`4981`: `a2`, R13; `5190`: `a3`, R15) to the cuts the `Cell` mode needs:

| walk | from | to |
|---|---|---|
| `w4981`, `w5190` | a cell's read | `Mem::link` (`5259`), the other cell (`5190`), `Mem::grow` (`6937`, `6949`), the put (`5007`, `5216`) |
| `w6938`, `w6950` | `Mem::grow`'s return | the put |
| `w5007`, `w5216` | the put (`a3` in R15, `a2` in R13), the word at `1024(%rsp)` | stored (`5246`), `Mem::spread` (`5043`, `6969`), `Mem::conflict` (`6868`, `6913`) |
| `w5246` | stored, not linked, RAX `Ok`'s niche | the bumps (`5262`) |
| `w6869`, `w6914` | `Mem::conflict`'s return | the error exit (`7658`) |
| `w5044`, `w6970` | `Mem::spread`'s return | the bumps, the error exit |

The calls are the shared walks `wC<i>` (`Modes.Walks`). The leaves' facts are decided here, in the
walks' own module.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk w4981 := run code jt [5007, 5190, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4981 (sRead .r13)
sym_walk w5190 := run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5190 (sRead .r15)
sym_walk w6938 := run code jt [5007, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6938 sNone
sym_walk w6950 := run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6950 sNone
sym_walk w5007 := run code jt [5246, 5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5007 (sPut .r15)
sym_walk w5216 := run code jt [5246, 5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5216 (sPut .r13)
sym_walk w5246 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5246 sNone
sym_walk w6869 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6869 sNone
sym_walk w6914 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6914 sNone
sym_walk w5044 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5044 sNone
sym_walk w6970 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6970 sNone

@[expose] public section

/-! ## The leaves' kinds -/

/-- The cell's word spilled from region `6` to `1024(%rsp)` and `1680(%rsp)` (region `0`'s `1032`,
`1688`). -/
def spills (S : SState) : Prop :=
  (∀ i < 8, findWrite 0 (1032 + i) S.mem = some (.load 6 0 8, i)) ∧
  (∀ i < 8, findWrite 0 (1040 + i) S.mem = some (.load 6 8 8, i)) ∧
  (∀ i < 8, findWrite 0 (1048 + i) S.mem = some (.load 6 16 8, i)) ∧
  (∀ i < 8, findWrite 0 (1688 + i) S.mem = some (.load 6 0 8, i)) ∧
  (∀ i < 8, findWrite 0 (1696 + i) S.mem = some (.load 6 8 8, i)) ∧
  (∀ i < 8, findWrite 0 (1704 + i) S.mem = some (.load 6 16 8, i))


instance (S : SState) : Decidable (spills S) := by unfold spills; infer_instance

/-- The spills' ranges. -/
def spillLim : List (Nat × Nat × Nat) := [(0, 1032, 1056), (0, 1688, 1712)]

/-- **A leaf back at `R`** whose writes `lim` (region `0` or `2`) are spills off the locals, the
bytecode count's and the read count's slots (`ModeRun.leaf`'s conditions, no extra region). -/
abbrev spillLeaf (S : SState) (lim : List (Nat × Nat × Nat)) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S lim = true ∧ frameFree false [] lim = true ∧
    countFree lim [] = true ∧ slotFree 720 8 lim [] = true

/-- The registers a leaf keeps. -/
abbrev keeps (S : SState) (rs : List Reg64) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)


/-- **A cell's read** at a `Cell` cut: R11 the `Mem`, the cells' registers kept. -/
abbrev cellKept (S : SState) : Prop :=
  S.reg .r11 = some (.ptr 2 0) ∧ keeps S [.r13, .r14, .r15, .r10, .rbx]

/-- **At a put's cut** (`5007`, `5216`) for the cell in `r`: R12 its page. -/
abbrev putRegs (S : SState) (r : Reg64) : Prop :=
  cellKept S ∧ S.reg .r12 = some (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16))

/-- **At `Mem::conflict`'s or `Mem::spread`'s call** (a cut before it): RDI the result at
`144(%rsp)`, RSI the `Mem`, EDX the cell (`ri`'s low half), RCX the word's slot `ov`. -/
abbrev errCall (S : SState) (ri : Reg64) (ov : Nat) : Prop :=
  S.reg .rdi = some (.ptr 0 152) ∧ S.reg .rsi = some (.ptr 2 0) ∧
    S.reg .rdx = some (.un .trunc .W32 (.reg ri)) ∧ S.reg .rcx = some (.ptr 0 (ov + 8)) ∧
    keeps S [.r13, .r15]

/-- **The store** of the cell (region `6`) from the word at `1024(%rsp)`: its lanes, the state
`2`, its count untouched (`On.store_leaf`'s conditions). -/
def storeLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(6, 0, 24), (6, 28, 29)] = true ∧
    (∀ i < 8, findWrite 6 (0 + i) S.mem = some (.load 0 1032 8, i)) ∧
    (∀ i < 8, findWrite 6 (8 + i) S.mem = some (.load 0 1040 8, i)) ∧
    (∀ i < 8, findWrite 6 (16 + i) S.mem = some (.load 0 1048 8, i)) ∧
    (∀ i < 4, findWrite 6 (24 + i) S.mem = none) ∧ findWrite 6 28 S.mem = some (.lit 2, 0)

instance (S : SState) : Decidable (storeLeaf S) := by unfold storeLeaf; infer_instance

/-- **At the bumps** (`5262`): a spill leaf at `47(%rsp)`'s byte, RSI the `Mem`, R13 and R15
kept. -/
abbrev tailLeaf (S : SState) : Prop :=
  spillLeaf S [(0, 47, 48)] ∧ S.reg .rsi = some (.ptr 2 0) ∧ keeps S [.r13, .r15]

/-- The error's frame stagings (`464(%rsp)`, `752(%rsp)`). -/
def errLim : List (Nat × Nat × Nat) := [(0, 472, 567), (0, 760, 855)]

/-- **At the error exit** (`7658`): the result's 104 bytes the error's at `144(%rsp)`
(`copiesAt'`), the frame written only in the stagings. -/
abbrev errLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S (errLim ++ [(1, 0, 104)]) = true ∧
    frameFree false [] errLim = true ∧ copiesAt' S.mem 1 0 104 152 = true


/-! ## The leaves' facts -/

/-- `w4981`: `Mem::link` (`S1`), `a3`'s read (`S2`), `Mem::grow` (`S3`), the put (`S5`). -/
public theorem w4981_leaves :
    (spillLeaf w4981.S1 [] ∧ w4981.S1.reg .rdi = some (.ptr 2 0) ∧
      w4981.S1.reg .rsi = some (.un .trunc .W32 (.reg .r14)) ∧
      w4981.S1.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧ keeps w4981.S1 [.r13, .r15]) ∧
    (spillLeaf w4981.S2 [] ∧ cellKept w4981.S2 ∧ keeps w4981.S2 [.rax]) ∧
    (spillLeaf w4981.S3 spillLim ∧ spills w4981.S3 ∧ cellKept w4981.S3 ∧
      w4981.S3.reg .rdi = some (.ptr 2 0) ∧ w4981.S3.reg .rsi = some (.reg .r15)) ∧
    (spillLeaf w4981.S5 spillLim ∧ spills w4981.S5 ∧ putRegs w4981.S5 .r15) := by
  decide +kernel

/-- `w5190`: `Mem::link` (`S1`), `Mem::grow` (`S2`), the put (`S4`). -/
public theorem w5190_leaves :
    (spillLeaf w5190.S1 [] ∧ w5190.S1.reg .rdi = some (.ptr 2 0) ∧
      w5190.S1.reg .rsi = some (.un .trunc .W32 (.reg .r14)) ∧
      w5190.S1.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧ keeps w5190.S1 [.r13, .r15]) ∧
    (spillLeaf w5190.S2 spillLim ∧ spills w5190.S2 ∧ cellKept w5190.S2 ∧
      w5190.S2.reg .rdi = some (.ptr 2 0) ∧ w5190.S2.reg .rsi = some (.reg .r13)) ∧
    (spillLeaf w5190.S4 spillLim ∧ spills w5190.S4 ∧ putRegs w5190.S4 .r13) := by
  decide +kernel

/-- After `Mem::grow`: the put. -/
public theorem grow_leaves : (spillLeaf w6938.S0 [] ∧ putRegs w6938.S0 .r15) ∧
    (spillLeaf w6950.S0 [] ∧ putRegs w6950.S0 .r13) := by
  decide +kernel

/-- `w5007`: stored (`S0`, RAX `-1`), stored and `Mem::spread` (`S1`), `Mem::conflict` (`S2`–`S4`). -/
public theorem w5007_leaves :
    (storeLeaf w5007.S0 ∧ w5007.S0.reg .rax = some (.lit 18446744073709551615) ∧
      keeps w5007.S0 [.r13, .r15]) ∧
    (storeLeaf w5007.S1 ∧ errCall w5007.S1 .rbx 1680) ∧
    (∀ S ∈ [w5007.S2, w5007.S3, w5007.S4], spillLeaf S [] ∧ errCall S .rbx 1024) := by
  decide +kernel

/-- `w5216`: as `w5007`, `Mem::spread` `S0`, stored `S1`. -/
public theorem w5216_leaves :
    (storeLeaf w5216.S1 ∧ w5216.S1.reg .rax = some (.lit 18446744073709551615) ∧
      keeps w5216.S1 [.r13, .r15]) ∧
    (storeLeaf w5216.S0 ∧ errCall w5216.S0 .r14 1680) ∧
    (∀ S ∈ [w5216.S2, w5216.S3, w5216.S4], spillLeaf S [] ∧ errCall S .r14 1024) := by
  decide +kernel

/-- `w5246`: the bumps. -/
public theorem w5246_leaf : tailLeaf w5246.S0 := by
  decide +kernel

/-- The error exits after `Mem::conflict` and `Mem::spread`, and the bumps after `Mem::spread`. -/
public theorem cellRet_leaves : errLeaf w6869.S0 ∧ errLeaf w6914.S2 ∧
    tailLeaf w5044.S0 ∧ errLeaf w5044.S1 ∧ tailLeaf w6970.S0 ∧ errLeaf w6970.S1 := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
