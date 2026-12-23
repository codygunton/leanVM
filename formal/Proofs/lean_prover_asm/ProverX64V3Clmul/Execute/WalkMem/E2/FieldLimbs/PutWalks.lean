module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Walks
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the three inlined puts

`Machine::put` inlined for limbs `0`, `1`, `2` (`put0`, `put1`, `put2`), each word at
`1024(%rsp)` (the limb, then two zeros):

| limb | lookup | store's cut | conflict, back | grow, back | spread's return | continuations |
|---|---|---|---|---|---|---|
| `0` | `1793` (`.LBB484_288`) | `1821` | `3135`, `3143` | `3155`, `3160` | `3168` | `1825`, `3172` |
| `1` | `1836` (`.LBB484_297`) | `1865` | `3175`, `3182` | `3194`, `3199` | `3207` | `1868`, `3210` |
| `2` | `1879` (`.LBB484_306`) | `1908` | `3214`, `3221` | `3233`, `3238` | `3246` | `1911` |

The lookup's page bound's panic returns at `8090`; the errors are staged at `8118`
(`.LBB484_1179`) and written at `8144` (`.LBB484_1186`). Limb `0` compares the cell's first lane
with RBP (the limb), limbs `1` and `2` with `96(%rsp)` and `112(%rsp)` (region `0`'s `104`, `120`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk p0G := run code jt [] 3155 putS0
sym_walk p0GR := run code jt [1793] 3160 putS0
sym_walk p0L := run code jt [1821, 3135] 1793 (lookS .r13 .rbx)
sym_walk p0C := run code jt [] 3135 putS0
sym_walk p0CR := run code jt [1822, 8118] 3143 putS0
sym_walk p0A := run code jt [1825] 1821 putS0
sym_walk p0SR := run code jt [8144, 3172] 3168 putS0

sym_walk p1G := run code jt [] 3194 putS0
sym_walk p1GR := run code jt [1836] 3199 putS0
sym_walk p1L := run code jt [1865, 3175] 1836 (lookS .rbp .rbx)
sym_walk p1C := run code jt [] 3175 putS0
sym_walk p1CR := run code jt [1865, 8118] 3182 putS0
sym_walk p1A := run code jt [1868] 1865 putS0
sym_walk p1SR := run code jt [8144, 3210] 3207 putS0

sym_walk p2G := run code jt [] 3233 putS0
sym_walk p2GR := run code jt [1879] 3238 putS0
sym_walk p2L := run code jt [1908, 3214] 1879 (lookS .rbp .r15)
sym_walk p2C := run code jt [] 3214 putS0
sym_walk p2CR := run code jt [1908, 8118] 3221 putS0
sym_walk p2A := run code jt [1911] 1908 putS0
sym_walk p2SR := run code jt [8144, 1911] 3246 putS0

-- Each limb's start (the word at `1024(%rsp)`, the cell, the `used` test) and its continuations.
sym_walk s0W := run code jt [242, 1793, 3155] 1781 putS0
sym_walk s1W := run code jt [1836, 3194] 1827 sLimb
sym_walk s2W := run code jt [1879, 3233] 1870 sLimb
sym_walk c0a := run code jt [242, 1827] 1825 putS0
sym_walk c0b := run code jt [242, 1827] 3172 putS0
sym_walk c1a := run code jt [242, 1870] 1868 putS0
sym_walk c1b := run code jt [242, 1870] 3210 putS0
sym_walk c2W := run code jt [242] 1911 putS0

@[expose] public section

/-- **Limb `0`'s put**: the cell in RBX (R15 for the calls), the `Mem` in R13, the limb in RBP. -/
def put0 : PutCode where
  iG := 3155
  jG := 3160
  iL := 1793
  jP := 8090
  iA := 1821
  iC := 3135
  jC := 3143
  iCok := 1822
  iSt := 8118
  iE := 8144
  jS := 3168
  iN := 1825
  iN2 := 3172
  q := 1024
  r := .reg .rbx
  mr := .r13
  rr := .reg .r15
  lk := .rcx
  ra := .rax
  rb := .rcx
  e0 := .reg .rbp
  e8 := .lit 0
  e16 := .lit 0
  rs := [.r14, .r15]
  rl := [.rbx, .rbp, .r13]
  rm := [.rbp]

/-- **Limb `1`'s put**: the cell in RBX, the `Mem` in RBP, the limb at `96(%rsp)`. -/
def put1 : PutCode where
  iG := 3194
  jG := 3199
  iL := 1836
  jP := 8090
  iA := 1865
  iC := 3175
  jC := 3182
  iCok := 1865
  iSt := 8118
  iE := 8144
  jS := 3207
  iN := 1868
  iN2 := 3210
  q := 1024
  r := .reg .rbx
  mr := .rbp
  rr := .reg .rbx
  lk := .rcx
  ra := .rax
  rb := .rcx
  e0 := .load 0 104 8
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbx, .rbp, .r14, .r15]
  rl := []
  rm := [.rbp]

/-- **Limb `2`'s put**: the cell in R15, the `Mem` in RBP, the limb at `112(%rsp)`. -/
def put2 : PutCode where
  iG := 3233
  jG := 3238
  iL := 1879
  jP := 8090
  iA := 1908
  iC := 3214
  jC := 3221
  iCok := 1908
  iSt := 8118
  iE := 8144
  jS := 3246
  iN := 1911
  iN2 := 1911
  q := 1024
  r := .reg .r15
  mr := .rbp
  rr := .reg .r15
  lk := .rcx
  ra := .rax
  rb := .rcx
  e0 := .load 0 120 8
  e8 := .lit 0
  e16 := .lit 0
  rs := [.rbp, .r14, .r15]
  rl := []
  rm := []

theorem put0_walks : PutWalks put0 true where
  wf := by decide +kernel
  grow := ⟨_, p0G, by decide +kernel⟩
  growRet := ⟨_, p0GR, by decide +kernel⟩
  look := ⟨_, p0L, by decide +kernel⟩
  conf := ⟨_, p0C, by decide +kernel⟩
  confRet := ⟨_, p0CR, by decide +kernel⟩
  stage := ⟨_, w1179, w1179_leaf⟩
  exit := ⟨_, w1186, w1186_leaf⟩
  after := ⟨_, p0A, by decide +kernel⟩
  spreadRet := ⟨_, p0SR, by decide +kernel⟩

theorem put1_walks : PutWalks put1 true where
  wf := by decide +kernel
  grow := ⟨_, p1G, by decide +kernel⟩
  growRet := ⟨_, p1GR, by decide +kernel⟩
  look := ⟨_, p1L, by decide +kernel⟩
  conf := ⟨_, p1C, by decide +kernel⟩
  confRet := ⟨_, p1CR, by decide +kernel⟩
  stage := ⟨_, w1179, w1179_leaf⟩
  exit := ⟨_, w1186, w1186_leaf⟩
  after := ⟨_, p1A, by decide +kernel⟩
  spreadRet := ⟨_, p1SR, by decide +kernel⟩

theorem put2_walks : PutWalks put2 true where
  wf := by decide +kernel
  grow := ⟨_, p2G, by decide +kernel⟩
  growRet := ⟨_, p2GR, by decide +kernel⟩
  look := ⟨_, p2L, by decide +kernel⟩
  conf := ⟨_, p2C, by decide +kernel⟩
  confRet := ⟨_, p2CR, by decide +kernel⟩
  stage := ⟨_, w1179, w1179_leaf⟩
  exit := ⟨_, w1186, w1186_leaf⟩
  after := ⟨_, p2A, by decide +kernel⟩
  spreadRet := ⟨_, p2SR, by decide +kernel⟩

/-! ## The limbs' starts and continuations -/

/-- `used ≤ t`, the `Mem`'s `used` (region `2`'s `736`) against `t`. -/
def usedLe (t : Sym) : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) t) (.cmp .eq .W64 (.load 2 736 8) t)

/-- `r & r = 0` in 32 bits: `len = 0`. -/
def zeroC (r : Reg64) : SBool := .cmp .eq .W32 (.bin .and .W32 (.reg r) (.reg r)) (.lit 0)

/-- `r = j` in 32 bits. -/
def eqC (r : Reg64) (j : Nat) : SBool := .cmp .eq .W32 (.reg r) (.lit j)

/-- **A limb's start's leaf**: the word `(e, 0, 0)` at `1024(%rsp)` (region `0`'s `1032`), the
other writes `lim`. -/
def StartLeaf (S : SState) (lim : List (Nat × Nat × Nat)) (e : Sym) : Prop :=
  writesWithin S lim = true ∧ frameFree true [] lim = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) S.mem = some (e, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) S.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) S.mem = some (.lit 0, i)) ∧ S.reg .rsp = some (.ptr 0 8)

/-- **Limb `0`'s start** (1781): `len = 0`, nothing written; else the limb (RBP) at
`1024(%rsp)`, the word's lane `1` (RBX) at `96(%rsp)` (region `0`'s `104`), RBX the cell `R15`, R13
the `Mem`, the grow's test. -/
theorem s0W_leaves : s0W.S0.mem = [] ∧ s0W.S0.reg .rsp = some (.ptr 0 8) ∧
    StartLeaf s0W.S1 [(0, 104, 112), (0, 1032, 1056)] (.reg .rbp) ∧
    (∀ i < 8, findWrite 0 (104 + i) s0W.S1.mem = some (.reg .rbx, i)) ∧
    s0W.S1.reg .rbx = some (.un .trunc .W32 (.reg .r15)) ∧ s0W.S1.reg .r13 = some (.ptr 2 0) ∧
    s0W.S1.reg .rbp = some (.reg .rbp) ∧ s0W.S1.reg .r14 = some (.reg .r14) ∧
    s0W.S1.reg .r15 = some (.reg .r15) := by
  unfold StartLeaf; decide +kernel

/-- **Limb `1`'s start** (1827): the limb (`96(%rsp)`) at `1024(%rsp)`, RBX the cell `R15 + 1`. -/
theorem s1W_leaves : StartLeaf s1W.S0 [(0, 1032, 1056)] (.load 0 104 8) ∧
    s1W.S0.reg .rbx = some (.un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 1))) ∧
    s1W.S0.reg .rbp = some (.ptr 2 0) ∧ s1W.S0.reg .r14 = some (.reg .r14) ∧
    s1W.S0.reg .r15 = some (.reg .r15) := by
  unfold StartLeaf; decide +kernel

/-- **Limb `2`'s start** (1870): the limb (`112(%rsp)`) at `1024(%rsp)`, R15 the cell `R15 + 2`. -/
theorem s2W_leaves : StartLeaf s2W.S0 [(0, 1032, 1056)] (.load 0 120 8) ∧
    s2W.S0.reg .r15 = some (.bin .add .W32 (.lit 2) (.reg .r15)) ∧
    s2W.S0.reg .rbp = some (.ptr 2 0) ∧ s2W.S0.reg .r14 = some (.reg .r14) := by
  unfold StartLeaf; decide +kernel

/-- The continuations' leaves write nothing and keep R14, R15 and (but `c1b`) RBP. -/
theorem conts_quiet : quietLeaf [.r14, .r15, .rbp] c0a.S0 = true ∧
    quietLeaf [.r14, .r15, .rbp] c0b.S0 = true ∧ quietLeaf [.r14, .r15, .rbp] c1a.S0 = true ∧
    quietLeaf [.r14, .r15] c1b.S0 = true ∧ c1b.S0.reg .rbp = some (.ptr 2 0) ∧
    quietLeaf [.r14] c2W.S0 = true := by
  decide +kernel

/-- `panic_bounds_check` is a stop. -/
theorem panic_stop : "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check" ∈
    ProverAsm.Runtime.stopEntries := by decide

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
