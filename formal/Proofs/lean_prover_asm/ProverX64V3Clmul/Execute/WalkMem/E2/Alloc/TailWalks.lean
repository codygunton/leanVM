module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E1.Note
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.PutWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E1.Note
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the tail's walks past the checks

From the allocation's checks (`Alloc.Walks`) to the pointer cell's put (`Alloc.PutWalks`), RBP the
`Mem`, EBX `next_free`, R12 `next_free / 64`, R13 `next_free + size`, R14 the pointer cell:

| directive | what |
|---|---|
| `3023` (`wExtA`) | `GPow::extend(704(%rsp), next_free + size)`, back at `3028` (`t3028`) |
| `2487` (`wProdA`) | `g^next_free`, its home slot; the slot bound's panic (`.LBB484_1204`) |
| `2515`, `2524`, `2535` | `GPow::note`'s inlined probe (`noteA`): the tag, the loop, `Index::insert` back at `2541` |
| `2549` (`wProdB`) | `g^next_free` again, into `112(%rsp)` and the word at `1024(%rsp)`; EBX the cell; the put's lookup (`2572`) or `Mem::grow` (`3044`) |

The panics' calls return at `8290` (the first product, the probe) or `8090` (the second
product's stride bound).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sLimb sNone)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes (powS tagShS homeS maskS)

@[expose] public section

/-- `next_free % 64`, the first power's index (`andl $63, %ebx`). -/
def nfLo : Sym := .bin .and .W32 (.reg .rbx) (.lit 63)

/-- At the first product (`2487`): RBP the `Mem`, R12 `next_free / 64`, EBX `next_free`. -/
def sProdA : SState := E1.sPowG .rbp .r12 nfLo

/-- At the second product (`2551`): RCX the `Mem`, R12 `next_free / 64`, RBX `next_free % 64`;
the frame's `112(%rsp)` `16`-aligned (the product's `vmovdqa`). -/
def sProdB : SState := E1.sPowG .rcx .r12 (.reg .rbx) [] [] [alignFactAt 0 120 16]

/-- The registers the probe keeps: the callee-saved ones but RBP (the walks' `Mem`) and R15. -/
def kpA : List Reg64 := [.rbx, .r12, .r13, .r14]

end

set_option Elab.async false

sym_walk wExtA := run code jt [] 3023 sNone
sym_walk wProdA := run code jt [2515] 2487 sProdA
sym_walk wTagA := run code jt [2535, 2524] 2515 (E4.Deref.sTag .rsi .r15 [(.rbp, .ptr 2 0)])
sym_walk wLoopA := run code jt [2535, 2524, 2541] 2524 (E4.Deref.sSlot .rdx .r15)
sym_walk wInsA := run code jt [] 2535 sNone
sym_walk w2549 := run code jt [2551] 2549 sNone
sym_walk wProdB := run code jt [2572, 3044] 2551 sProdB


@[expose] public section

/-- **`GPow::extend`'s call** (`3023`): RDI `ma + 48`, RSI `next_free + size` (R13); RBX, R13,
R14 kept. -/
theorem extA_leaf : E2.CallWalk 3023 ProverX64V3Clmul.Hints.gpowExtendLabel 3028 [.rbx, .r13, .r14]
      wExtA.S0 ∧ wExtA.S0.reg .rdi = some (.ptr 2 48) ∧ wExtA.S0.reg .rsi = some (.reg .r13) :=
  ⟨⟨wExtA, by decide +kernel⟩, by decide +kernel⟩

/-- **`t3028`'s leaf**: nothing written; R12 `next_free / 64` again, RBP the `Mem`, RSI the
strides' count; RBX, R13, R14 kept. -/
theorem t3028_leaf : E2.quietLeaf [.rbx, .r13, .r14] t3028.S0 = true ∧
    t3028.S0.reg .r12 = some (.bin .shr .W32 (.un .trunc .W32 (.reg .rbx)) (.lit 6)) ∧
    t3028.S0.reg .rbp = some (.ptr 2 0) ∧ t3028.S0.reg .rsi = some (.load 2 64 8) := by
  heavy_decide

/-- **`t2484`'s leaf** (2487): nothing written, RBP and `kpA` kept. -/
theorem t2484_leaf : E2.quietLeaf (.rbp :: kpA) t2484.S1 = true := by heavy_decide

/-- **`t2469`'s leaves** to 3023 and 2484: RBP the `Mem`. -/
theorem t2469_rbp : t2469.S1.reg .rbp = some (.ptr 2 0) ∧ t2469.S2.reg .rbp = some (.ptr 2 0) := by
  heavy_decide

/-- **The first product's leaf** (2515): nothing written; `g^next_free` in RAX, the home slot in
R15, the tag bit's shift in RDI, the mask in RCX, `n` in RDX, the tags in RSI, RBX
`next_free % 64`, RBP the `Mem`; R12, R13, R14 kept. -/
theorem prodA_leaf : E2.quietLeaf [.r12, .r13, .r14] wProdA.S1 = true ∧
    wProdA.S1.reg .rbp = some (.ptr 2 0) ∧
    wProdA.S1.reg .rax = some (powS nfLo) ∧ wProdA.S1.reg .rdi = some (tagShS nfLo) ∧
    wProdA.S1.reg .r15 = some (homeS nfLo) ∧ wProdA.S1.reg .rcx = some maskS ∧
    wProdA.S1.reg .rsi = some (.load 2 104 8) ∧ wProdA.S1.reg .rdx = some (.load 2 88 8) ∧
    wProdA.S1.reg .rbx = some nfLo := by
  heavy_decide

/-- **`GPow::note`'s inlined probe**: the tag test `2515` (RSI the tags, R15 the home slot, RDX
`n`, RDI the shift, RBP the `Mem`), the loop `2524` (RDX the slots), `Index::insert`'s block
`2535` (back at `2541`), the end `2541`; `next_free` from `956(%rsp)`. -/
def noteA : E1.NoteCode where
  iT := 2515
  iL := 2524
  iI := 2535
  jI := 2541
  iB := 2541
  jP := 8290
  tR := .rsi
  iR := .r15
  nR := .rdx
  shR := .rdi
  pR := .rdx
  mR := .rbp
  kS := .load 0 964 4
  kp := kpA
  ks := kpA

/-- **The probe's walks meet `note_step`'s checks.** -/
theorem noteA_walks : E1.NoteWalks noteA where
  tag := ⟨_, _, wTagA, by decide +kernel⟩
  loop := ⟨_, _, wLoopA, by decide +kernel⟩
  ins := ⟨_, ⟨wInsA, by decide +kernel⟩, by decide +kernel⟩
  ret := .inl rfl
  ks := by decide +kernel



/-- **`t2541`'s leaves**: nothing written; RBX, R12, R13, R14 kept; at `3050`, RSI
`next_free + size - 1`. -/
theorem t2541_leaves : E2.quietLeaf [.rbx, .r12, .r13, .r14] t2541.S0 = true ∧
    E2.quietLeaf [.rbx, .r12, .r13, .r14] t2541.S1 = true ∧
    t2541.S1.reg .rsi = some (.bin .sub .W64 (.reg .r13) (.lit 1)) := by heavy_decide

/-- **`Mem::grow`'s call** (`3050`): RDI the `Mem`, RSI kept; RBX, R12, R13, R14 kept. -/
theorem ens_leaf : E2.CallWalk 3050 memGrowLabel 3054 [.rbx, .r12, .r13, .r14] tEns.S0 ∧
    tEns.S0.reg .rdi = some (.ptr 2 0) ∧ tEns.S0.reg .rsi = some (.reg .rsi) :=
  ⟨⟨tEns, by heavy_decide⟩, by heavy_decide⟩

/-- **`tEnsR`'s leaf** (`2549`): nothing written, RBX, R12, R13, R14 kept. -/
theorem ensR_leaf : E2.quietLeaf [.rbx, .r12, .r13, .r14] tEnsR.S0 = true := by heavy_decide

/-- **`w2549`'s leaf** (`2551`): nothing written, RCX the `Mem`; RBX, R12, R13, R14 kept. -/
theorem w2549_leaf : E2.quietLeaf [.rbx, .r12, .r13, .r14] w2549.S0 = true ∧
    w2549.S0.reg .rcx = some (.ptr 2 0) := by heavy_decide

/-- **The second product's leaf** (`2572` or `3044`): `g^next_free` at `112(%rsp)` and the word
`(g^next_free, 0, 0)` at `1024(%rsp)` (`StartLeaf`); EBX the cell (R14); R13, R14 kept. -/
theorem prodB_leaf :
    FieldLimbs.StartLeaf wProdB.S1 [(0, 120, 136), (0, 1032, 1056)] (powS (.reg .rbx)) ∧
    (∀ i < 8, findWrite 0 (120 + i) wProdB.S1.mem = some (powS (.reg .rbx), i)) ∧
    wProdB.S1.reg .rbx = some (.un .trunc .W32 (.reg .r14)) ∧
    E2.keepsRegs [.r13, .r14] wProdB.S1 = true := by
  unfold FieldLimbs.StartLeaf; heavy_decide

/-- **`tEnd`'s leaf** (`242`): `next_free + size` (R13's low half) at `956(%rsp)` and
`1476(%rsp)`, nothing else written. -/
theorem tEnd_leaf : tEnd.S0.reg .rsp = some (.ptr 0 8) ∧
    writesWithin tEnd.S0 [(0, 964, 968), (0, 1484, 1488)] = true ∧
    ∀ i < 4, findWrite 0 (964 + i) tEnd.S0.mem = some (.un .trunc .W32 (.reg .r13), i) := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
