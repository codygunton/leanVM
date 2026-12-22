module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowSyms
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.PowSyms

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Pc`'s and `Fp`'s walks and their leaves

The walks of `Modes.States`' `Pc` (`4870` on) and `Fp` (`4926` on) codes, and what their leaves
hold, each decided in this module (rule 14: a leaf's check stays in its walk's module). The two
codes are one up to `k` (`Pc`: R13, `Fp`: `48(%rsp)` and `92(%rsp)`), so each fact is a predicate on
the leaves' states, decided for both.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

/-! ## `Pc` (`k = pc + 2`, R13) -/

sym_walk w6817 := run code jt [4870, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6817 sNone
sym_walk w4870 := run code jt [4899, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4870 (sPowK (kLoOf (.un .trunc .W32 (.reg .r13))))
sym_walk w4899 := run code jt [4907, 5053, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4899 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4907 := run code jt [4907, 5053, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4907 (sSlotM .rdx .rdi)
sym_walk w5051 := run code jt [5053, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5051 sNone
sym_walk w5053 := run code jt [5074, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5053 sPowB
sym_walk w6837 := run code jt [5074, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6837 sNone
sym_walk w5074 := run code jt [5262, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5074 sPutA2
sym_walk w6776 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6776 sNone
sym_walk w5113 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5113 sNone

/-! ## `Fp` (`k = fp`) -/

sym_walk w6827 := run code jt [4926, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6827 sNone
sym_walk w4926 := run code jt [4956, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4926 (sPowK (kLoOf (.load 0 56 8)))
sym_walk w4956 := run code jt [4964, 5122, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4956 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4964 := run code jt [4964, 5122, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4964 (sSlotM .rdx .rdi)
sym_walk w5120 := run code jt [5122, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5120 sNone
sym_walk w5122 := run code jt [5143, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5122 sPowB
sym_walk w6843 := run code jt [5143, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6843 sNone
sym_walk w5143 := run code jt [5262, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5143 sPutA2
sym_walk w6797 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6797 sNone
sym_walk w5182 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5182 sNone


/-! ## The leaves' conditions and facts -/

@[expose] public section

/-- `Index::insert`'s `k` (EDX): `Pc` R13's low half, `Fp` `fp`'s slot (`92(%rsp)`). -/
def kPc : Sym := .un .trunc .W32 (.reg .r13)
def kFp : Sym := .load 0 100 4

/-- The tag bit clear. -/
def tagC : SBool :=
  .not (.cmp .bit .W32 (.un (.zext .W8) .W32 (.load 5 0 1)) (.bin .and .W32 (.reg .r8) (.lit 7)))

/-- The index has no slots. -/
def nC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)

/-- The slot empty. -/
def emptyC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 5 0 8) (.load 5 0 8)) (.lit 0)

/-- The slot's key `g^k`. -/
def foundC : SBool := .cmp .eq .W64 (.load 5 0 8) (.reg .rax)

/-- The stride's index past the strides. -/
def strideC : SBool := .not (.cmp .ult .W64 (.reg .r12) (.reg .rsi))

/-- `used ≤ a2`. -/
def usedLeC : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r14)))
    (.cmp .eq .W64 (.load 2 736 8) (.un .trunc .W32 (.reg .r14)))

/-- The page of `a2` (R13) past the page table. -/
def pageC : SBool :=
  .not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg .r13)) (.lit 16)) (.load 2 16 8))

/-- The cell's state not `2` (written). -/
def st2C : SBool := .not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2))

/-- The cell's lanes against `g^k`'s (`112(%rsp)`, `0`, `0`). -/
def l0C : SBool := .not (.cmp .eq .W64 (.load 6 0 8) (.load 0 120 8))
def l8C : SBool := .not (.cmp .eq .W64 (.load 6 8 8) (.lit 0))
def l16C : SBool := .not (.cmp .eq .W64 (.load 6 16 8) (.lit 0))

/-- RAX after the store: the cell's address, its low byte the old state's `linked`. -/
def lkRax : Sym :=
  .bin .merge .W8 (cellOf 5 (.reg .r13))
    (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 1)) (.lit 1) (.lit 0))

/-- The old state not `linked`. -/
def lkC : SBool := .not (.cmp .eq .W8 lkRax (.lit 1))

/-- `S` keeps the registers `rs`. -/
def Keeps (S : SState) (rs : List Reg64) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)

instance (S : SState) (rs : List Reg64) : Decidable (Keeps S rs) := by unfold Keeps; infer_instance

/-- **`g^k` and its home slot** (`4899`, `4956`): no store; RAX `g^k`, RBX `k % 64` (`i`), RCX the
mask, RDX the slot count, RDI the home slot, R8 the tag bit's shift, R9 the tags; R11 the `Mem`. -/
def PowLeaf (i : Sym) (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.mem = [] ∧ S.reg .rax = some (powS i) ∧ S.reg .rbx = some i ∧
    S.reg .rcx = some maskS ∧ S.reg .rdx = some (.load 2 88 8) ∧ S.reg .rdi = some (homeS i) ∧
    S.reg .r8 = some (tagShS i) ∧ S.reg .r9 = some (.load 2 104 8) ∧
    S.reg .r11 = some (.ptr 2 0) ∧ Keeps S [.rsi, .r12, .r13, .r14, .r15]

instance (i : Sym) (S : SState) : Decidable (PowLeaf i S) := by unfold PowLeaf; infer_instance

/-- **At `Index::insert`'s call** (`5050`, `5119`): no store; RDI the index, RSI `g^k`, EDX `k`. -/
def InsLeaf (kS : Sym) (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.mem = [] ∧ S.reg .rdi = some (.ptr 2 72) ∧
    S.reg .rsi = some (.reg .rax) ∧ S.reg .rdx = some kS ∧ S.reg .r11 = some (.ptr 2 0) ∧
    Keeps S [.rax, .rbx, .r12, .r13, .r14, .r15]

instance (kS : Sym) (S : SState) : Decidable (InsLeaf kS S) := by unfold InsLeaf; infer_instance

/-- **A move of the probe** (to the loop, `g^k` found): no store, the registers but `rs` kept. -/
def MoveLeaf (rs : List Reg64) (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.mem = [] ∧ S.reg .r11 = some (.ptr 2 0) ∧
    Keeps S (allRegs.filter fun r ↦ !((Reg64.rsp :: .r11 :: rs).contains r))

instance (rs : List Reg64) (S : SState) : Decidable (MoveLeaf rs S) := by
  unfold MoveLeaf; infer_instance

/-- **`g^k` again and its spill** (`5053`, `5122` to `6836`/`5074`): `g^k` at `1024(%rsp)` and
`112(%rsp)`, `0` at `1032`, `1040`; R13 `a2` (R14's low half); R14, R15 kept. -/
def SpillLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(0, 120, 136), (0, 1032, 1056)] = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) S.mem = some (powS (.reg .rbx), i)) ∧
    (∀ i < 8, findWrite 0 (120 + i) S.mem = some (powS (.reg .rbx), i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) S.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) S.mem = some (.lit 0, i)) ∧
    S.reg .r13 = some (.un .trunc .W32 (.reg .r14)) ∧ Keeps S [.r14, .r15]

instance (S : SState) : Decidable (SpillLeaf S) := by unfold SpillLeaf; infer_instance

/-- **The cell `a2` stored** (`5074`, `5143`): the lanes from `1024(%rsp)`, `1032`, `1040`, the
state `2`, the count untouched; RAX `lkRax`; R13 to R15 kept. -/
def StoreLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(6, 0, 24), (6, 28, 29)] = true ∧
    (∀ i < 8, findWrite 6 (0 + i) S.mem = some (.load 0 1032 8, i)) ∧
    (∀ i < 8, findWrite 6 (8 + i) S.mem = some (.load 0 1040 8, i)) ∧
    (∀ i < 8, findWrite 6 (16 + i) S.mem = some (.load 0 1048 8, i)) ∧
    (∀ i < 4, findWrite 6 (24 + i) S.mem = none) ∧ findWrite 6 28 S.mem = some (.lit 2, 0) ∧
    S.reg .rax = some lkRax ∧ Keeps S [.r13, .r14, .r15]

instance (S : SState) : Decidable (StoreLeaf S) := by unfold StoreLeaf; infer_instance

/-- **At `Mem::spread`'s or `Mem::conflict`'s call** (`5112`, `6775`): RDI the result at
`144(%rsp)`, RSI the `Mem`, EDX `a2`, RCX the word at `1024(%rsp)`. -/
def ErrCallLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rdi = some (.ptr 0 152) ∧ S.reg .rsi = some (.ptr 2 0) ∧
    S.reg .rdx = some (.un .trunc .W32 (.reg .r14)) ∧ S.reg .rcx = some (.ptr 0 1032) ∧
    Keeps S [.r13, .r14, .r15]

instance (S : SState) : Decidable (ErrCallLeaf S) := by unfold ErrCallLeaf; infer_instance

end


/-! ## The facts, decided -/

public theorem pow_leaves : PowLeaf kLoPc w4870.S1 ∧ PowLeaf kLoFp w4926.S1 := by decide +kernel

public theorem panic_leaves : (w4870.S0.reg .rsp = some (.ptr 0 8) ∧
      writesWithin w4870.S0 [(0, 968, 976)] = true) ∧
    (w4926.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin w4926.S0 [(0, 968, 976)] = true) ∧
    (∀ S ∈ [w4899.S1, w4956.S1, w5053.S0, w5122.S0, w5074.S0, w5143.S0],
      S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(0, 968, 976)] = true) := by
  decide +kernel

public theorem ins_leaves : InsLeaf kPc w4899.S0 ∧ InsLeaf kPc w4907.S0 ∧ InsLeaf kFp w4956.S0 ∧
    InsLeaf kFp w4964.S0 := by
  decide +kernel

public theorem move_leaves : MoveLeaf [.rdx, .r8, .r9] w4899.S2 ∧ w4899.S2.reg .rdx = some (.load 2 80 8) ∧
    MoveLeaf [.r8] w4907.S1 ∧ MoveLeaf [.r8, .rdi] w4907.S2 ∧
    w4907.S2.reg .rdi = some (.bin .and .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .rcx)) ∧
    MoveLeaf [.rdx, .r8, .r9] w4956.S2 ∧ w4956.S2.reg .rdx = some (.load 2 80 8) ∧
    MoveLeaf [.r8] w4964.S1 ∧ MoveLeaf [.r8, .rdi] w4964.S2 ∧
    w4964.S2.reg .rdi = some (.bin .and .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .rcx)) ∧
    MoveLeaf [.rsi] w5051.S0 ∧ w5051.S0.reg .rsi = some (.load 2 64 8) ∧
    MoveLeaf [.rsi] w5120.S0 ∧ w5120.S0.reg .rsi = some (.load 2 64 8) := by
  decide +kernel

public theorem spill_leaves : SpillLeaf w5053.S1 ∧ SpillLeaf w5053.S2 ∧ SpillLeaf w5122.S1 ∧
    SpillLeaf w5122.S2 ∧ w5053.S1.reg .rdi = some (.ptr 2 0) ∧
    w5053.S1.reg .rsi = some (.un .trunc .W32 (.reg .r14)) ∧ w5122.S1.reg .rdi = some (.ptr 2 0) ∧
    w5122.S1.reg .rsi = some (.un .trunc .W32 (.reg .r14)) := by
  decide +kernel

public theorem grow_ret_leaves : (w6837.S0.reg .rsp = some (.ptr 0 8) ∧ w6837.S0.mem = [] ∧
      Keeps w6837.S0 [.r13, .r14, .r15]) ∧
    (w6843.S0.reg .rsp = some (.ptr 0 8) ∧ w6843.S0.mem = [] ∧ Keeps w6843.S0 [.r13, .r14, .r15]) := by
  decide +kernel

public theorem store_leaves : StoreLeaf w5074.S1 ∧ StoreLeaf w5074.S2 ∧ StoreLeaf w5143.S1 ∧
    StoreLeaf w5143.S2 ∧ w5074.S1.reg .rsi = some (.ptr 2 0) ∧ w5143.S1.reg .rsi = some (.ptr 2 0) ∧
    ErrCallLeaf w5074.S2 ∧ ErrCallLeaf w5143.S2 := by
  decide +kernel

public theorem conf_leaves : (∀ S ∈ [w5074.S3, w5074.S4, w5074.S5, w5143.S3, w5143.S4, w5143.S5],
    S.mem = [] ∧ ErrCallLeaf S) := by
  decide +kernel

/-- The puts' leaves by kind (`5074`, `5143`: `powKind`), and the returns' by the result's first
word: from `Mem::spread` (`5113`, `5182`) and `Mem::conflict` (`6776`, `6797`). -/
public theorem put_pow_kinds :
    (∀ lv, run code jt [5262, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5074 sPutA2 = some lv →
      putLeaves powKind .r14 5112 6775 lv = true) ∧
    (∀ lv, run code jt [5262, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5143 sPutA2 = some lv →
      putLeaves powKind .r14 5181 6796 lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5113 sNone = some lv →
      okLeaves (.load 0 152 8) lv = true ∧ errLeaves (.load 0 152 8) lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5182 sNone = some lv →
      okLeaves (.load 0 152 8) lv = true ∧ errLeaves (.load 0 152 8) lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6776 sNone = some lv →
      errLeaves (.load 0 152 8) lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6797 sNone = some lv →
      errLeaves (.load 0 152 8) lv = true) := by
  refine ⟨fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_⟩
  · obtain rfl := Option.some.inj (w5074.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w5143.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w5113.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w5182.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w6776.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w6797.symm.trans h); decide +kernel

/-- Back from `GPow::extend` (`6817`, `6827`): at the start (`S0`) R11 the `Mem`, the registers but
R11, RSI and RSP kept, no store; at the panic (`S1`) the panic's slot at `960(%rsp)`. -/
public theorem ret_leaves :
    (w6817.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6817.S0 [] = true ∧
      w6817.S0.reg .r11 = some (.ptr 2 0) ∧
      ∀ r, r ≠ .r11 → r ≠ .rsi → r ≠ .rsp → w6817.S0.reg r = some (.reg r)) ∧
    (w6817.S1.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6817.S1 [(0, 968, 976)] = true) ∧
    (w6827.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6827.S0 [] = true ∧
      w6827.S0.reg .r11 = some (.ptr 2 0) ∧
      ∀ r, r ≠ .r11 → r ≠ .rsi → r ≠ .rsp → w6827.S0.reg r = some (.reg r)) ∧
    (w6827.S1.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6827.S1 [(0, 968, 976)] = true) := by
  refine ⟨⟨?_, ?_, ?_, fun r h1 h2 h3 ↦ ?_⟩, ?_, ⟨?_, ?_, ?_, fun r h1 h2 h3 ↦ ?_⟩, ?_⟩
  all_goals first
    | decide +kernel
    | (cases r <;> first | exact absurd rfl ‹_› | decide +kernel)

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
