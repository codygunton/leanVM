module

public import ProverX64V3Clmul.Pool.AtValue.States
public meta import ProverX64V3Clmul.Pool.AtValue.States
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `AtInstance::value`'s trampoline: its walks (x86-64)

- `wEntry`, from the entry: the six pushes, `stop` to the frame, the call of `__tls_get_addr`;
- `wHead`, after it: the worker's chunk of the slots, empty to a panic (its call); the slot's tag,
  `1` (`Some`) kept, else the slot made `Some(0)`; `start ≥ stop` to the epilogue (`L12`, `125`),
  else the captures read and a task's head (`L6`, `60`);
- `wTask`, from a task's head: the task's steps `[i·chunk, (i + 1)·chunk)`, empty to its end
  (`L11`, `56`), else a step's head (`L8`, `76`);
- `wStep`, from a step's head: `t` past `eq` or `sums` to a panic, else `eq[t]·sums[t][0]` added
  into the accumulator (the registers and the slot), then the next step's head or the task's end;
- `wEnd`, from a task's end: the claim's last task to the epilogue, else the next task's head;
- `wExit`: the pops and the `ret`;
- `wP135`, `wP139`: the panics' calls.
-/

namespace ProverX64V3Clmul.Pool.AtValue

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1
open ProverAsm.Runtime (mleTlsIndex)

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wHead := run code (jumpTable code) cuts 14 backS
sym_walk wTask := run code (jumpTable code) cuts 60 taskS
sym_walk wEnd := run code (jumpTable code) cuts 56 frameS
sym_walk wStep := run code (jumpTable code) cuts 76 stepS
sym_walk wExit := run code (jumpTable code) cuts 125 frameS
sym_walk wP135 := run code (jumpTable code) cuts 135 frameS
sym_walk wP139 := run code (jumpTable code) cuts 139 frameS

@[expose] public section

/-- The label of `panic_bounds_check`. -/
def panicBounds : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

/-- `WORKER_ID · width` and the worker's chunk of the slots, `min (len - WORKER_ID · width) width`. -/
def prodS : Sym := .bin .mul .W64 (.load 3 0 8) (.load 2 8 8)

def minS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) prodS) (.load 2 8 8))) (.load 2 8 8)
    (.bin .sub .W64 (.load 2 16 8) prodS)

/-- The worker's chunk of the slots is empty. -/
def cW0 : SBool := .cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)

/-- The slot's tag's low 32 bits are not `1`. -/
def cTagNe : SBool := .not (.cmp .eq .W32 (.load 8 0 4) (.lit 1))

/-- `start < stop` (the frame's word at code offset `8`). -/
def cLt : SBool := .cmp .ult .W64 (.reg .r14) (.load 0 16 8)

/-- `24 · chunk`, as `lea (, %rdx, 8)` and `lea (%rax, %rax, 2)` compute it from the word `chunk`
(region 7). -/
def c24 : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.load 7 0 8) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.load 7 0 8) (.lit 8)) (.lit 2))

/-- The frame's word at code offset `0`: the slot's address plus `8`. -/
def slot8 : Sym := .bin .add .W64 slotA (.lit 8)

/-- The writes of a slot made `Some(0)`: its tag `1`, its 48 bytes of accumulator `0`. -/
def initMem : List Write :=
  [⟨8, 48, 8, .lit 0⟩, ⟨8, 40, 8, .lit 0⟩, ⟨8, 32, 8, .lit 0⟩, ⟨8, 24, 8, .lit 0⟩,
    ⟨8, 16, 8, .lit 0⟩, ⟨8, 8, 8, .lit 0⟩, ⟨0, 8, 8, slot8⟩, ⟨8, 0, 8, .lit 1⟩]

/-- The task's steps are empty: `i·chunk ≥ (i + 1)·chunk`. -/
def cEmpty : SBool :=
  .not (.cmp .ult .W64 (.bin .mul .W64 (.reg .r14) (.reg .rdx))
    (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.reg .rdx)))

/-- The claim's last task: `i + 1 = stop`. -/
def cLast : SBool := .cmp .eq .W64 (.reg .r14) (.load 0 16 8)

/-- `t` past `eq`'s length (RSI), past `sums`' (the `AtInstance`'s word at offset 16). -/
def cE : SBool := .not (.cmp .ult .W64 (.reg .rdi) (.reg .rsi))

def cS : SBool := .not (.cmp .ult .W64 (.reg .rdi) (.load 1 8 8))

/-- More steps in the task: `r9 - 1 ≠ 0`. -/
def cMore : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r9) (.lit 1)) (.lit 0))

/-- `eq[t]`'s and `sums[t]`'s coefficients. -/
def eA (j : Nat) : Sym := .load 2 (8 * j) 8

def sB (j : Nat) : Sym := .load 3 (8 * j) 8

/-- An `xor`, a carry-less product's low and high words. -/
def xS (a b : Sym) : Sym := .bin .xor .W64 a b

def clS (a b : Sym) : Sym := .bin .clmul .W64 a b

def chS (a b : Sym) : Sym := .bin .clmulhi .W64 a b

/-- The accumulator's six lanes after a step, as the walk leaves them: R12, R10, then XMM0's four
lanes over its atoms. -/
def acc0S : Sym :=
  xS (.reg .r12) (xS (clS (eA 2) (sB 2)) (xS (clS (eA 1) (sB 1))
    (xS (clS (eA 0) (sB 0)) (clS (xS (eA 1) (eA 2)) (xS (sB 2) (sB 1))))))

def acc1S : Sym :=
  xS (.reg .r10) (xS (chS (eA 2) (sB 2)) (xS (chS (eA 1) (sB 1))
    (xS (chS (eA 0) (sB 0)) (chS (xS (eA 1) (eA 2)) (xS (sB 2) (sB 1))))))

def acc2S : Sym :=
  xS (xS (clS (xS (eA 0) (eA 1)) (xS (sB 1) (sB 0)))
    (xS (clS (eA 0) (sB 0)) (clS (xS (eA 1) (eA 2)) (xS (sB 2) (sB 1))))) (.vreg .mm0 0)

def acc3S : Sym :=
  xS (xS (chS (xS (eA 0) (eA 1)) (xS (sB 1) (sB 0)))
    (xS (chS (eA 0) (sB 0)) (chS (xS (eA 1) (eA 2)) (xS (sB 2) (sB 1))))) (.vreg .mm0 1)

def acc4S : Sym :=
  xS (xS (xS (clS (eA 0) (sB 0)) (clS (eA 1) (sB 1))) (clS (xS (eA 0) (eA 2)) (xS (sB 2) (sB 0))))
    (.vreg .mm0 2)

def acc5S : Sym :=
  xS (xS (xS (chS (eA 0) (sB 0)) (chS (eA 1) (sB 1))) (chS (xS (eA 0) (eA 2)) (xS (sB 2) (sB 0))))
    (.vreg .mm0 3)

/-- A step's writes: the accumulator's six lanes to the slot (region 4) from offset `8`. -/
def stepMem : List Write :=
  [⟨4, 48, 8, acc5S⟩, ⟨4, 40, 8, acc4S⟩, ⟨4, 32, 8, acc3S⟩, ⟨4, 24, 8, acc2S⟩, ⟨4, 16, 8, acc1S⟩,
    ⟨4, 8, 8, acc0S⟩]

/-- The entry's writes: the return address of `__tls_get_addr`'s call, `stop`, the pushes. -/
def entryMem : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .reg .rdx⟩, ⟨0, 32, 8, .reg .rbx⟩, ⟨0, 40, 8, .reg .r12⟩,
    ⟨0, 48, 8, .reg .r13⟩, ⟨0, 56, 8, .reg .r14⟩, ⟨0, 64, 8, .reg .r15⟩, ⟨0, 72, 8, .reg .rbp⟩]

end

public section

theorem wEntry_eq : run code (jumpTable code) cuts 0 entryS =
    some [⟨[], wEntry.S0, .call "__tls_get_addr@PLT" 14⟩] := by
  rw [wEntry]

theorem wEntry_S0 : wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.reg .rbx = some (.load 1 0 8) ∧
    wEntry.S0.reg .rdi = some (.label mleTlsIndex) ∧ wEntry.S0.reg .r14 = some (.reg .rsi) ∧
    wEntry.S0.reg .r15 = some (.ptr 1 0) ∧ keepsAll wEntry.S0 [.rbp, .r12, .r13] = true ∧
    wEntry.S0.mem = entryMem := by
  heavy_decide

theorem wHead_eq : run code (jumpTable code) cuts 14 backS = some
    [⟨[(cW0, true)], wHead.S0, .call panicBounds 149⟩,
     ⟨[(.not cLt, true), (cTagNe, true), (cW0, false)], wHead.S1, .at 125⟩,
     ⟨[(.not cLt, false), (cTagNe, true), (cW0, false)], wHead.S2, .at 60⟩,
     ⟨[(cLt, true), (cTagNe, false), (cW0, false)], wHead.S3, .at 60⟩,
     ⟨[(cLt, false), (cTagNe, false), (cW0, false)], wHead.S4, .at 125⟩] := by
  rw [wHead]; rfl

/-- A slot made `Some(0)`, at a task's head. -/
theorem wHead_S2 : wHead.S2.reg .rsp = some (.ptr 0 8) ∧ wHead.S2.reg .rcx = some slotA ∧
    wHead.S2.reg .rdx = some (.load 7 0 8) ∧ wHead.S2.reg .r8 = some (.load 5 0 8) ∧
    wHead.S2.reg .r10 = some (.lit 0) ∧ wHead.S2.reg .r11 = some (.bin .mul .W64 c24 (.reg .r14)) ∧
    wHead.S2.reg .r14 = some (.reg .r14) ∧ wHead.S2.mem = ⟨0, 24, 8, c24⟩ :: initMem ∧
    wHead.S2.vreg .mm0 = some [.lit 0, .lit 0, .lit 0, .lit 0] := by
  heavy_decide

/-- A slot that holds `Some`, at a task's head. -/
theorem wHead_S3 : wHead.S3.reg .rsp = some (.ptr 0 8) ∧ wHead.S3.reg .rcx = some slotA ∧
    wHead.S3.reg .rdx = some (.load 7 0 8) ∧ wHead.S3.reg .r8 = some (.load 5 0 8) ∧
    wHead.S3.reg .r10 = some (.load 8 16 8) ∧
    wHead.S3.reg .r11 = some (.bin .mul .W64 c24 (.reg .r14)) ∧
    wHead.S3.reg .r14 = some (.reg .r14) ∧ wHead.S3.mem = [⟨0, 24, 8, c24⟩, ⟨0, 8, 8, slot8⟩] ∧
    wHead.S3.vreg .mm0 = some [.load 8 24 8, .load 8 32 8, .load 8 40 8, .load 8 48 8] := by
  heavy_decide

theorem wTask_eq : run code (jumpTable code) cuts 60 taskS = some
    [⟨[(cEmpty, true)], wTask.S0, .at 56⟩, ⟨[(cEmpty, false)], wTask.S1, .at 76⟩] := by
  rw [wTask]; rfl

/-- An empty task, at its end. -/
theorem wTask_S0 : wTask.S0.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    wTask.S0.reg .rsp = some (.ptr 0 8) ∧ wTask.S0.reg .rcx = some (.ptr 2 0) ∧
    wTask.S0.reg .r8 = some (.ptr 1 0) ∧ keepsAll wTask.S0 [.rdx, .r10, .r11] = true ∧
    wTask.S0.mem = [] ∧ wTask.S0.vreg .mm0 = some x0L := by
  heavy_decide

/-- A task's first step's head. -/
theorem wTask_S1 : wTask.S1.reg .rsi = some (.load 1 16 8) ∧
    wTask.S1.reg .rdi = some (.bin .mul .W64 (.reg .r14) (.reg .rdx)) ∧
    wTask.S1.reg .rbp = some (.load 1 24 8) ∧ wTask.S1.reg .r9 = some (.reg .rdx) ∧
    wTask.S1.reg .r12 = some (.load 2 8 8) ∧ wTask.S1.reg .r13 = some (.load 1 8 8) ∧
    wTask.S1.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    wTask.S1.reg .r15 = some (.reg .r11) ∧
    wTask.S1.reg .rsp = some (.ptr 0 8) ∧ wTask.S1.reg .rcx = some (.ptr 2 0) ∧
    wTask.S1.reg .r8 = some (.ptr 1 0) ∧ wTask.S1.reg .rax = some (.load 0 8 8) ∧
    keepsAll wTask.S1 [.rdx, .r10, .r11] = true ∧ wTask.S1.mem = [] ∧
    wTask.S1.vreg .mm0 = some x0L := by
  heavy_decide

theorem wEnd_eq : run code (jumpTable code) cuts 56 frameS = some
    [⟨[(cLast, true)], wEnd.S0, .at 125⟩, ⟨[(cLast, false)], wEnd.S0, .at 60⟩] := by
  rw [wEnd]; rfl

theorem wEnd_S0 : wEnd.S0.reg .r11 = some (.bin .add .W64 (.load 0 24 8) (.reg .r11)) ∧
    wEnd.S0.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wEnd.S0 [.rcx, .rdx, .r8, .r10, .r14] = true ∧ wEnd.S0.mem = [] ∧
    wEnd.S0.vreg .mm0 = some x0L := by
  heavy_decide

theorem wStep_eq : run code (jumpTable code) cuts 76 stepS = some
    [⟨[(cE, true)], wStep.S0, .at 135⟩, ⟨[(cS, true), (cE, false)], wStep.S1, .at 139⟩,
     ⟨[(cMore, true), (cS, false), (cE, false)], wStep.S2, .at 76⟩,
     ⟨[(cMore, false), (cS, false), (cE, false)], wStep.S2, .at 56⟩] := by
  rw [wStep]; rfl

theorem wStep_S2 : wStep.S2.reg .rdi = some (.bin .add .W64 (.reg .rdi) (.lit 1)) ∧
    wStep.S2.reg .r9 = some (.bin .sub .W64 (.reg .r9) (.lit 1)) ∧
    wStep.S2.reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) ∧
    wStep.S2.reg .rsp = some (.ptr 0 8) ∧ wStep.S2.reg .rcx = some (.ptr 4 0) ∧
    wStep.S2.reg .rbp = some (.ptr 1 (-8)) ∧
    keepsAll wStep.S2 [.rdx, .rsi, .r8, .r11, .r13, .r14] = true := by
  heavy_decide

theorem wStep_S2r : wStep.S2.reg .r12 = some acc0S ∧ wStep.S2.reg .r10 = some acc1S := by
  heavy_decide

theorem wStep_S2m : wStep.S2.mem = stepMem := by
  heavy_decide

theorem wStep_S2v : wStep.S2.vreg .mm0 = some [acc2S, acc3S, acc4S, acc5S] := by
  heavy_decide

theorem wExit_eq : run code (jumpTable code) cuts 125 frameS =
    some [⟨[], wExit.S0, .ret (.load 0 80 8)⟩] := by
  rw [wExit]

theorem wExit_S0 : wExit.S0.reg .rsp = some (.ptr 0 88) ∧ wExit.S0.reg .rbx = some (.load 0 32 8) ∧
    wExit.S0.reg .r12 = some (.load 0 40 8) ∧ wExit.S0.reg .r13 = some (.load 0 48 8) ∧
    wExit.S0.reg .r14 = some (.load 0 56 8) ∧ wExit.S0.reg .r15 = some (.load 0 64 8) ∧
    wExit.S0.reg .rbp = some (.load 0 72 8) ∧ wExit.S0.mem = [] := by
  heavy_decide

theorem wP135_eq : ∃ S, run code (jumpTable code) cuts 135 frameS =
    some [⟨[], S, .call panicBounds 139⟩] := ⟨_, by rw [wP135]; rfl⟩

theorem wP139_eq : ∃ S, run code (jumpTable code) cuts 139 frameS =
    some [⟨[], S, .call panicBounds 144⟩] := ⟨_, by rw [wP139]; rfl⟩

end

end ProverX64V3Clmul.Pool.AtValue
