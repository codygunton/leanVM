module

public import ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks of its two copies with `memcpy`

If a pass does not stream, a task writes each line of 64 bytes with a call of `memcpy`. The code has this copy twice, as
it has the streamed one: from the scratch (`copyA`, 1427 to 1454), and from the stage (`copyB`, 1488 to 1515). `Copy`
names what differs: the registers of the two addresses and of the words left, the frame's slots, the cuts.

- `wCAo`, `wCBo`: the head of a row, which saves the row in the frame. Region `0` is the frame.
- `wCAi`, `wCBi`: from a line to the call of `memcpy`. Region `1` is its GOT slot.
- `wCAr`, `wCBr`: from the call's return to the next line, or to the row's end.
- `wCAe`, `wCBe`: from the row's end to the next row, or to the end of the block (976). Region `0` is the frame.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- **One of the two copies**: the registers of the line's address in the window, of its address in the group, and of
the words left; the frame's slots of the words left, of the row's two addresses, of a row's 64 words, of the row's
stride in bytes; the cuts. -/
structure Copy where
  dR : Reg64
  sR : Reg64
  lR : Reg64
  oL : Nat
  oD : Nat
  oS : Nat
  oW : Nat
  oI : Nat
  head : Nat
  line : Nat
  ret : Nat
  done : Nat

/-- The copy from the scratch. -/
def copyA : Copy := ⟨.rbx, .r13, .r8, 24, 40, 48, 96, 136, 1427, 1433, 1439, 1443⟩

/-- The copy from the stage. -/
def copyB : Copy := ⟨.r13, .rbx, .r9, 40, 48, 96, 136, 24, 1488, 1494, 1501, 1505⟩

/-- The jumps of the two copies, each with its target. -/
def jtC : List (Nat × Nat) := [(1442, 1433), (1453, 1427), (1454, 976), (1504, 1494), (1514, 1488), (1515, 976)]

/-- The cuts of the two copies. -/
def cutsC : List Nat := [976, 1427, 1433, 1443, 1488, 1494, 1505]

/-- The state at the head of a row. -/
def sHeadC : SState := initRo [] [520] [(.rsp, .ptr 0 8)]

/-- The state at a line. -/
def sLineC : SState := initRo [1] [520, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memcpy", 1)]

sym_walk wCAo := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1427 sHeadC

sym_walk wCAi := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1433 sLineC

sym_walk wCAr := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1439 (initRo [] [])

sym_walk wCAe := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1443 sRowB

sym_walk wCBo := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1488 sHeadC

sym_walk wCBi := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1494 sLineC

sym_walk wCBr := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1501 (initRo [] [])

sym_walk wCBe := run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC 1505 sRowB

/-- A line is not the row's last: R12's words are at most the words left in R15. -/
def cLineC : SBool := .or (.cmp .ult .W64 (.reg .r12) (.reg .r15)) (.cmp .eq .W64 (.reg .r12) (.reg .r15))

/-- The words left after a row. -/
def leftC (c : Copy) : Sym := .bin .sub .W64 (.load 0 c.oL 8) (.load 0 128 8)

/-- A row is not the last. -/
def cRowC (c : Copy) : SBool :=
  .or (.cmp .ult .W64 (.load 0 128 8) (leftC c)) (.cmp .eq .W64 (.load 0 128 8) (leftC c))

/-- **A leaf of a row's head**: the row saved in the frame, its words in R15. -/
def headOkC (c : Copy) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 8)) && decide (S.reg .r15 = some (.load 0 c.oW 8)) &&
    ProverX64V3Clmul.Runtime.wroteAt 0 c.oL 8 (.reg c.lR) S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 c.oD 8 (.reg c.dR) S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 c.oS 8 (.reg c.sR) S.mem && keepsRegs [.rsp, .r15] S &&
    ProverX64V3Clmul.Trace.writesIn [0] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(c.oL, c.oL + 8), (c.oD, c.oD + 8), (c.oS, c.oS + 8)] S.mem

/-- **The call of `memcpy`**: its arguments, and the words left after this line in R15. -/
def callOkC (c : Copy) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 0)) && decide (S.reg .rdi = some (.reg c.dR)) &&
    decide (S.reg .rsi = some (.reg c.sR)) && decide (S.reg .rdx = some (.reg .r14)) &&
    decide (S.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.reg .r12))) &&
    keepsRegs [.rsp, .rdi, .rsi, .rdx, .r15] S && ProverX64V3Clmul.Trace.writesIn [0] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 520 [(0, 8)] S.mem

/-- **A leaf after the call**: the next line's two addresses. -/
def retOkC (c : Copy) (S : SState) : Bool :=
  decide (S.reg c.dR = some (.bin .add .W64 (.reg .rbp) (.reg c.dR))) &&
    decide (S.reg c.sR = some (.bin .add .W64 (.reg .r14) (.reg c.sR))) && keepsRegs [c.dR, c.sR] S &&
    ProverX64V3Clmul.Trace.writesIn [] S

/-- **A leaf of a row's end**: the next row's two addresses, the words left, the pass in R15. -/
def rowOkC (c : Copy) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 8)) && decide (S.reg .r15 = some (.load 0 32 8)) &&
    decide (S.reg c.lR = some (leftC c)) &&
    decide (S.reg c.dR = some (.bin .add .W64 (.load 0 c.oI 8) (.load 0 c.oD 8))) &&
    decide (S.reg c.sR = some (.bin .add .W64 (.load 0 120 8) (.load 0 c.oS 8))) &&
    keepsRegs [.rsp, .r15, c.lR, c.dR, c.sR, .rdi, .r8, .r11] S && ProverX64V3Clmul.Trace.writesIn [] S

/-- **What the proofs take of a copy's code**: its four walks. -/
structure CopyCode (c : Copy) : Prop where
  either : c = copyA ∨ c = copyB
  head : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC c.head sHeadC = some [⟨[], S, .at c.line⟩] ∧
    headOkC c S = true
  call : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC c.line sLineC =
    some [⟨[], S, .callAt (.load 1 0 8) c.ret⟩] ∧ callOkC c S = true
  back : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC c.ret (initRo [] []) =
    some [⟨[(cLineC, true)], S, .at c.line⟩, ⟨[(cLineC, false)], S, .at c.done⟩] ∧ retOkC c S = true
  row : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtC cutsC c.done sRowB =
    some [⟨[(cRowC c, true)], S, .at c.head⟩, ⟨[(cRowC c, false)], S, .at 976⟩] ∧ rowOkC c S = true

end

public section

theorem codeA : CopyCode copyA where
  either := .inl rfl
  head := ⟨wCAo.S0, wCAo, by decide +kernel⟩
  call := ⟨wCAi.S0, wCAi, by decide +kernel⟩
  back := ⟨wCAr.S0, wCAr, by decide +kernel⟩
  row := ⟨wCAe.S0, wCAe, by decide +kernel⟩

theorem codeB : CopyCode copyB where
  either := .inr rfl
  head := ⟨wCBo.S0, wCBo, by decide +kernel⟩
  call := ⟨wCBi.S0, wCBi, by decide +kernel⟩
  back := ⟨wCBr.S0, wCBr, by decide +kernel⟩
  row := ⟨wCBe.S0, wCBe, by decide +kernel⟩

end

end ProverX64V3Clmul.Ntt.GatheredRun
