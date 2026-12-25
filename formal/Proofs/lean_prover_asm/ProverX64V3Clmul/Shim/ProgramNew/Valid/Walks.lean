module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Valid.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `Program::new`'s check: the walks

From `valid0`, the head and each check's cut to the next cuts (`cutsV`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The edges' substitutions -/

/-- The column bases as `valid0`'s walk computes them, in `cols`' order. -/
def colSym : Nat → Sym
  | 0 => .var 31
  | 1 => .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 30) (.lit 8))
  | 2 => .bin .add .W64 (.var 40) (.var 31)
  | 3 => .var 48
  | 4 => .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 30) (.lit 56))
  | 5 => .bin .add .W64 (.var 31) (.bin .shl .W64 (.var 30) (.lit 6))
  | 6 => .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 44) (.lit 8))
  | 7 => .bin .add .W64 (.var 31) (.bin .shl .W64 (.var 43) (.lit 4))
  | 8 => .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 30) (.lit 88))
  | 9 => .bin .add .W64 (.var 31) (.bin .shl .W64 (.var 41) (.lit 5))
  | 10 => .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 30) (.lit 104))
  | 11 => .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 30) (.lit 112))
  | 12 => .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 30) (.lit 120))
  | _ => .lit 0

/-- `valid0`'s edge to the head: `pc` `0`, `15 n`, the column bases, the words' addresses. -/
def σV0 : List (Nat × Sym) :=
  [(80, .lit 0), (81, .bin .add .W64 (.var 43) (.bin .mul .W64 (.var 43) (.lit 2))),
    (82, colSym 1), (83, colSym 2), (84, colSym 4), (85, colSym 5), (86, colSym 6), (87, colSym 7),
    (88, colSym 8), (89, colSym 9), (90, colSym 10), (91, colSym 11), (92, colSym 12)] ++
  (List.range 13).map fun i ↦ (93 + i, colSym i)

/-- The head's edge to the jump: RDI the opcode's index, `ctz` of its word. -/
def σJt : List (Nat × Sym) := [(106, .un .ctz .W64 (.load 14 0 8))]

/-- Word `i`'s address at the next instruction: its column's base plus `8 (pc + 1)`. -/
def nextSym (i : Nat) : Sym :=
  .bin .add .W64 (.var (colG.getD i 0)) (.bin .mul .W64 (.bin .add .W64 (.var 80) (.lit 1)) (.lit 8))

/-- The edge from `.LBB188_118` to the head: `pc + 1`, the words' addresses. -/
def σNext : List (Nat × Sym) :=
  (80, .bin .add .W64 (.var 80) (.lit 1)) :: (List.range 13).map fun i ↦ (93 + i, nextSym i)

/-! ## The walks -/

sym_walk wV0 := run code jumpTargets cutsV valid0.i valid0.S
sym_walk wHead := run code jumpTargets cutsV head.i head.S
sym_walk wJt := run code jumpTargets cutsV jt.i jt.S
sym_walk w102 := run code jumpTargets cutsV (chk label_102Offset).i (chk label_102Offset).S
sym_walk w104 := run code jumpTargets cutsV (chk label_104Offset).i (chk label_104Offset).S
sym_walk w106 := run code jumpTargets cutsV (chk label_106Offset).i (chk label_106Offset).S
sym_walk w118 := run code jumpTargets cutsV (chk label_118Offset).i (chk label_118Offset).S
sym_walk w126 := run code jumpTargets cutsV (chk label_126Offset).i (chk label_126Offset).S
sym_walk w121 := run code jumpTargets cutsV (chk label_121Offset).i (chk label_121Offset).S

/-! ## The edges (each leaf's state checked here, in the walks' module) -/

/-- `valid0`: `n` fails, to `err`. -/
theorem eV0e : edgeOk2 [] valid0 err 11 wV0.S0 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- `valid0` to the head. -/
theorem eV0h : edgeOk2 σV0 valid0 head 11 wV0.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- The head to `err`. -/
theorem eHe1 : edgeOk2 [] head err 11 wHead.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- The head to `err`. -/
theorem eHe3 : edgeOk2 [] head err 11 wHead.S3 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- The head to `err`. -/
theorem eHe5 : edgeOk2 [] head err 11 wHead.S5 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- The head to `err`. -/
theorem eHe7 : edgeOk2 [] head err 11 wHead.S7 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- The head to `err`. -/
theorem eHe8 : edgeOk2 [] head err 11 wHead.S8 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- The head to the jump. -/
theorem eHj : edgeOk2 σJt head jt 24 wHead.S8 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- The jump to the arms. -/
theorem eJt : ∀ t < 6, edgeOk2 [] jt (chk (armIdx.getD t 0)) 24 wJt.S0 [(0, 0, fsz)] = true := by
  decide +kernel

/-- .LBB188_102 to `err`. -/
theorem e102e : edgeOk2 [] (chk label_102Offset) err 11 w102.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_102 to .LBB188_104. -/
theorem e102n : edgeOk2 [] (chk label_102Offset) (chk label_104Offset) 24 w102.S1
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_104 to `err`. -/
theorem e104e : edgeOk2 [] (chk label_104Offset) err 11 w104.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_104 to .LBB188_106. -/
theorem e104n : edgeOk2 [] (chk label_104Offset) (chk label_106Offset) 24 w104.S1
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_106 to `err`. -/
theorem e106e1 : edgeOk2 [] (chk label_106Offset) err 11 w106.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_106 to `err`. -/
theorem e106e3 : edgeOk2 [] (chk label_106Offset) err 11 w106.S3 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_106 to `err`. -/
theorem e106e5 : edgeOk2 [] (chk label_106Offset) err 11 w106.S5 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_106 to `err`. -/
theorem e106e7 : edgeOk2 [] (chk label_106Offset) err 11 w106.S7 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_106 to `err`. -/
theorem e106e9 : edgeOk2 [] (chk label_106Offset) err 11 w106.S9 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_106 to `err`. -/
theorem e106e11 : edgeOk2 [] (chk label_106Offset) err 11 w106.S11 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_106 to .LBB188_118. -/
theorem e106n : edgeOk2 [] (chk label_106Offset) (chk label_118Offset) 24 w106.S11
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_126 to `err`. -/
theorem e126e2 : edgeOk2 [] (chk label_126Offset) err 11 w126.S2 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_126 to `err`. -/
theorem e126e3 : edgeOk2 [] (chk label_126Offset) err 11 w126.S3 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_126 to `err`. -/
theorem e126e4 : edgeOk2 [] (chk label_126Offset) err 11 w126.S4 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_126 to .LBB188_106. -/
theorem e126n2 : edgeOk2 [] (chk label_126Offset) (chk label_106Offset) 24 w126.S2
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_126 to .LBB188_106. -/
theorem e126n4 : edgeOk2 [] (chk label_126Offset) (chk label_106Offset) 24 w126.S4
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_121 to `err`. -/
theorem e121e1 : edgeOk2 [] (chk label_121Offset) err 11 w121.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_121 to `err`. -/
theorem e121e2 : edgeOk2 [] (chk label_121Offset) err 11 w121.S2 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_121 to `err`. -/
theorem e121e3 : edgeOk2 [] (chk label_121Offset) err 11 w121.S3 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_121 to `err`. -/
theorem e121e4 : edgeOk2 [] (chk label_121Offset) err 11 w121.S4 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_121 to .LBB188_118. -/
theorem e121n : edgeOk2 [] (chk label_121Offset) (chk label_118Offset) 24 w121.S4
    [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_118 to `err`. -/
theorem e118e : edgeOk2 [] (chk label_118Offset) err 11 w118.S1 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_118 to the head at the next instruction. -/
theorem e118h : edgeOk2 σNext (chk label_118Offset) head 11 w118.S2 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

/-- .LBB188_118 to the IV. -/
theorem e118i : edgeOk2 [] (chk label_118Offset) iv 11 w118.S2 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
