module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface
public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Model

/-!
# `Program::new`'s check (P2): its cuts and their facts

`is_valid_encoding_of_a_leanisa_program` inlined at `.LBB188_90`: `n` a power of two at most `2^30`
(`valid0`'s walk), then for each instruction `pc` the words of its slots `s · n + pc` the check
reads, from the loop's head `.LBB188_92` through `.LJTI188_1` on the opcode's index to the arms.

**The loop's cuts** (`loopCut`) share the registers `headRegs`: R12 `pc` (ghost `80`), RAX `15 n`
(`81`), RBP `3 n` (`41`) and the column bases, the addresses of the slots' first words (`colG`:
`g 31` the buffer, `82` to `92`, `g 48` the buffer plus `24 n`); `48(%rsp)` holds column `10`'s
base and `104(%rsp)` column `2`'s (`headW`). The words of instruction `pc` the check reads are
the regions `11` to `23` (base ghosts `93` to `105`, born, read-only), placed by the aliases
`colG s + 8 pc` (`elemAl`).

| cut | label | the check left (`rest`) |
|---|---|---|
| `head` | `.LBB188_92` | the whole instruction |
| `jt` | `.LBB188_92 + 31` | the jump through `.LJTI188_1` on the opcode's index |
| `chk 102` | `.LBB188_102` (`XOR`, `MUL`, `JUMP`) | slots `7` to `15` zero |
| `chk 104` | `.LBB188_104` (`SET`) | slots `8` to `15` zero |
| `chk 106` | `.LBB188_106` | slots `9` to `15` zero |
| `chk 118` | `.LBB188_118` | slot `15` zero |
| `chk 126` | `.LBB188_126` (`DEREF`) | the flags, slots `9` to `15` zero |
| `chk 121` | `.LBB188_121` (`KECCAK`) | the flag word, slot `15` zero |
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew
open ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The slots the check reads, in the order of their regions. -/
def cols : List Nat := [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The ghosts of the column bases, in `cols`' order. -/
def colG : List Nat := [31, 82, 83, 48, 84, 85, 86, 87, 88, 89, 90, 91, 92]

/-- The words of instruction `pc` the check reads: regions `11` to `23`, 8 bytes each. -/
def elemRs : List (Nat × Nat) := (List.range 13).map fun i ↦ (93 + i, 8)

/-- The regions of the words, born and read-only. -/
def elemIdx : List Nat := (List.range 13).map (11 + ·)

/-- The words' addresses: column base plus `8 pc`. -/
def elemAl : List (Sym × Nat × Int) :=
  (List.range 13).map fun i ↦
    (.bin .add .W64 (.var (colG.getD i 0)) (.bin .mul .W64 (.var 80) (.lit 8)), 11 + i, 0)

/-- The loop's registers. -/
def headRegs : List (Reg64 × Sym) :=
  [(.r12, .var 80), (.rax, .var 81), (.rbp, .var 41), (.r13, .var 82), (.r14, .var 84),
    (.rbx, .var 85), (.r15, .var 86), (.r10, .var 88), (.r9, .var 89), (.r8, .var 90),
    (.rsi, .var 91), (.rdx, .var 92)]

/-- The loop's words: `encW` but `48(%rsp)`, column `10`'s base, and `104(%rsp)`, column `2`'s. -/
def headW : List Write := encW.set 3 (slotW 48 (.var 87)) ++ [slotW 104 (.var 83)]

/-- A cut of the loop at directive `i`, with the registers `regs` besides and the bounds `bd`. -/
def loopCut (i : Nat) (regs : List (Reg64 × Sym) := []) (bd : List (Sym × Nat) := []) : Cut2 :=
  mk i (headRegs ++ regs) headW (extra := elemRs) (aliases := elemAl) (bounds := bd)
    (ro := elemIdx) (born := elemIdx)

/-- **The loop's head** (`.LBB188_92`). -/
def head : Cut2 := loopCut label_92Offset

/-- **The jump through `.LJTI188_1`** (`leaq .LJTI188_1(%rip), %rcx`): RDI the opcode's index
(ghost `106`), below `6`. -/
def jt : Cut2 := loopCut (label_92Offset + 31) [(.rdi, .var 106)] [(.var 106, 6)]

/-- The checks' cuts: the arms of `.LJTI188_1` and the blocks where they join. -/
def chk (i : Nat) : Cut2 := loopCut i

/-- The arms of `.LJTI188_1`, by the opcode's index. -/
def armIdx : List Nat :=
  [label_102Offset, label_102Offset, label_104Offset, label_126Offset, label_102Offset,
    label_121Offset]

/-- The cuts the walks stop at: the head, the checks' cuts, the failure, the IV, the panics'
blocks. -/
def cutsV : List Nat :=
  [label_92Offset, label_92Offset + 31, label_102Offset, label_104Offset, label_106Offset, label_118Offset,
    label_121Offset, label_126Offset, label_132Offset, label_134Offset, label_340Offset,
    label_341Offset]

/-! ## The facts -/

/-- Word `s` of instruction `pc` in the stacked bytecode. -/
def word (prog : List ProverAsm.Model.Execute.Op) (s pc : Nat) : Nat :=
  (stackedOf prog).getD (s * prog.length + pc) 0

/-- A `DEREF`'s flags: `(0, 0)`, `(1, 0)` or `(0, 1)`. -/
def derefOk (v : Nat → Nat) : Bool :=
  (v 7, v 8) == (0, 0) || (v 7, v 8) == (1, 0) || (v 7, v 8) == (0, 1)

/-- The check left at `.LBB188_102`. -/
def rest102 (v : Nat → Nat) : Bool := zeroFrom v 7
/-- The check left at `.LBB188_104`. -/
def rest104 (v : Nat → Nat) : Bool := zeroFrom v 8
/-- The check left at `.LBB188_106`. -/
def rest106 (v : Nat → Nat) : Bool := zeroFrom v 9
/-- The check left at `.LBB188_118`. -/
def rest118 (v : Nat → Nat) : Bool := v 15 == 0
/-- The check left at `.LBB188_126`. -/
def rest126 (v : Nat → Nat) : Bool := derefOk v && zeroFrom v 9
/-- The check left at `.LBB188_121`. -/
def rest121 (v : Nat → Nat) : Bool :=
  ProverAsm.Model.Shim.keccakFlagsAreValid (v 14) && v 15 == 0

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The loop at instruction `pc`**: `valid0`'s facts; `n` a power of two at most `2^30`; ghost
`80` `pc`, `81` `15 n`; the column bases and the words' addresses; the instructions before `pc`
valid. -/
def PLoop (pc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PValid0 rt r g d ∧ r.prog.length.isPowerOfTwo ∧ r.prog.length ≤ 2 ^ 30 ∧ pc < r.prog.length ∧
    g 80 = BitVec.ofNat 64 pc ∧ g 81 = BitVec.ofNat 64 (15 * r.prog.length) ∧
    (∀ i < 13, g (colG.getD i 0) = g 31 + BitVec.ofNat 64 (8 * (cols.getD i 0 * r.prog.length))) ∧
    (∀ i < 13, g (93 + i) = g (colG.getD i 0) + g 80 * 8#64) ∧
    ∀ p < pc, asmValid (word r.prog · p)

/-- **At a check's cut**: the loop's facts, the instruction valid exactly when `rest` holds. -/
def PChk (rest : (Nat → Nat) → Bool) (pc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLoop rt r pc g d ∧ asmValid (word r.prog · pc) = rest (word r.prog · pc)

/-- **At the jump, opcode index `t`**: the loop's facts; slots `0` to `2` of instruction `pc`
zero, slot `3` `2^t`, ghost `106` `t`. -/
def PJt (pc t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLoop rt r pc g d ∧ t < 6 ∧ g 106 = BitVec.ofNat 64 t ∧ word r.prog 0 pc = 0 ∧
    word r.prog 1 pc = 0 ∧ word r.prog 2 pc = 0 ∧ word r.prog 3 pc = 2 ^ t

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
