module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface

/-!
# `Program::new`'s IV phase: its inner cuts

From `iv` (`.LBB188_134`, directive `L`) to `chunk` (`.LBB188_137`), five calls:

| cut | directive | after | registers |
|---|---|---|---|
| `a1` | `L + 7` | `__rust_alloc(9 + 128 n, 1)` | RAX the block (ghost `73`), RBX `9 + 128 n` (`74`), R13 `128 n` (`55`) |
| `bk` | `L + 9` | the null test | RAX the block's first 9 bytes (region `11`, born, base ghost `73`) |
| `mc` | `L + 19` | `memcpy` of the stacked words | R15 the block (`73`), RBX, RBP the stacked buffer (`31`) |
| `kh` | `L + 23` | `keccak_hash` into `456(%rsp)` | R15 the block's address (`73`), RBP; the IV's words (`60` to `63`) |
| `fr` | `L + 25` | `free` of the block | RBP |
| `a2` | `L + 35` | `__rust_alloc(24 nBlk, 8)` | RAX `bytecode.blocks`' buffer (`65`), RBP; `224(%rsp)` `nBlk` (`64`) |

A null block jumps to `.LBB188_348`, which calls `raw_vec::handle_error` (an allocation failure),
back at `label_348Offset + 4` (`herrRet`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProgramNew ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- `raw_vec::handle_error`'s call at `.LBB188_348` returns (never) here. -/
abbrev herrRet : Nat := label_348Offset + 4

/-- The words the phase keeps: the stacked bytecode's length (`8(%rsp)`), `3 n` (`24(%rsp)`),
its buffer and capacity, `n` (`224(%rsp)`). -/
def kw : List Write :=
  [slotW 8 (.var 40), slotW 24 (.var 41), slotW 152 (.var 31), slotW 224 (.var 30),
    slotW 232 (.var 36)]

/-- After the first `__rust_alloc`: RAX the block (ghost `73`), R14 its alignment. -/
def a1 : Cut2 :=
  mk (label_134Offset + 7) [(.rax, .var 73), (.rbx, .var 74), (.r13, .var 55), (.r14, .lit 1)] kw

/-- The block (region `11`, its first 9 bytes, born). -/
def bk : Cut2 :=
  mk (label_134Offset + 9) [(.rax, .ptr 11 0), (.rbx, .var 74), (.r13, .var 55)] kw
    (extra := [(73, 9)]) (dirty := [(11, 0, 9)]) (born := [11]) (ret := label_134Offset + 19)

/-- After `memcpy`: the block (R15, ghost `73`) holds the tag and the stacked words. -/
def mc : Cut2 :=
  mk (label_134Offset + 19) [(.r15, .var 73), (.rbx, .var 74), (.rbp, .var 31)] kw
    (ret := label_134Offset + 23)

/-- After `keccak_hash`: the IV's words at `456(%rsp)`; the block a value (R15). -/
def kh : Cut2 :=
  mk (label_134Offset + 23) [(.r15, .var 73), (.rbp, .var 31)] (kw ++ ivW)
    (ret := label_134Offset + 25)

/-- After `free`. -/
def fr : Cut2 := mk (label_134Offset + 25) [(.rbp, .var 31)] (kw ++ ivW) (ret := label_134Offset + 35)

/-- After the second `__rust_alloc`: RAX `bytecode.blocks`' buffer (ghost `65`), `224(%rsp)` its
capacity `nBlk n` (`64`), R14 its alignment. -/
def a2 : Cut2 :=
  mk (label_134Offset + 35) [(.rax, .var 65), (.rbp, .var 31), (.r14, .lit 8)]
    ([slotW 8 (.var 40), slotW 24 (.var 41), slotW 152 (.var 31), slotW 224 (.var 64),
      slotW 232 (.var 36)] ++ ivW)

/-- The cuts the IV phase's walks stop at. -/
def ivCuts : List Nat :=
  [label_134Offset + 9, label_134Offset + 19, label_134Offset + 23, label_134Offset + 25,
    label_134Offset + 35, label_137Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
