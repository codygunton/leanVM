module

public import ProverAsm.Bus.X64.Table.E.Cuts

/-!
# `table_sumcheck::prove`: what the tables' loop keeps across `expand`

`Table::message`'s expansion of a table (`X`, from `.LBB336_238`, directive 1666) runs inside the
tables' loop of a round (`M`). The words and registers below are the loop's, set by `M` before the
expansion and read by `M` after it (`.LBB336_299` on, `.LBB336_206`, `.LBB336_202`): `X`'s cuts carry
them unchanged (`keepW i`, `keepR i` for table `i`), over ghosts below 100 (`X`'s own are 100 to
139), and the tables' buffer as their first own region (`keepRs`: region 23, after `IN_TASK`'s byte,
ghost 28, the six 224-byte records), which `X`'s walks never touch.

Ghosts (beyond `E`'s and the rounds' head's): 50 `m = n - 1 - j`; 51 to 56 the round's message
`msg`, three limbs each of its two coefficients, as the loop accumulates them (`384`, `480` and
`1664(%rsp)`); 58 to 60 `zeta[m]`'s limbs;
61 `lin`'s length (its splat's capacity and length); 62 the splat's buffer; 63 the groups' count
(their splats' `Vec`'s capacity and length); 64 that `Vec`'s buffer; 65 `zeta[m]`'s address
(`zeta + 24 m`); 66 `(j - n - 1) & 63` as the code keeps it; 67 `3 m`; 68 `half = 2^m`.

The local area's words (region 9, offsets of `(%rsp)`): `m` at 680, `zeta[m]`'s address at 536 and
its limbs at 2480, 2488 and 1120, 1312; `k`'s third limb at 224, `claim`'s at 256; `j` at 1928;
1944, 576; `half` at 152 and 1008; the message at 384, 480, 1664; the table at 1256; `eqr`'s pointer
and length at 1024, 896; `lin`'s splat at 952 to 968, the groups' splats at 448 to 464; the width
`1 + 2 g` at 1304; `entries`' environment at 1488 to 1512 (`&31(%rsp)`, the splats, the table's
`form.lin`).
-/

namespace ProverAsm.Bus.X64.Table.M

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Table.E

@[expose] public section

/-- The round's words: `m`, `zeta[m]`, the scalars' third limbs as the loop saves them, `j`, `half`. -/
def wRound : List Write :=
  [⟨9, 680, 8, .var 50⟩, ⟨9, 536, 8, .var 65⟩, ⟨9, 224, 8, .var 38⟩, ⟨9, 256, 8, .var 41⟩,
    ⟨9, 1928, 8, .var 45⟩, ⟨9, 1944, 8, .var 66⟩, ⟨9, 576, 8, .var 67⟩, ⟨9, 152, 8, .var 68⟩]

/-- The message so far (ghosts 51 to 56). -/
def wMsg : List Write :=
  [⟨9, 384, 8, .var 51⟩, ⟨9, 392, 8, .var 52⟩, ⟨9, 480, 8, .var 53⟩, ⟨9, 488, 8, .var 54⟩,
    ⟨9, 1664, 8, .var 55⟩, ⟨9, 1672, 8, .var 56⟩]

/-- The table's words before its expansion: the table, `zeta[m]`'s limbs, `half`, `eqr`. -/
def wTable (i : Nat) : List Write :=
  [⟨9, 1256, 8, .ptr 23 (224 * i)⟩, ⟨9, 2480, 8, .var 58⟩, ⟨9, 2488, 8, .var 59⟩, ⟨9, 1120, 8, .var 59⟩,
    ⟨9, 1312, 8, .var 60⟩, ⟨9, 1008, 8, .var 68⟩, ⟨9, 1024, 8, .var 30⟩, ⟨9, 896, 8, .var 31⟩]

/-- The splats (`lin`'s, the groups' `right`s'), the width, `entries`' environment. -/
def wSplat (i : Nat) : List Write :=
  [⟨9, 952, 8, .var 61⟩, ⟨9, 960, 8, .var 62⟩, ⟨9, 968, 8, .var 61⟩,
    ⟨9, 448, 8, .var 63⟩, ⟨9, 456, 8, .var 64⟩, ⟨9, 464, 8, .var 63⟩,
    ⟨9, 1304, 8, .bin .add .W64 (.bin .mul .W64 (.var 63) (.lit 2)) (.lit 1)⟩,
    ⟨9, 1488, 8, .ptr 9 31⟩, ⟨9, 1496, 8, .ptr 9 952⟩,
    ⟨9, 1504, 8, .ptr 23 (224 * i + 56)⟩, ⟨9, 1512, 8, .ptr 9 448⟩]

/-- **The regions `M` keeps across `expand`**: the tables' buffer (ghost 28, six records), region 23. -/
def keepRs : List (Nat × Nat) := [(28, 1344)]

/-- **The words `M` keeps across table `i`'s expansion.** -/
def keepW (i : Nat) : List Write := wR ++ wK ++ wClaim ++ wWait ++ wRound ++ wMsg ++ wTable i ++ wSplat i

/-- **The registers `M` keeps across table `i`'s expansion**: R14 the next table, R12 the tables'
end. -/
def keepR (i : Nat) : List (Reg64 × Sym) := [(.r14, .ptr 23 (224 * (i + 1))), (.r12, .ptr 23 1344)]

end

end ProverAsm.Bus.X64.Table.M
