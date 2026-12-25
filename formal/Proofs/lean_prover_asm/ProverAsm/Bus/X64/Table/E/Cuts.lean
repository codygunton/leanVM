module

public import ProverAsm.Bus.X64.Table.Cuts
public import ProverAsm.Bus.X64.Table.WalkOk

/-!
# `table_sumcheck::prove`'s cuts: `E`, from `Form::new`'s loop to the rounds' loop

From `e0` (`.LBB336_183`, directive 1180, `F`'s exit) the code moves the tables' `Vec` (capacity and
pointer from `1064(%rsp)`, length 6) to `1344(%rsp)`, computes `n - 1` saturating, checks it against
`zeta`'s length (else `.LBB336_633`, `slice_end_index_len_fail`), and calls `eq_table(zeta[..n - 1])`
(directive 1194) into `1280(%rsp)`. Then `chi = vec![F192::ZERO; n]`: the capacity check (else
`handle_error` at 1203 with EDI `0`, refuted: `n ≤ maxTableTau`), `malloc(24 n)` (directive 1211,
its failure `.LBB336_666`; `n = 0` keeps the dangling `8` and goes to `.LBB336_539`, the claims), the
`n - 1` clones in a loop of eight elements a turn (`.LBB336_193`) and one a turn (`.LBB336_196`), the
last element (`.LBB336_199`). Then `__tls_get_addr` for `IN_TASK` (directive 1280) and the
rounds' loop's head `rh` (`.LBB336_200`, directive 1303) for `j = 0`.

Ghosts (beyond `Cuts`'): 27 `n`; 28 the tables' buffer; 29, 30, 31 `eqr`'s capacity, pointer and
length; 32 `chi`'s buffer; 33 a loop's elements left; 34 `__tls_get_addr`'s result; 35 `IN_TASK`'s
address (34 plus its `@DTPOFF`); 36, 37, 38 `k`'s limbs; 39, 40, 41 `claim`'s; 42, 43, 44
`waiting`'s; 45 the round `j`.

The local area's words (region 9, offsets of `(%rsp)`): the result at 1936, `zeta` at 1712 and 672,
`ps` at 440, `n` at 632 (`F`'s); the tables' `Vec` at 1344 to 1360; `eqr` at 1280 to 1296; `chi`'s
buffer at 312 and its capacity at 1264; `IN_TASK`'s address at 88; `n - 1` at 1920, `ps + 8` at 1912;
`k` at 1888 (R15 its third limb), `claim` at 192 (RAX its third limb), `waiting` at 1872 and 1272;
the panics' locations at 1704, 1696, 1688; `isize::MAX / 24` (rounded down) at 1904.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace E

/-- `n`: ghost 27. -/
def nS : Sym := .var 27

/-- `n - 1` as `leaq -1(%rbx)` computes it. -/
def nm1 : Sym := .bin .add .W64 nS (.lit 18446744073709551615)

/-- The words from `F`: the result, `zeta`, `ps`, `n`. -/
def wIn : List Write :=
  [⟨9, 1936, 8, .var 5⟩, ⟨9, 1712, 8, .var 3⟩, ⟨9, 672, 8, .var 2⟩, ⟨9, 440, 8, .var 8⟩, ⟨9, 632, 8, nS⟩]

/-- `F`'s tables' `Vec` (`1064(%rsp)`): six tables at ghost 28. -/
def wTabF : List Write := [⟨9, 1064, 8, .lit 6⟩, ⟨9, 1072, 8, .var 28⟩]

/-- The tables' `Vec` from `E` on (`1344(%rsp)`). -/
def wTab : List Write := [⟨9, 1344, 8, .lit 6⟩, ⟨9, 1352, 8, .var 28⟩, ⟨9, 1360, 8, .lit 6⟩]

/-- `eqr` (`1280(%rsp)`): ghosts 29 to 31. -/
def wEq : List Write := [⟨9, 1280, 8, .var 29⟩, ⟨9, 1288, 8, .var 30⟩, ⟨9, 1296, 8, .var 31⟩]

/-- `isize::MAX / 24`, which the code keeps at 1904. -/
def capW : List Write := [⟨9, 1904, 8, .lit 384307168202282325⟩]

/-- `chi`'s buffer (ghost 32) and capacity (`n`). -/
def wChi : List Write := [⟨9, 312, 8, .var 32⟩, ⟨9, 1264, 8, nS⟩]

/-- **`F`'s exit, `E`'s entry** (`.LBB336_183`): R14 `ps`. -/
def e0 : Cut2 := cut2 1180 [(.r14, .var 8)] (wIn ++ wTabF) (ret := 1195)

/-- After `eq_table` (directive 1195): RBX `n`, R14 `ps`. -/
def e1 : Cut2 := cut2 1195 [(.rbx, nS), (.r14, .var 8)] (wIn ++ wTab ++ wEq) (ret := 1212)

/-- After `malloc(24 n)` (directive 1212): RAX `chi`'s buffer (ghost 32), R14 `ps`. -/
def e2 : Cut2 := cut2 1212 [(.rax, .var 32), (.r14, .var 8)] (wIn ++ wTab ++ wEq ++ capW)

/-- The words of the clones' loops. -/
def wZ : List Write := wIn ++ wTab ++ wEq ++ capW ++ wChi

/-- The eight-element loop's body (`.LBB336_193`, directive 1232): RCX the turn's 192 bytes (region
22, born), RDX the elements left (ghost 33), RAX `(n - 1) & 7`, XMM0 zero. -/
def z8 : Cut2 :=
  { cut2 1232 [(.rbx, nS), (.r14, .var 8), (.rcx, .ptr 22 0), (.rdx, .var 33),
      (.rax, .bin .and .W32 (.un .trunc .W32 nm1) (.lit 7))] wZ (rs := [(46, 192)]) (born := [22]) with
    vregs := [(.mm0, [.lit 0, .lit 0])] }

/-- The one-element loop's body (`.LBB336_196`, directive 1256): RCX the element (region 22, born),
RAX the elements left (ghost 33), XMM0 zero. -/
def z1 : Cut2 :=
  { cut2 1256 [(.rbx, nS), (.r14, .var 8), (.rcx, .ptr 22 0), (.rax, .var 33)] wZ (rs := [(46, 24)])
      (born := [22]) with
    vregs := [(.mm0, [.lit 0, .lit 0])] }

/-- The last element (`.LBB336_199`, directive 1275): RCX it (region 22, born). -/
def zl : Cut2 := cut2 1275 [(.rbx, nS), (.r14, .var 8), (.rcx, .ptr 22 0)] wZ (rs := [(46, 24)]) (born := [22]) (ret := 1281)

/-- After `__tls_get_addr` (directive 1281): RAX its result (ghost 34). -/
def e3 : Cut2 := cut2 1281 [(.rax, .var 34), (.rbx, nS), (.r14, .var 8)] wZ

/-- `E`'s walks' stops: its cuts, the call of `handle_error` at 1203 (an allocation's failure, EDI
its alignment, or the capacity check, EDI `0`, which `n ≤ maxTableTau` refutes), the call of
`slice_index_fail` at 5601 (`zeta[..n - 1]` past `zeta`'s end, which `TablePre` refutes), the
rounds' loop's head and the claims' `.LBB336_539` (5066, `n = 0`). -/
def stops : List Nat := [1195, 1203, 1212, 1232, 1256, 1275, 1281, 1303, 5066, 5601]

/-- The leaves no edge takes: the stops a cut's facts refute or a later phase's cut (5066, `C`'s). -/
def refuted : List Nat := [1203, 5066, 5601]

/-- The callees, by their return directive: `eq_table`'s `Vec` at `1280(%rsp)` (ghosts 29 to 31),
`malloc`'s block (32), `__tls_get_addr`'s result (34). -/
def callee : Nat → Callee
  | 1195 => { resM := [(9, 1280, 29), (9, 1288, 30), (9, 1296, 31)], clim := [(9, 1280, 1304)] }
  | 1212 => { res := [(.rax, 32)] }
  | 1281 => { res := [(.rax, 34)] }
  | _ => {}


end E

namespace M

open E

/-- The rounds' state (`Driver`'s scalars): `k` (1888, 1896; R15), `claim` (192, 200; RAX), `waiting`
(1872, 1880, 1272), ghosts 36 to 44. -/
def wK : List Write := [⟨9, 1888, 8, .var 36⟩, ⟨9, 1896, 8, .var 37⟩]
def wClaim : List Write := [⟨9, 192, 8, .var 39⟩, ⟨9, 200, 8, .var 40⟩]
def wWait : List Write := [⟨9, 1872, 8, .var 42⟩, ⟨9, 1880, 8, .var 43⟩, ⟨9, 1272, 8, .var 44⟩]

/-- The panics' locations the loop keeps (`Location`s of `zeta[m]`, `zeta[m - 1]` and `chi[m]`). -/
def wLoc : List Write :=
  [⟨9, 1704, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.221"⟩,
    ⟨9, 1696, 8, .label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.103"⟩,
    ⟨9, 1688, 8, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.360"⟩]

/-- The words every round keeps: `F`'s, the tables, `eqr`, `chi`, `n - 1`, `ps + 8`, the locations. -/
def wR : List Write :=
  wIn ++ wTab ++ wEq ++ capW ++ wChi ++
    [⟨9, 1920, 8, nm1⟩, ⟨9, 1912, 8, .bin .add .W64 (.var 8) (.lit 8)⟩] ++ wLoc

/-- The rounds' loop's head's registers: round `j` (RDX, ghost 45), RBX `n`, RCX `1`, R15 `k`'s third
limb, RAX `claim`'s. -/
def rhRegs : List (Reg64 × Sym) :=
  [(.rdx, .var 45), (.rbx, nS), (.rcx, .lit 1), (.r15, .var 38), (.rax, .var 41)]

/-- **The rounds' loop's head** (`.LBB336_200`, directive 1303). -/
def rh : Cut2 := cut3 1303 rhRegs (wR ++ wK ++ wClaim ++ wWait)

/-- The head as `E`'s walk reaches it, before `IN_TASK`'s byte is a region: its address (ghost 35)
the word at `88(%rsp)`. A step lemma makes it `rh` from `TablePre`'s facts on `IN_TASK` (a walk's
edge cannot place a region's bytes). -/
def rh0 : Cut2 := cut2 1303 rhRegs (⟨9, 88, 8, .var taskG⟩ :: (wR ++ wK ++ wClaim ++ wWait))

end M

namespace E

/-- The cuts `E`'s walks end at. -/
def tgts : List Cut2 := [e1, e2, z8, z1, zl, e3, M.rh0]

/-- The leaves of `e1`'s walk at the clones' loops when `malloc` was skipped: `24 n = 0` and `n ≥ 1`,
which `n ≤ maxTableTau` refutes. -/
def refutedE1 : List Nat := refuted ++ [1232, 1256, 1275]

end E

end

end ProverAsm.Bus.X64.Table
