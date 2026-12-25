module

public import ProverAsm.Bus.X64.Table.E.Cuts
public import ProverAsm.Bus.X64.Table.WalkOk

/-!
# `table_sumcheck::prove`'s cuts: `C`, the claims, serial part

From `.LBB336_539` (directive 5066: the rounds' loop's exit, or `E` with `n = 0`) the code allocates
the result's `Vec<Claims>` (six records of 48 bytes, `malloc(288)`, directive 5077), takes
`IN_TASK`'s address (`__tls_get_addr`, directive 5082; kept at `32(%rsp)`), and loops over the
tables (`.LBB336_542`, directive 5090). For table `i` (R13): `tau ≤ n` (else `slice_index_fail`
5659), the columns' slice and `chi[..tau]` into the closure's environment at `704(%rsp)`, the
evaluations' buffer (`malloc(24 len)`, directive 5112; the capacity check else `handle_error` 5519
with EDI `0`, refuted by fewer than `2^12` columns), the job's environment at 640, 1536, 1488;
`IN_TASK` checked clear (else `panic_fmt` 5696) and set. Below two columns or two threads, the
evaluations on the calling thread (`.LBB336_577`, directive 5274: `mle_eval` per column, directive
5287, the result copied to the buffer); else the dispatch (not in this module). Then each
evaluation goes to the transcript (`.LBB336_582`, directive 5307).

The current table's record (in the tables' buffer, ghost 28) is read at `28 + 224 i`; the current
evaluation's 24 bytes (region 23, born) are the alias `evals + 24 c`.

Ghosts (`C` owns 140 to 179): 140 the result's buffer; 141 `__tls_get_addr`'s result; 142 the table
`i`; 143 the evaluations' buffer as `malloc` returns it; 144 the table's column count; 145 its
columns' slice; 146 its `tau`; 147 `24 len`; 148, 149 the evaluations' buffer and capacity (the
dangling `8` and `0` when `len = 0`); 150 the column `c`; 151 `16 c`; 152 `24 c`; 153 the current
evaluation's base; 154 the next evaluation; 155 the evaluations' end.
-/

namespace ProverAsm.Bus.X64.Table.C

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Table.E

@[expose] public section

/-- `n`. -/
abbrev nS : Sym := E.nS

/-- The table `i`. -/
def iS : Sym := .var 142

/-- The result's six records' count, the result's buffer. -/
def wRes : List Write := [⟨9, 352, 8, .lit 6⟩, ⟨9, 224, 8, .var 140⟩]

/-- `ps + 240`, the proof's `Vec`, which the transcript's sends grow. -/
def wPs : List Write := [⟨9, 1120, 8, .bin .add .W64 (.var 8) (.lit 240)⟩]

/-- The words every cut of the tables' loop keeps: `E`'s, the result, the proof's `Vec`. -/
def wL : List Write := wZ ++ wRes ++ wPs

/-- The table's words: its columns' slice and count, `chi`, `tau` (the closure's environment at 704),
`tau` at 576, the count at 256. -/
def wTab : List Write :=
  [⟨9, 704, 8, .var 145⟩, ⟨9, 712, 8, .var 144⟩, ⟨9, 720, 8, .var 32⟩, ⟨9, 728, 8, .var 146⟩,
    ⟨9, 576, 8, .var 146⟩, ⟨9, 256, 8, .var 144⟩]

/-- The job's environment: the evaluations' buffer at 640 and 96, `&640` and `&704` at 1536,
`&1536` at 1488, the buffer's capacity at 160. -/
def wEnv : List Write :=
  [⟨9, 640, 8, .var 148⟩, ⟨9, 96, 8, .var 148⟩, ⟨9, 160, 8, .var 149⟩, ⟨9, 1536, 8, .ptr 9 640⟩,
    ⟨9, 1544, 8, .ptr 9 704⟩, ⟨9, 1488, 8, .ptr 9 1536⟩]

/-- The registers the tables' loop keeps: R13 the table, R15 the tables' buffer, RBX `n`. -/
def lR : List (Reg64 × Sym) := [(.r13, iS), (.r15, .var 28), (.rbx, nS)]

/-- **The claims' entry** (`.LBB336_539`): RBX `n`. -/
def c0 : Cut2 := cut2 5066 [(.rbx, nS)] wZ (ret := 5078)

/-- After `malloc(288)` (directive 5078): RAX the result's buffer, R15 the tables' buffer. -/
def c1 : Cut2 := cut2 5078 [(.rax, .var 140), (.rbx, nS), (.r15, .var 28)] (wZ ++ [⟨9, 352, 8, .lit 6⟩])
  (ret := 5083)

/-- After `__tls_get_addr` (directive 5083): RAX its result. -/
def c2 : Cut2 := cut2 5083 [(.rax, .var 141), (.rbx, nS), (.r15, .var 28)] (wZ ++ wRes)

/-- **The tables' loop's head** (`.LBB336_542`): R14 the result's buffer; `IN_TASK`'s byte the shared
region 22, its address at `32(%rsp)`. -/
def lh : Cut2 := cut3 5090 ((.r14, .var 140) :: lR) wL (slot := 32) (ret := 5113)

/-- The head as `c2`'s walk reaches it, before `IN_TASK`'s byte is a region: its address (ghost 35)
the word at `32(%rsp)`. -/
def lh0 : Cut2 := cut2 5090 ((.r14, .var 140) :: lR) (⟨9, 32, 8, .var taskG⟩ :: wL) (ret := 5113)

/-- After `malloc(24 len)` (directive 5113): RAX the buffer, R12 `24 len`. -/
def c4 : Cut2 := cut3 5113 ((.rax, .var 143) :: (.r12, .var 147) :: lR) (wL ++ wTab) (slot := 32)

/-- **The job's setup** (`.LBB336_548`): R14 the evaluations' buffer, R12 `24 len`, its capacity at 160. -/
def c5 : Cut2 :=
  cut3 5123 ((.r14, .var 148) :: (.r12, .var 147) :: lR) (wL ++ wTab ++ [⟨9, 160, 8, .var 149⟩]) (slot := 32)

/-- The serial evaluations' words: the environment, `24 len` at 192, `&1536` at 384. -/
def wSer : List Write :=
  wL ++ wTab ++ wEnv ++ [⟨9, 192, 8, .var 147⟩, ⟨9, 384, 8, .ptr 9 1536⟩, ⟨9, 480, 8, .var 28⟩]

/-- **The serial evaluations' loop's head** (`.LBB336_577`): R14 the column `c`, R15 `16 c`, R12 `24 c`,
RCX `&1536` (RBX is `n` on the first turn, the buffer after: not kept); `IN_TASK` set. -/
def c6 : Cut2 :=
  cut3 5274 [(.r14, .var 150), (.r15, .var 151), (.r12, .var 152), (.rcx, .ptr 9 1536), (.r13, iS)] wSer (task := .lit 1) (slot := 32) (ret := 5288)

/-- After `mle_eval` (directive 5288): the evaluation at `1152(%rsp)`; the current evaluation's 24
bytes the region 23 (born), the alias `evals + 24 c`. -/
def c7 : Cut2 :=
  cut3 5288 [(.r14, .var 150), (.r15, .var 151), (.r12, .var 152), (.r13, iS), (.rbx, .var 148)] wSer
    (rs := [(153, 24)]) (al := [(.bin .add .W64 (.var 148) (.var 152), 23, 0)]) (born := [23])
    (task := .lit 1) (slot := 32)

/-- **The sends' loop's head** (`.LBB336_582`): R14 the next evaluation, RCX `ps`, the evaluations'
end at 192 (ghost 155), the tables' buffer at 480; `IN_TASK` clear. -/
def c8 : Cut2 :=
  cut3 5307 [(.r14, .var 154), (.rcx, .var 8), (.r13, iS)]
    (wL ++ wTab ++ wEnv ++ [⟨9, 192, 8, .var 155⟩, ⟨9, 480, 8, .var 28⟩]) (slot := 32)

/-- `C`'s walks' stops: its cuts; `slice_index_fail` 5659 (`tau > n`), `handle_error` 5519 (the
capacity check, EDI `0`) and 5825, 5833 (an allocation failed), `panic_fmt` 5696 (`IN_TASK` set),
`panic_bounds_check` 5813 (a column past the count); the dispatch (`.LBB336_550`'s branch to the
pool, directive 5150) and `.LBB336_596` (no column, 5389), which later cuts take; the `OnceLock`
setups of `TOPOLOGY` and `POOL` (5431, 5434), which the publication's facts make infeasible. -/
def stops : List Nat :=
  [5078, 5083, 5090, 5113, 5123, 5150, 5274, 5288, 5307, 5389, 5431, 5434, 5519, 5659, 5696, 5813, 5825, 5833]

/-- The leaves no edge takes: the stops a cut's facts refute, the allocation failures (`alloc_site`),
and the later cuts. -/
def refuted : List Nat := [5150, 5389, 5431, 5434, 5519, 5659, 5696, 5813, 5825, 5833]

/-- The callees, by their return directive: `malloc`'s block (140, 143), `__tls_get_addr`'s result
(141), `mle_eval`'s 24 bytes at `1152(%rsp)`. -/
def callee : Nat → Callee
  | 5078 => { res := [(.rax, 140)] }
  | 5083 => { res := [(.rax, 141)] }
  | 5113 => { res := [(.rax, 143)] }
  | 5288 => { clim := [(9, 1152, 1176)] }
  | _ => {}

/-- The cuts `C`'s walks end at. -/
def tgts : List Cut2 := [c1, c2, lh0, lh, c4, c5, c6, c7, c8]

end

end ProverAsm.Bus.X64.Table.C
