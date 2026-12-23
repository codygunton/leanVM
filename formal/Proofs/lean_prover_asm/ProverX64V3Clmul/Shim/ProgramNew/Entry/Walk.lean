module

public import ProverX64V3Clmul.Shim.ProgramNew.Entry.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Shim.ProgramNew.Entry.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s entry (P0): the walks and their leaves' checks

`wEnt` from the entry: `err` (`n = 0`), `ent3` (dead: `n ≠ 0` with `128 n = 0`), `calloc`'s call
(back at `ent2`), `.LBB188_2` (the capacity check failed, dead under `n < 2^56`). `wEnt2` from
`ent2`: `.LBB188_2` (`calloc` returned null: `handle_error(8, 128 n)`, an allocation failure),
`ent3`, `err` (dead: `n > 0`). `wEnt3` from `ent3`: the jump through `.LJTI188_0`. `wStop`: from
`.LBB188_2` (directive `21`) to `handle_error`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The conditional jumps of the walks, as a literal. -/
def jt : List (Nat × Nat) :=
  [(19, 25), (30, 42), (35, 92), (40, 49), (41, 789), (48, 789), (94, 21)]

sym_walk wEnt := run code jt cuts entry.i entry.S

sym_walk wEnt2 := run code jt cuts ent2.i ent2.S

sym_walk wEnt3 := run code jt cuts ent3.i ent3.S

-- `.LBB188_2`: `handle_error(RDI, 128 n)`, a stop entry.
sym_walk wStop := run code [] [] 21 stopS

/-! ## The edges' ghosts -/

/-- `n`, the instructions' count (`16(%rsi)`). -/
abbrev nS : Sym := .load 2 16 8

/-- To `err` with no instruction: the buffer `8`, the capacity `0`. -/
def σErr : List (Nat × Sym) := [(31, .lit 8), (36, .lit 0)]

/-- To `calloc`'s return: `n`, `128 n`, `16 n`. -/
def σCal : List (Nat × Sym) :=
  [(30, nS), (55, .bin .shl .W64 nS (.lit 7)), (40, .bin .shl .W64 nS (.lit 4))]

/-- To `ent3`: the first instruction's address (`prog`'s buffer), the capacity `16 n`. -/
def σE3 : List (Nat × Sym) := [(35, .load 2 8 8), (36, .var 40)]

/-- `3 n`, as `.LBB188_7` computes it. -/
abbrev n3 : Sym := .bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 2))

/-- `2 n`. -/
abbrev n2 : Sym := .bin .add .W64 (.var 30) (.var 30)

/-- To the first instruction's arm: `pc = 0`, `prog`'s buffer, `48 n`, and the multiples of `n`
`.LBB188_7` stores (ghosts `41` to `54`, `encMult`'s order). -/
def σArm : List (Nat × Sym) :=
  [(32, .lit 0), (33, .var 35), (34, .bin .add .W64 (.var 40) (.bin .mul .W64 (.var 40) (.lit 2))),
    (41, n3),
    (42, .bin .add .W64 (.var 30) (.bin .mul .W64 n3 (.lit 4))),
    (43, .bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 4))),
    (44, .bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 8))),
    (45, .bin .sub .W64 (.bin .mul .W64 (.var 30) (.lit 8)) (.var 30)),
    (46, .bin .mul .W64 (.var 30) (.lit 8)),
    (47, .bin .add .W64 n2 (.bin .mul .W64 n2 (.lit 2))),
    (48, .bin .add .W64 (.var 31) (.bin .mul .W64 n3 (.lit 8))),
    (49, .bin .add .W64 (.var 30) (.bin .mul .W64
      (.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 4))) (.lit 2))),
    (50, .bin .add .W64 n2 (.bin .mul .W64 n2 (.lit 4))),
    (51, .bin .sub .W64 (.bin .shl .W64 (.var 30) (.lit 4)) n2),
    (52, .bin .add .W64 (.bin .mul .W64 (.var 30) (.lit 4))
      (.bin .mul .W64 (.bin .mul .W64 (.var 30) (.lit 4)) (.lit 2))),
    (53, n2),
    (54, .bin .mul .W64 (.var 30) (.lit 4))]

/-- The leaves' writes: the frame. -/
abbrev limF : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-! ## The leaves' checks -/

theorem eErr : edgeOk2 σErr entry err 11 wEnt.S0 limF = true := by decide +kernel
theorem cErr : (entry.dirty ++ limF).all (covered σErr [] entry err) = true := by decide +kernel
theorem wErr : writesWithin wEnt.S0 limF = true := by decide +kernel

theorem chkCal : callOk2 σCal [(.rax, 31)] [] entry ent2 11 wEnt.S2 limF [] [] = true := by
  decide +kernel
theorem covCal : (entry.dirty ++ limF ++ []).all (covered σCal (exOf [(.rax, 31)] []) entry ent2) =
    true := by decide +kernel
theorem wCal : writesWithin wEnt.S2 limF = true := by decide +kernel
theorem rspCal : wEnt.S2.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem rdiCal : wEnt.S2.reg .rdi = some (.bin .shl .W64 nS (.lit 7)) := by decide +kernel
theorem rsiCal : wEnt.S2.reg .rsi = some (.lit 1) := by decide +kernel

theorem rsp2 : wEnt.S3.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem rspN : wEnt2.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem rdiN : wEnt2.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem eE3 : edgeOk2 σE3 ent2 ent3 11 wEnt2.S1 limF = true := by decide +kernel
theorem cE3 : (ent2.dirty ++ limF).all (covered σE3 [] ent2 ent3) = true := by decide +kernel
theorem wE3 : writesWithin wEnt2.S1 limF = true := by decide +kernel

theorem eArm : ∀ j < 6, edgeOk2 σArm ent3 (arm j) 12 wEnt3.S0 limF = true := by decide +kernel
theorem cArm : ∀ j < 6, (ent3.dirty ++ limF).all (covered σArm [] ent3 (arm j)) = true := by
  decide +kernel
theorem wArm : writesWithin wEnt3.S0 limF = true := by decide +kernel


end

end ProverX64V3Clmul.Shim.ProgramNew.Entry
